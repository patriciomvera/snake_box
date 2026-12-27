import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s29293 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3375457) (lf 2113542) (lf 2113542)) (node (lf 3154452519) (lf 7896044219945569435678) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 1125990077601628196) (lf 1646665) (lf 1646665)) (node (lf 8389533773) (lf 9002956946363166375958) (lf 8389533773) (lf 8389533773))) (node (node (lf 1207006484530167821) (lf 7379400270195359711248) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 25841409253391) (lf 7822320306140008218676) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965201) (lf 7231871349203642138632) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 1098993771356258386) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29139004497941) (lf 6346391613663047041048) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639127) (lf 1157502079175065608) (lf 12416639127) (lf 12416639127)) (node (lf 8120901705) (lf 945866981818122252) (lf 8120901705) (lf 8120901705)) (lf 17114816735)) (node (node (lf 6862900449933387776138) (lf 6862972507520915324956) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16980091061) (lf 88520752545812) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 882787994900283412) (lf 6375989279) (lf 6375989279)) (lf 3490077))) (node (node (node (lf 2617368583) (lf 3178869) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 8043744273325080887326) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314784459) (lf 111062083969066) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114456239) (lf 9002893898167406329882) (lf 17114456239) (lf 17114456239))) (node (node (lf 7527046286980976582794) (lf 6346436645261274316816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719405) (lf 9371909859828724056118) (lf 3288719405) (lf 3288719405)) (node (lf 118211795902611) (lf 9076897037348888281096) (lf 118211795902611) (lf 118211795902611)) (lf 2039929)) (node (node (lf 47830836371463) (lf 7379508360984463310872) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825541145) (lf 1157559253780561928) (lf 3825541145) (lf 3825541145)) (node (lf 67626341195803) (lf 6051207674188580175886) (lf 67626341195803) (lf 67626341195803)) (lf 3227907)) (node (node (lf 121506572230797) (lf 7896044218846057807900) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292335) (lf 115459526115348) (lf 12819292335) (lf 12819292335)) (node (lf 106390194915959185433296928) (lf 882798990016725012) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162411))) (node (node (node (lf 9740205152083657170950) (lf 3342715) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 163831125229611) (lf 9371864816135868874792) (lf 163831125229611) (lf 163831125229611)) (node (lf 121509793849541) (lf 135253487526006) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023667) (lf 1098989370759610404) (lf 2023667) (lf 2023667))) (node (node (lf 113811198713999) (lf 7527109330774125920272) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879653521) (lf 9372026955618059157562) (lf 11879653521) (lf 11879653521)) (node (lf 121510330785989) (lf 5682272791614206427148) (lf 121510330785989) (lf 121510330785989)) (lf 1702428837122097210)) (node (node (lf 963870386419859607) (lf 8043708241229526974488) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624193450027) (lf 882794047046451212) (lf 67624193450027) (lf 67624193450027)) (node (lf 138003407790235) (lf 909817294212071438) (lf 138003407790235) (lf 138003407790235)) (lf 3178765)) (node (node (lf 87421577519247) (lf 8855419025868775440412) (lf 87421577519247) (lf 87421577519247)) (node (lf 2105535) (lf 111061480161302) (lf 2105535) (lf 2105535)) (node (lf 1925349) (lf 1108019656671526932) (lf 1925349) (lf 1925349)) (lf 3506497))) (node (node (node (lf 11476770955) (lf 6198790635077291409424) (lf 11476770955) (lf 11476770955)) (node (lf 3020251149) (lf 9298140892434703007788) (lf 3020251149) (lf 3020251149)) (node (lf 1695947) (lf 6272532570977943535624) (lf 1695947) (lf 1695947)) (node (lf 136905641205941) (lf 9224254835848416624682) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 82208726765350394861289480) (lf 9298113855443775946768) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1482805) (lf 9372026969911710318676) (lf 1482805) (lf 1482805)) (node (lf 16577667287) (lf 9224110704167666089996) (lf 16577667287) (lf 16577667287)) (lf 8389615709)) (node (node (lf 32437673631771) (lf 7822131141761518780444) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 738678859104550926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832853197) (lf 9002893891570336563214) (lf 14832853197) (lf 14832853197)) (lf 3211543)) (node (node (lf 29140078370853) (lf 8043564129339985739806) (lf 29140078370853) (lf 29140078370853)) (node (lf 178126521466949) (lf 945844442769276954) (lf 178126521466949) (lf 178126521466949)) (node (lf 16712081609) (lf 7231871356900223533078) (lf 16712081609) (lf 16712081609)) (lf 3162451)))) (node (node (node (node (lf 9799024772) (lf 3490145) (lf 9799024772) (lf 9799024772)) (node (lf 3154436103) (lf 9297996769550045495326) (lf 3154436103) (lf 3154436103)) (node (lf 14564270277) (lf 1157518573862993958) (lf 14564270277) (lf 14564270277)) (node (lf 200119438671916) (lf 9224480004834669281302) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 112711552835723) (lf 8043483056850111528976) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702695) (lf 9298113875234985246772) (lf 11879702695) (lf 11879702695)) (node (lf 14027448465) (lf 909820592344350728) (lf 14027448465) (lf 14027448465)) (node (lf 136905775538391) (lf 1126034060818202740) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1243022086335823893) (lf 8043492068447412797464) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 16577454263) (lf 725162012505718792) (lf 16577454263) (lf 16577454263)) (node (lf 14564384969) (lf 9002956940865608237068) (lf 14564384969) (lf 14564384969)) (lf 2105473)) (node (node (lf 8043618171440365453450) (lf 7822203199355556839452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341807) (lf 90170758299668) (lf 4228341807) (lf 4228341807)) (node (lf 17114587355) (lf 1107967979624251412) (lf 17114587355) (lf 17114587355)) (lf 3178789))) (node (node (node (lf 22541129293831) (lf 3252619) (lf 22541129293831) (lf 22541129293831)) (node (lf 11879653543) (lf 9371927861033094037534) (lf 11879653543) (lf 11879653543)) (node (lf 1053962173398221003) (lf 1157559256062263338) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 139654084542638) (lf 1126010967852793882) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 17043571204103) (lf 7600833256674315042832) (lf 17043571204103) (lf 17043571204103)) (node (lf 3288703017) (lf 8043681238323460374586) (lf 3288703017) (lf 3288703017)) (node (lf 1089990970819895442) (lf 5534662810227242549260) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 13872528070710259286072)) (node (node (lf 10256777044238889312262) (lf 7379517368183718068248) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416639145) (lf 88520081440780) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 7748308128972945932302) (lf 121510733439179) (lf 121510733439179)) (lf 3318163)) (node (node (lf 8117414157133615939724) (lf 9297996768450533867548) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325167) (lf 135250735710228) (lf 17114325167) (lf 17114325167)) (node (lf 2105567) (lf 1125993373518610452) (lf 2105567) (lf 2105567)) (lf 3309867))) (node (node (node (lf 110511187370117) (lf 3441021) (lf 110511187370117) (lf 110511187370117)) (node (lf 102815948431499) (lf 7527055302971760164908) (lf 102815948431499) (lf 102815948431499)) (node (lf 121509793800333) (lf 1108000967859552338) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007157) (lf 909820594357616678) (lf 2007157) (lf 2007157))) (node (node (lf 927828394321764490) (lf 7527172381168909221904) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12282405011) (lf 9372081006510169096264) (lf 12282405011) (lf 12282405011)) (node (lf 134705007206597) (lf 9224047653772882788364) (lf 134705007206597) (lf 134705007206597)) (lf 140204578791643)) (node (node (lf 48929945346069) (lf 8855419023669752184856) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751533025091610) (lf 1157540562351046668) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 9224371956933029609626) (lf 6272640660667535507470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211535)) (node (node (lf 8191210140627843104910) (lf 9372026939125384740892) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 1107974029086474262) (lf 2105533) (lf 2105533)) (node (lf 2007269) (lf 6125012669280108625942) (lf 2007269) (lf 2007269)) (lf 3195205))) (node (node (node (lf 13624270987) (lf 7526956208386795044880) (lf 13624270987) (lf 13624270987)) (node (lf 103915460059301) (lf 9372080991117006307372) (lf 103915460059301) (lf 103915460059301)) (node (lf 1827023) (lf 9076437670186895654920) (lf 1827023) (lf 1827023)) (node (lf 139104664330421) (lf 1126010968926535722) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 82209907429036952849055752) (lf 9372026932528314974224) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 93091568025198314593222676) (lf 9372081014206750490710) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16577650899) (lf 9224119711366920847372) (lf 16577650899) (lf 16577650899)) (lf 114852675792889672658288700)) (node (node (lf 1270046982769180699) (lf 9150296715071022415900) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8389107771) (lf 765700456868823054) (lf 8389107771) (lf 8389107771)) (node (lf 16980353237) (lf 1098989369283215374) (lf 16980353237) (lf 16980353237)) (lf 3424537)) (node (node (lf 99517413531813) (lf 7822230222052832739358) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 1107974029354909722) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355549839560) (lf 7231889371298733047830) (lf 136355549839560) (lf 136355549839560)) (lf 3293523)))) (node (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 11678318759) (lf 8043681222930297585694) (lf 11678318759) (lf 11678318759)) (node (lf 1777865) (lf 945847192018108454) (lf 1777865) (lf 1777865)) (node (lf 16175161551) (lf 9002749782979330211866) (lf 16175161551) (lf 16175161551))) (node (node (lf 112711552868493) (lf 6346391609265000529936) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904783) (lf 9372080995515052818484) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027399313) (lf 7748515291257270468616) (lf 14027399313) (lf 14027399313)) (lf 140204310421719)) (node (node (lf 1237015) (lf 7379454317788934766616) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 765686706262515720) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 693632409685622798) (lf 16711885013) (lf 16711885013)) (lf 1056881)) (node (node (lf 33537051025429) (lf 9297969746852769595420) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228309023) (lf 93461307203604) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 747687700647411732) (lf 14967038111) (lf 14967038111)) (lf 3326245))) (node (node (node (lf 40134925950983) (lf 3449251) (lf 40134925950983) (lf 40134925950983)) (node (lf 12416524453) (lf 9372062969021915398174) (lf 12416524453) (lf 12416524453)) (node (lf 1053962173398212746) (lf 945863684692525124) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1974481) (lf 7231889378995314442276) (lf 1974481) (lf 1974481))) (node (node (lf 25840603750407) (lf 9297933711458680799248) (lf 25840603750407) (lf 25840603750407)) (node (lf 7583703057) (lf 8043708259921224646714) (lf 7583703057) (lf 7583703057)) (node (lf 64327135158341) (lf 909805199449767948) (lf 64327135158341) (lf 64327135158341)) (lf 16712114393)) (node (node (lf 100615985504407) (lf 7600959361861928157208) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 725164211797442572) (lf 12416622745) (lf 12416622745)) (node (lf 121510733373595) (lf 6272586617472006963214) (lf 121510733373595) (lf 121510733373595)) (lf 3449251)) (node (node (lf 52228882915351) (lf 7822338307344378200092) (lf 52228882915351) (lf 52228882915351)) (node (lf 516145) (lf 738678859641421846) (lf 516145) (lf 516145)) (node (lf 2105565) (lf 1126007667169984532) (lf 2105565) (lf 2105565)) (lf 3359031))) (node (node (node (lf 110512261243017) (lf 3359103) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199746654346) (lf 9297996777246626889772) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 990906280989720716) (lf 909804099669688328) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 68727329169461) (lf 945866983562952742) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1187857) (lf 9150485859658302554128) (lf 1187857) (lf 1187857)) (node (lf 16308986039) (lf 9372026965513663807564) (lf 16308986039) (lf 16308986039)) (node (lf 1098997070630109380) (lf 7231817308207136849932) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 9372081034555501134042)) (node (node (lf 84628054252200188107210772) (lf 6198817663272125448220) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916399583387) (lf 1125988426924900364) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869901) (lf 9076545759876487626766) (lf 6241869901) (lf 6241869901)) (lf 3457297)) (node (node (lf 270365) (lf 7379454321087469649950) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 1157515274522755098) (lf 1450145) (lf 1450145)) (node (lf 16443547813) (lf 7748326147769501958166) (lf 16443547813) (lf 16443547813)) (lf 3342661))) (node (node (node (lf 1155085) (lf 8043465042451602014224) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 9297996778346138517550) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 6124994647185017716744) (lf 5436465225) (lf 5436465225)) (node (lf 9298276040563618382004) (lf 1098989372907094084) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7674638256168252850312) (lf 6346382606463792283672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16443220149) (lf 9372063014101892137072) (lf 16443220149) (lf 16443220149)) (node (lf 14967038103) (lf 9002776796880513089548) (lf 14967038103) (lf 14967038103)) (lf 1153060609606779068)) (node (node (lf 87421711769747) (lf 7379454319987958022172) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094009373) (lf 111061480095758) (lf 4094009373) (lf 4094009373)) (node (lf 6376087639) (lf 9076743918260092289038) (lf 6376087639) (lf 6376087639)) (lf 3195163)) (node (node (lf 99517413499013) (lf 7379517371482252951582) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878649892996) (lf 765702099425329185) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136355549610152) (lf 7748515298953851863062) (lf 136355549610152) (lf 136355549610152)) (lf 3539285)))) (node (node (node (node (lf 1006706695) (lf 3457393) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 9371864810638310735902) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 882798990016725025) (lf 13490495625) (lf 13490495625)) (node (lf 16174932143) (lf 909820593552310298) (lf 16174932143) (lf 16174932143))) (node (node (lf 112711552966797) (lf 7526983229984559317008) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226791) (lf 7896161326730020814902) (lf 12819226791) (lf 12819226791)) (node (lf 185823237144659) (lf 1098989368880562184) (lf 185823237144659) (lf 185823237144659)) (lf 1144050661371822294)) (node (node (lf 30238247673863) (lf 8043555118842196099096) (lf 30238247673863) (lf 30238247673863)) (node (lf 8120639543) (lf 141300801273864) (lf 8120639543) (lf 8120639543)) (node (lf 1794139) (lf 945833992576466958) (lf 1794139) (lf 1794139)) (lf 2105585)) (node (node (lf 85837127537679366701088780) (lf 8043600157037493141532) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12819325111) (lf 141300398063636) (lf 12819325111) (lf 12819325111)) (node (lf 778321) (lf 1098968476816801812) (lf 778321) (lf 778321)) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 9371765736944066543656) (lf 1400875) (lf 1400875)) (node (lf 5167947789) (lf 115462278226002) (lf 5167947789) (lf 5167947789)) (node (lf 16443662547) (lf 909834887874773028) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961593097067841052678) (lf 7822230214356251344912) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16174686383) (lf 9150566947541339553850) (lf 16174686383) (lf 16174686383)) (node (lf 102762974726248130400632852) (lf 9224011624975863758860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 69827377979483)) (node (node (lf 118209782210711) (lf 9298059816646293913624) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622809) (lf 747686058225090572) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 9002704740385986658318) (lf 122610245066907) (lf 122610245066907)) (lf 3383707)) (node (node (lf 34636696838159) (lf 7896161312436369653788) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 765694402843910166) (lf 1564861) (lf 1564861)) (node (lf 1777825) (lf 137452510461972) (lf 1777825) (lf 1777825)) (lf 3375425))) (node (node (node (lf 900812294652502148) (lf 3506559) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1053944579064422538) (lf 9371864818334892130348) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14027448523) (lf 639585915219591176) (lf 14027448523) (lf 14027448523)) (node (lf 139104664576213) (lf 9002956955159259398182) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361898505) (lf 8043699229632225706000) (lf 44531361898505) (lf 44531361898505)) (node (lf 133053390700724) (lf 9372026966613175435342) (lf 133053390700724) (lf 133053390700724)) (node (lf 65426781003799) (lf 9076491715581447454732) (lf 65426781003799) (lf 65426781003799)) (lf 9298289549712696230074)) (node (node (lf 972878685320454294) (lf 6862900449926877265948) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12550758555) (lf 725162012908371982) (lf 12550758555) (lf 12550758555)) (node (lf 6241820701) (lf 9002776797980024717326) (lf 6241820701) (lf 6241820701)) (lf 3277077)) (node (node (lf 1319069) (lf 7600833264370896437278) (lf 1319069) (lf 1319069)) (node (lf 1613893) (lf 1157518573057687578) (lf 1613893) (lf 1613893)) (node (lf 16175112361) (lf 909817294748942358) (lf 16175112361) (lf 16175112361)) (lf 3539273))) (node (node (node (lf 42334217805837) (lf 6346382602065745772560) (lf 42334217805837) (lf 42334217805837)) (node (lf 846773498580123788) (lf 9372080992216517935150) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7583965261) (lf 7231817306008113594376) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 9076743947946906239044) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 7526974227183351070744) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 88520216551438) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 7748515293456293724172) (lf 8120901719) (lf 8120901719)) (lf 115457138711704186634616894)) (node (node (lf 102814874558603) (lf 7822194192156302082076) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107357) (lf 1157559254183215118) (lf 12685107357) (lf 12685107357)) (node (lf 6376054863) (lf 9224480000436622770190) (lf 6376054863) (lf 6376054863)) (lf 3375389)) (node (node (lf 1026919682362613892) (lf 7379535385880762466334) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14362984648) (lf 141300801503268) (lf 14362984648) (lf 14362984648)) (node (lf 1925291) (lf 945866982489210902) (lf 1925291) (lf 1925291)) (lf 3359067))))) (node (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 3691323431) (lf 8043618172535514284062) (lf 3691323431) (lf 3691323431)) (node (lf 1477229061658451976) (lf 1157562554194542628) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 8389533741) (lf 9076743922658138800150) (lf 8389533741) (lf 8389533741))) (node (node (lf 95117487743115) (lf 7526974222785304559632) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510375) (lf 7822338320538517733428) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448525) (lf 909818393321062408) (lf 14027448525) (lf 14027448525)) (node (lf 8523800663) (lf 1108000970611015762) (lf 8523800663) (lf 8523800663))) (node (node (lf 46731190542357) (lf 6862900447727854010392) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577405111) (lf 725157614459142152) (lf 16577405111) (lf 16577405111)) (node (lf 5973286937) (lf 1098989369148997644) (lf 5973286937) (lf 5973286937)) (lf 17114783967)) (node (node (lf 8043492070650799079562) (lf 7379481341585722294300) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12684992669) (lf 141297310679060) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 111060740915220) (lf 8523603999) (lf 8523603999)) (lf 3359007))) (node (node (node (lf 2617434119) (lf 3277173) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335525) (lf 8855419026968287068190) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410282221707) (lf 141300801552426) (lf 120410282221707) (lf 120410282221707)) (node (lf 139654084772046) (lf 945866982757646362) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 7527046286980775231620) (lf 6420241635954756255760) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719401) (lf 9372026953419035902006) (lf 3288719401) (lf 3288719401)) (node (lf 133605361361107) (lf 9224470989938833129480) (lf 133605361361107) (lf 133605361361107)) (lf 66528440393817)) (node (node (lf 47832447049751) (lf 7822230218754297856024) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 1107974028146950152) (lf 8120639529) (lf 8120639529)) (node (lf 67626072694811) (lf 6124994650483552600078) (lf 67626072694811) (lf 67626072694811)) (lf 3252619)) (node (node (lf 121508719730843) (lf 8043618171436002656284) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819292319) (lf 141301337702420) (lf 12819292319) (lf 12819292319)) (node (lf 1827037) (lf 111062083256340) (lf 1827037) (lf 1827037)) (lf 3195179))) (node (node (node (lf 92918464454789) (lf 3375485) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082665643) (lf 7896161319033439420456) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 141303754604662) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315731) (lf 1107996570014367780) (lf 16846315731) (lf 16846315731))) (node (node (lf 96217938911371) (lf 8043618164838932889616) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686377) (lf 9372080998813587701818) (lf 16174686377) (lf 16174686377)) (node (lf 134705007206611) (lf 6272568601973985820684) (lf 134705007206611) (lf 134705007206611)) (lf 1702429936633724986)) (node (node (lf 963870386419851410) (lf 9150539907251877609496) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 67624193450011) (lf 111061480079372) (lf 67624193450011) (lf 67624193450011)) (node (lf 9224371956933029675210) (lf 7748371179367729233934) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301)) (node (node (lf 7010483411371519295630) (lf 9150566931048665137180) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1548473) (lf 141300801388566) (lf 1548473) (lf 1548473)) (node (lf 1990885) (lf 1126034055449444372) (lf 1990885) (lf 1990885)) (lf 3522881))) (node (node (node (lf 13624254603) (lf 6346364587667236257808) (lf 13624254603) (lf 13624254603)) (node (lf 3020201997) (lf 9371927868729675431980) (lf 3020201997) (lf 3020201997)) (node (lf 13893197967) (lf 7231763262812585050120) (lf 13893197967) (lf 13893197967)) (node (lf 136905641074869) (lf 945866983831388202) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 82209907356971112272592904) (lf 8043744265628499492880) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 64325524299813) (lf 9372081013107238862932) (lf 64325524299813) (lf 64325524299813)) (node (lf 14564384919) (lf 7231871351402665394188) (lf 14564384919) (lf 14564384919)) (lf 8389615677)) (node (node (lf 50029859676187) (lf 7895918118056491204636) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124085) (lf 747686058359308302) (lf 4094124085) (lf 4094124085)) (node (lf 16980353243) (lf 9076680867865308987406) (lf 16980353243) (lf 16980353243)) (lf 3227927)) (node (node (lf 160531650773029) (lf 9297942726354516951070) (lf 160531650773029) (lf 160531650773029)) (node (lf 117111747322053) (lf 1157540563290570778) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712081577) (lf 909818394260586518) (lf 16712081577) (lf 16712081577)) (lf 3195219)))) (node (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012546469894) (lf 9371783745845017919518) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1646789) (lf 882796797234806822) (lf 1646789) (lf 1646789)) (node (lf 200118633070636) (lf 6272631660065350516762) (lf 200118633070636) (lf 200118633070636))) (node (node (lf 86321394720901) (lf 9297861653864642740240) (lf 86321394720901) (lf 86321394720901)) (node (lf 105015105904807) (lf 9371900851529957670964) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432137) (lf 9076563770976462258184) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 1126035160329830518) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1243039678521868309) (lf 8855148807692109463576) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12282290327) (lf 725164211529007112) (lf 12282290327) (lf 12282290327)) (node (lf 16711885015) (lf 9076743917160580661260) (lf 16711885015) (lf 16711885015)) (lf 1056895)) (node (node (lf 8043618172539877081226) (lf 8043564128240474112028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341791) (lf 141298250317844) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 747682203089190932) (lf 14967070879) (lf 14967070879)) (lf 3227941))) (node (node (node (lf 40133315338247) (lf 3375481) (lf 40133315338247) (lf 40133315338247)) (node (lf 12416524455) (lf 9298239963929923944478) (lf 12416524455) (lf 12416524455)) (node (lf 981897982156300426) (lf 1157562554597195818) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139653681889454) (lf 6272640672762163413028) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 25840603766799) (lf 7822194185559232315408) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288702993) (lf 8043699252721969889338) (lf 3288702993) (lf 3288702993)) (node (lf 1089990970954113170) (lf 5682236762817187397644) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 13872528070710125068344)) (node (node (lf 10256777044239291965446) (lf 9371765728147973521432) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639129) (lf 141296639574028) (lf 12416639129) (lf 12416639129)) (node (lf 138003542139091) (lf 9224047654872394416142) (lf 138003542139091) (lf 138003542139091)) (lf 3326211)) (node (node (lf 990895282853224588) (lf 9371783744745506291740) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325151) (lf 137449758998548) (lf 17114325151) (lf 17114325151)) (node (lf 1826977) (lf 111063828299796) (lf 1826977) (lf 1826977)) (lf 3326251))) (node (node (node (lf 92919001391241) (lf 3473789) (lf 92919001391241) (lf 92919001391241)) (node (lf 129205167038635) (lf 9371765739143089799212) (lf 129205167038635) (lf 129205167038635)) (node (lf 990906280989769924) (lf 1126035157578367094) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 68727597867093) (lf 909834888008990758) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 927837190414786698) (lf 7822320286348798918672) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12550840467) (lf 9371900864724097204300) (lf 12550840467) (lf 12550840467)) (node (lf 9003002018649834406084) (lf 6051225687487578062860) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 140204578791611)) (node (node (lf 31337759301641) (lf 9371927857734559154200) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107371) (lf 1098966829160628236) (lf 12685107371) (lf 12685107371)) (node (lf 9224362949183415074970) (lf 909818393723715598) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244303)) (node (node (lf 8191210140627843072142) (lf 9298275991627431346204) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 1157560354231730198) (lf 1515697) (lf 1515697)) (node (lf 1876165) (lf 6272586621870053474326) (lf 1876165) (lf 1876165)) (lf 3227973))) (node (node (node (lf 11476885643) (lf 7600743184681767469072) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 7379508373079091216430) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972559) (lf 9224011622776840503304) (lf 14966972559) (lf 14966972559)) (node (lf 134705544077493) (lf 9002956957358282653738) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 79724190736521) (lf 9372080975723843518480) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622757) (lf 9298239996915272777818) (lf 12416622757) (lf 12416622757)) (node (lf 14430134423) (lf 7231889365801174908940) (lf 14430134423) (lf 14430134423)) (lf 1153060609606975708)) (node (node (lf 1270064574955225115) (lf 9297870667660967264284) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4094074925) (lf 1157518572252381198) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1107996568537972750) (lf 16980353229) (lf 16980353229)) (lf 3473689)) (node (node (lf 95119098552453) (lf 8043591150937750011934) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840311429) (lf 1125988427864424474) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355549839528) (lf 909820593283874838) (lf 136355549839528) (lf 136355549839528)) (lf 3342675)))) (node (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 12215189671) (lf 9298059819944828796958) (lf 12215189671) (lf 12215189671)) (node (lf 14564270217) (lf 1157559255793827878) (lf 14564270217) (lf 14564270217)) (node (lf 16175161519) (lf 7231871359099246788634) (lf 16175161519) (lf 16175161519))) (node (node (lf 95118293049477) (lf 6641539514444890226704) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226795) (lf 8043618185729653817398) (lf 12819226795) (lf 12819226795)) (node (lf 16174948497) (lf 9002893888271801679880) (lf 16174948497) (lf 16174948497)) (lf 140204310421687)) (node (node (lf 17044108140551) (lf 8043537104443686584344) (lf 17044108140551) (lf 17044108140551)) (node (lf 135802505322663) (lf 882794046778015752) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885001) (lf 738668406630416398) (lf 16711885001) (lf 16711885001)) (lf 2105599)) (node (node (lf 51129237069845) (lf 6863008536317934354460) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228243487) (lf 93469293232148) (lf 4228243487) (lf 4228243487)) (node (lf 17114587343) (lf 882795691481792532) (lf 17114587343) (lf 17114587343)) (lf 3162407))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342749833) (lf 9372080983420424912926) (lf 11342749833) (lf 11342749833)) (node (lf 1679437) (lf 1098986072023400516) (lf 1679437) (lf 1679437)) (node (lf 1974449) (lf 909820594223398948) (lf 1974449) (lf 1974449))) (node (node (lf 43432789794823) (lf 9371720687753653223440) (lf 43432789794823) (lf 43432789794823)) (node (lf 11879702701) (lf 8043735281518988918842) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 7748272099076415275020) (lf 46734814781461) (lf 46734814781461)) (lf 16712114361)) (node (node (lf 118208171548823) (lf 7822320290746845429784) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622837) (lf 1157509776025010188) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139035) (lf 7231817309306648477710) (lf 138003542139035) (lf 138003542139035)) (lf 3482023)) (node (node (lf 34636696870927) (lf 8043699236229295472668) (lf 34636696870927) (lf 34636696870927)) (node (lf 499769) (lf 1157515274254319638) (lf 499769) (lf 499769)) (node (lf 1810593) (lf 115462277578772) (lf 1810593) (lf 1810593)) (lf 3359035))) (node (node (node (lf 756688309946753156) (lf 3383707) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 1053944579064430763) (lf 9371783753541599313964) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1695823) (lf 7748263089678137262088) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 1098989370893828134) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 9346855575561) (lf 9298059812248247402512) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953235) (lf 9298276018015710412876) (lf 16308953235) (lf 16308953235)) (node (lf 1098999269653364932) (lf 909811796519632908) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9372081034555501134010)) (node (node (lf 84628054252200188107210760) (lf 6346391615862070296604) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325099) (lf 1157562552583929868) (lf 12819325099) (lf 12819325099)) (node (lf 8389369947) (lf 7231889366900686536718) (lf 8389369947) (lf 8389369947)) (lf 3490065)) (node (node (lf 270361) (lf 8043537107742221467678) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 747686059164614682) (lf 2105521) (lf 2105521)) (node (lf 15369543845) (lf 9002704744784033169430) (lf 15369543845) (lf 15369543845)) (lf 3424585))) (node (node (node (lf 24740957921293) (lf 9297843639466133225488) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 9371783754641110941742) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7583965263) (lf 7231799291609604079624) (lf 7583965263) (lf 7583965263)) (node (lf 9150688575524852891828) (lf 1107996572161851460) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7674638256168252833928) (lf 6641530511643681980440) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16443154597) (lf 9372081028500401651824) (lf 16443154597) (lf 16443154597)) (node (lf 16577650839) (lf 9076563773175485513740) (lf 16577650839) (lf 16577650839)) (lf 1153060609204125884)) (node (node (lf 102815008792731) (lf 8043537106642709839900) (lf 102815008792731) (lf 102815008792731)) (node (lf 8389107741) (lf 141300801323022) (lf 8389107741) (lf 8389107741)) (node (lf 6376087631) (lf 9224317870850037137422) (lf 6376087631) (lf 6376087631)) (lf 3244315)) (node (node (lf 125906229502117) (lf 8043600158137004769310) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404100) (lf 1157518573728776228) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1117024664285675688) (lf 9002893895968383074326) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3359063)))) (node (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 26940786647049) (lf 8043708244528061857822) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 882798996258062378) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114685647) (lf 7748398207562563272730) (lf 17114685647) (lf 17114685647))) (node (node (lf 6346382602072256233604) (lf 7822131135164449013776) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11745419407) (lf 8043735279319965663286) (lf 11745419407) (lf 11745419407)) (node (lf 185823505580115) (lf 1107996568135319560) (lf 185823505580115) (lf 185823505580115)) (lf 1144050661371822262)) (node (node (lf 47830433718279) (lf 7379481339386699038744) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825639465) (lf 945844441561317384) (lf 3825639465) (lf 3825639465)) (node (lf 51133398278171) (lf 1098956382188765198) (lf 51133398278171) (lf 51133398278171)) (lf 3162371)) (node (node (lf 85837127663781805736280084) (lf 9371765730346996776988) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325103) (lf 13556260884) (lf 12819325103) (lf 12819325103)) (node (lf 761945) (lf 882796790993436692) (lf 761945) (lf 761945)) (lf 3424553))) (node (node (node (lf 9740061028098951421958) (lf 3219847) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1342104577880981547) (lf 7379535391378320605224) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12249052440094493409292) (lf 141301338685522) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2007283) (lf 7748515306650433257508) (lf 2007283) (lf 2007283))) (node (node (lf 81605370723245044590043142) (lf 7379517363785671557136) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879686313) (lf 9298140900131284402234) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400518164) (lf 765688905285664780) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 69827377979451)) (node (node (lf 819742003801809042) (lf 9371846792941266337816) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1531963) (lf 765688905285771276) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 6125057700878335901710) (lf 138003407855819) (lf 138003407855819)) (lf 3178761)) (node (node (lf 52228882882575) (lf 9150539909450900865052) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564857) (lf 765700457405693974) (lf 1564857) (lf 1564857)) (node (lf 2105553) (lf 1098993765584617492) (lf 2105553) (lf 2105553)) (lf 3408193))) (node (node (node (lf 900812294652559497) (lf 3539327) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1417261) (lf 7822347323339725979692) (lf 1417261) (lf 1417261)) (node (lf 1712335) (lf 5534662808028219293704) (lf 1712335) (lf 1712335)) (node (lf 139104664576181) (lf 909834888277426218) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 26939175837705) (lf 9298077826646756917264) (lf 26939175837705) (lf 26939175837705)) (node (lf 133053122248850) (lf 9372081009808703979598) (lf 133053122248850) (lf 133053122248850)) (node (lf 103367511432038939215151126) (lf 7231862344203410636812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9372076526007534436538)) (node (node (lf 7969822190145161576584) (lf 7379409283991684235292) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16845856939) (lf 1157507577135939598) (lf 16845856939) (lf 16845856939)) (node (lf 6241755165) (lf 9224137726864941989902) (lf 6241755165) (lf 6241755165)) (lf 3293461)) (node (node (lf 1319065) (lf 7822194193255813709854) (lf 1319065) (lf 1319065)) (node (lf 1459212463857270853) (lf 882794047985975322) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16711983305) (lf 7748371183765775745046) (lf 16711983305) (lf 16711983305)) (lf 3391821))) (node (node (node (lf 1206988891270283277) (lf 6420169578360718196752) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 846771849111306380) (lf 7822239241346715402292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448785) (lf 909811796251197448) (lf 5436448785) (lf 5436448785)) (node (lf 8523817079) (lf 9224317900536851087428) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269907) (lf 7822122132363240767512) (lf 1269907) (lf 1269907)) (node (lf 11437260579666835849238) (lf 10805583892) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 5973401625) (lf 9002893890470824935436) (lf 5973401625) (lf 5973401625)) (lf 14093889002893577273406)) (node (node (lf 102815008776339) (lf 8043555121041219354652) (lf 102815008776339) (lf 102815008776339)) (node (lf 16980091067) (lf 1107974028549603342) (lf 16980091067) (lf 16980091067)) (node (lf 8523604055) (lf 693636807732150292) (lf 8523604055) (lf 8523604055)) (lf 3391773)) (node (node (lf 1026919682631049348) (lf 7527109338470707314718) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1687752) (lf 945846092506480676) (lf 1687752) (lf 1687752)) (node (lf 16846250187) (lf 1098989369820086294) (lf 16846250187) (lf 16846250187)) (lf 3391835))))) (node (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 2751782919) (lf 8855274911780210950174) (lf 2751782919) (lf 2751782919)) (node (lf 12101460473106039078920) (lf 765703198936973345) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7583932461) (lf 9076897045045469675542) (lf 7583932461) (lf 7583932461))) (node (node (lf 112709673787531) (lf 7600761199080276983824) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702699) (lf 9371864822732938641460) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 7748380183268449107976) (lf 14027448521) (lf 14027448521)) (node (lf 8523800631) (lf 1126015369120530514) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801155093) (lf 7379409281792660979736) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 88519813005320) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 1107996568403755020) (lf 8120901657) (lf 8120901657)) (lf 17114783935)) (node (node (lf 8043618172539944263826) (lf 7527055294175667142684) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 16980091053) (lf 88521021014036) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 945838390622994452) (lf 14967070935) (lf 14967070935)) (lf 3408159))) (node (node (node (lf 1122313) (lf 3309941) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 9150566932148176764958) (lf 92919941079177) (lf 92919941079177)) (node (lf 129206375243915) (lf 945849385739436065) (lf 129206375243915) (lf 129206375243915)) (node (lf 139654084772014) (lf 1098989370088521754) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 7527046286980976582788) (lf 6862963493724590800912) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288719377) (lf 9372062982216054931510) (lf 3288719377) (lf 3288719377)) (node (lf 133605092909203) (lf 9224479997138087886856) (lf 133605092909203) (lf 133605092909203)) (lf 66528440393785)) (node (node (lf 10256632915856673923078) (lf 9150395792063801491480) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8120639513) (lf 1125988426656464904) (lf 8120639513) (lf 8120639513)) (node (lf 104576584825608357357961242) (lf 7231799294908138962958) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260675)) (node (node (lf 121508719730829) (lf 8855274910680699322396) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114325175) (lf 134151224066068) (lf 17114325175) (lf 17114325175)) (node (lf 1827033) (lf 945849385739436052) (lf 1827033) (lf 1827033)) (lf 3244331))) (node (node (node (lf 110510650499205) (lf 3391869) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218878664843) (lf 9372026945722454507560) (lf 96218878664843) (lf 96218878664843)) (node (lf 121509793849485) (lf 137452510781562) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056435) (lf 1126010968523882532) (lf 2056435) (lf 2056435))) (node (node (lf 113811198828687) (lf 9297996761853464100880) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686353) (lf 9371864833728054919240) (lf 16174686353) (lf 16174686353)) (node (lf 134704470319301) (lf 909809597496344588) (lf 134704470319301) (lf 134704470319301)) (lf 140204713140459)) (node (node (lf 1253401) (lf 9298113859841822457880) (lf 1253401) (lf 1253401)) (node (lf 67623924883483) (lf 141300801306636) (lf 67623924883483) (lf 67623924883483)) (node (lf 8191345281055680184474) (lf 9002749776382260445198) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293453)) (node (node (lf 8191075032088930599054) (lf 9298140883638609985564) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548465) (lf 945844442500841494) (lf 1548465) (lf 1548465)) (node (lf 1990891) (lf 1126035154961088532) (lf 1990891) (lf 1990891)) (lf 3547567))) (node (node (node (lf 10403045515) (lf 6862873421732043227152) (lf 10403045515) (lf 10403045515)) (node (lf 97318390292645) (lf 9372026947921477763116) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 909805199181332488) (lf 14966972619) (lf 14966972619)) (node (lf 139104664461525) (lf 1098989371162263594) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 82209907429036952849072140) (lf 9298140877041540218896) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 64324987297813) (lf 9372026971011221946454) (lf 64324987297813) (lf 64324987297813)) (node (lf 14967038163) (lf 909818393589497868) (lf 14967038163) (lf 14967038163)) (lf 8389566557)) (node (node (lf 50031738724379) (lf 8043492070646436053020) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124077) (lf 1157516373229092878) (lf 4094124077) (lf 4094124077)) (node (lf 14832853149) (lf 9224254820455253835790) (lf 14832853149) (lf 14832853149)) (lf 3277079)) (node (node (lf 160532187643941) (lf 6862999530218191224862) (lf 160532187643941) (lf 160532187643941)) (node (lf 112713432342661) (lf 1098966830100152346) (lf 112713432342661) (lf 112713432342661)) (node (lf 16174882985) (lf 7748380190965030502422) (lf 16174882985) (lf 16174882985)) (lf 3227987)))) (node (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 100617059377319) (lf 7822320294045380313118) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495625) (lf 111061815795750) (lf 13490495625) (lf 13490495625)) (node (lf 200119438377004) (lf 7231862351899992031258) (lf 200119438377004) (lf 200119438377004))) (node (node (lf 95117487743109) (lf 9371648630159615164432) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218744414351) (lf 8043744285419708792884) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432081) (lf 9224137723566407106568) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672183) (lf 9076897078030818508882) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1243039680132481045) (lf 9297870665461944008728) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16577388711) (lf 738678858701897736) (lf 16577388711) (lf 16577388711)) (node (lf 14564384921) (lf 9224317869750525509644) (lf 14564384921) (lf 14564384921)) (lf 1056893)) (node (node (lf 1286173) (lf 7379508363183486566428) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 91270269943828) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 765696601867108372) (lf 14967038159) (lf 14967038159)) (lf 3260709))) (node (node (node (lf 22541666164743) (lf 3408249) (lf 22541666164743) (lf 22541666164743)) (node (lf 11342766217) (lf 9372026940224896368670) (lf 11342766217) (lf 11342766217)) (node (lf 1053955576194228362) (lf 111063829061700) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1974385) (lf 909818395200110628) (lf 1974385) (lf 1974385))) (node (node (lf 43432789811215) (lf 7895981161854204739600) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288670225) (lf 9298077849736501100602) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 6051171644292049518604) (lf 1744981) (lf 1744981)) (lf 16712130805)) (node (node (lf 87421443301523) (lf 7379535382582227583000) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622839) (lf 725162012774154252) (lf 16711622839) (lf 16711622839)) (node (lf 121510733439131) (lf 6051225688587089690638) (lf 121510733439131) (lf 121510733439131)) (lf 3350935)) (node (node (lf 17044242358287) (lf 7527172387765978988572) (lf 17044242358287) (lf 17044242358287)) (node (lf 516157) (lf 725164212468531222) (lf 516157) (lf 516157)) (node (lf 1810649) (lf 945863679390810132) (lf 1810649) (lf 1810649)) (lf 3391797))) (node (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (node (lf 102816082649227) (lf 7527109346167288709164) (lf 102816082649227) (lf 102816082649227)) (node (lf 8117504253868195217548) (lf 6272523563778688778248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867061) (lf 7748515307749944885286) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927837191354318991) (lf 7896107262643771342864) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16308936851) (lf 8855419052257054507084) (lf 16308936851) (lf 16308936851)) (node (lf 990910679573217476) (lf 6125012663782550487052) (lf 990910679573217476) (lf 990910679573217476)) (lf 140204578660539)) (node (node (lf 31337759285257) (lf 9372026936926361485336) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107355) (lf 1157559254048997388) (lf 12685107355) (lf 12685107355)) (node (lf 9224371956382669815962) (lf 7748380186566983991310) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408145)) (node (node (lf 1318945) (lf 9372080982320913285148) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 1125988427595989014) (lf 1515681) (lf 1515681)) (node (lf 1876133) (lf 7231817313704694988822) (lf 1876133) (lf 1876133)) (lf 3260741))) (node (node (node (lf 13624369291) (lf 7822104113566684741648) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059277) (lf 9371765740242601426990) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695887) (lf 111059801374728) (lf 1695887) (lf 1695887)) (node (lf 9298276040563618513108) (lf 9224480015829785559082) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674566190327676371080) (lf 5829873772398985314328) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16443187381) (lf 9372026973210245202010) (lf 16443187381) (lf 16443187381)) (node (lf 135804116164759) (lf 909820592612786188) (lf 135804116164759) (lf 135804116164759)) (lf 1153060609606975676)) (node (node (lf 1270064576834273307) (lf 9371657643955939688476) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4094074909) (lf 882794047180668942) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 1126010967047487502) (lf 14832738461) (lf 14832738461)) (lf 3490073)) (node (node (lf 125905692598437) (lf 8855247890182446678046) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276964864197) (lf 1157562553523453978) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 131956697792680) (lf 9224137731262988501014) (lf 131956697792680) (lf 131956697792680)) (lf 3391829)))) (node (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 12215238823) (lf 7600977379558972555294) (lf 12215238823) (lf 12215238823)) (node (lf 1646729) (lf 1107976778603741222) (lf 1646729) (lf 1646729)) (node (lf 17114734799) (lf 909818394529021978) (lf 17114734799) (lf 17114734799))) (node (node (lf 112710479093893) (lf 6862900443329807499280) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452175) (lf 9371846809433940754486) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 9224254817156718952456) (lf 1728595) (lf 1728595)) (lf 135805995245751)) (node (node (lf 30238650343447) (lf 7379472332187444281368) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 1157532865501102088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 747675606019375118) (lf 14564270233) (lf 14564270233)) (lf 2105597)) (node (node (lf 33537051025421) (lf 7379517370382741323804) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341871) (lf 141298653020180) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 111061680554004) (lf 17114587295) (lf 17114587295)) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879653513) (lf 7379508369780556333096) (lf 11879653513) (lf 11879653513)) (node (lf 44535388872717) (lf 1107993271278157892) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 7748398213060121411620) (lf 16577896691) (lf 16577896691))) (node (node (lf 43433863667727) (lf 7527055287578597376016) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702697) (lf 8043744288718243676218) (lf 11879702697) (lf 11879702697)) (node (lf 64327135158293) (lf 9002650696090946486284) (lf 64327135158293) (lf 64327135158293)) (lf 9445854497302812229816)) (node (node (lf 118209782161559) (lf 7896107267041817853976) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416524441) (lf 738678858970333196) (lf 12416524441) (lf 12416524441)) (node (lf 122610245066955) (lf 909811796653850638) (lf 122610245066955) (lf 122610245066955)) (lf 3514795)) (node (node (lf 52228882915343) (lf 9371864809538799108124) (lf 52228882915343) (lf 52228882915343)) (node (lf 466993) (lf 747686058896179222) (lf 466993) (lf 466993)) (node (lf 1777873) (lf 134153975529492) (lf 1777873) (lf 1777873)) (lf 3522875))) (node (node (node (lf 900803498022609028) (lf 3441023) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1053937981860438154) (lf 7527172396562072010796) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1504253957957607438) (lf 9076428662987640897544) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 1675405039931916340) (lf 1107996570148585510) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 26939175854093) (lf 9371846788543219826704) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308986003) (lf 9372062994310682837068) (lf 16308986003) (lf 16308986003)) (node (lf 1098999269854716100) (lf 7748326142271943819276) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9372081034555501002938)) (node (node (lf 84628054252200188107194376) (lf 6420178592157042720796) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325083) (lf 88520215658510) (lf 12819325083) (lf 12819325083)) (node (lf 6241869853) (lf 909820592747003918) (lf 6241869853) (lf 6241869853)) (lf 3522833)) (node (node (lf 270353) (lf 6862963501421172195358) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 1157516374034399258) (lf 2105505) (lf 2105505)) (node (lf 974887) (lf 9076491721079005593622) (lf 974887) (lf 974887)) (lf 3457353))) (node (node (node (lf 42333143965709) (lf 5829873768000938803216) (lf 42333143965709) (lf 42333143965709)) (node (lf 846773498580123812) (lf 9371864819434403758126) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 5436465169) (lf 909809597227909128) (lf 5436465169) (lf 5436465169)) (node (lf 9298262528114529304756) (lf 1126010970671366212) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10403111059) (lf 6862891440528599253016) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925860) (lf 9372081032898448162936) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 9076798002144061571222) (lf 9224137725765430362124) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089087)) (node (node (lf 102814874558611) (lf 7379472334386467536924) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107381) (lf 945844441963970574) (lf 12685107381) (lf 12685107381)) (node (lf 8523604059) (lf 9076897040647423164430) (lf 8523604059) (lf 8523604059)) (lf 3277083)) (node (node (lf 1026919682631073957) (lf 9297978755151535980574) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1026937276964839556) (lf 882795697723179044) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2056427) (lf 9076680872263355498518) (lf 2056427) (lf 2056427)) (lf 3424599)))) (node (node (node (node (lf 2617319431) (lf 3506545) (lf 2617319431) (lf 2617319431)) (node (lf 10920724719606218145800) (lf 9298086841542593069086) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 129206509478091) (lf 111062083256353) (lf 129206509478091) (lf 129206509478091)) (node (lf 17114685615) (lf 909834887203684378) (lf 17114685615) (lf 17114685615))) (node (node (lf 7526974222789667537028) (lf 8043492064049366286352) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226767) (lf 9371900852629469298742) (lf 12819226767) (lf 12819226767)) (node (lf 185823505596499) (lf 1126010966644834312) (lf 185823505596499) (lf 185823505596499)) (lf 1117028513516011702)) (node (node (lf 47832447000599) (lf 7822203197156533583896) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 1157540562082611208) (lf 3825639449) (lf 3825639449)) (node (lf 67626206978075) (lf 1125977980355641358) (lf 67626206978075) (lf 67626206978075)) (lf 3187075)) (node (node (lf 85837127663781805736280076) (lf 7600896313666168111132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325087) (lf 13557309460) (lf 12819325087) (lf 12819325087)) (node (lf 729169) (lf 111061814788116) (lf 729169) (lf 729169)) (lf 3457321))) (node (node (node (lf 9740205143287027277830) (lf 3244411) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 163830319906859) (lf 8043618178033072422952) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912724082885) (lf 134153975898228) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846348531) (lf 9002893903664964468772) (lf 16846348531) (lf 16846348531))) (node (node (lf 9961593105864873598982) (lf 9371765723749927010320) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11879686289) (lf 9371927876426256826426) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 111060069810188) (lf 119311307530437) (lf 119311307530437)) (lf 68727731871803)) (node (node (lf 963857191877664914) (lf 7822338305145354944536) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 67624059232283) (lf 765700456734605324) (lf 67624059232283) (lf 67624059232283)) (node (lf 120410684874907) (lf 6272631653468280750094) (lf 120410684874907) (lf 120410684874907)) (lf 3211529)) (node (node (lf 86441664369572614550798358) (lf 9298113862040845713436) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1564849) (lf 1157518572789252118) (lf 1564849) (lf 1564849)) (node (lf 1712289) (lf 1108000964973576212) (lf 1712289) (lf 1712289)) (lf 3440961))) (node (node (node (lf 9597722763) (lf 5756068777307456864272) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 8855392013067104190508) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448463) (lf 6051171642093026263048) (lf 14027448463) (lf 14027448463)) (node (lf 139104933028053) (lf 7748515309948968140842) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 44531361882121) (lf 9371864802941729341456) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053390684306) (lf 9150548947436481200212) (lf 133053390684306) (lf 133053390684306)) (node (lf 14564384979) (lf 909817294077853708) (lf 14564384979) (lf 14564384979)) (lf 2072701)) (node (node (lf 972878685320454280) (lf 7526983236581629083676) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845856923) (lf 725164211931660302) (lf 16845856923) (lf 16845856923)) (node (lf 8389369885) (lf 909834886398377998) (lf 8389369885) (lf 8389369885)) (lf 3326229)) (node (node (lf 1319057) (lf 8043555122140730982430) (lf 1319057) (lf 1319057)) (node (lf 178125984563269) (lf 111061480194074) (lf 178125984563269) (lf 178125984563269)) (node (lf 16711983273) (lf 9002749780780306956310) (lf 16711983273) (lf 16711983273)) (lf 3359055))) (node (node (node (lf 1207006483456327693) (lf 6641530507245635469328) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 846773498580074636) (lf 9371765743541136310324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7583965257) (lf 9002704737087451774984) (lf 7583965257) (lf 7583965257)) (node (lf 8121147479) (lf 9224471022924181962820) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 8043483061248158040088) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544570728470) (lf 137449759055994) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 8120901717) (lf 9076680866765797359628) (lf 8120901717) (lf 8120901717)) (lf 14093889002893308837950)) (node (node (lf 102815008776331) (lf 9371720694350722990108) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685058221) (lf 1125988427059118094) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 738672804676943892) (lf 6376054815) (lf 6376054815)) (lf 3440925)) (node (node (lf 1368103) (lf 7600896314765679738910) (lf 1368103) (lf 1368103)) (node (lf 1753288) (lf 1157559255659610148) (lf 1753288) (lf 1753288)) (node (lf 16846250155) (lf 1107996569074843670) (lf 16846250155) (lf 16846250155)) (lf 3539291))))) (node (node (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 3691372583) (lf 9150422816960100646942) (lf 3691372583) (lf 3691372583)) (node (lf 14027399365) (lf 765703206922960934) (lf 14027399365) (lf 14027399365)) (node (lf 8389238829) (lf 9224470997635414523926) (lf 8389238829) (lf 8389238829))) (node (node (lf 112710479093899) (lf 7822122127965194256400) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524477583) (lf 9150539922645040398388) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948559) (lf 7231889363602151653384) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672243) (lf 1108019662308687988) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 46732801187861) (lf 7600770210677578252312) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292327) (lf 141296371138568) (lf 12819292327) (lf 12819292327)) (node (lf 14564384981) (lf 1126010966913269772) (lf 14564384981) (lf 14564384981)) (lf 9445881521099733975230)) (node (node (lf 8043618172539944263818) (lf 7600842270470639566876) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341815) (lf 141297579147284) (lf 4228341815) (lf 4228341815)) (node (lf 14967070927) (lf 1098960780235292692) (lf 14967070927) (lf 14967070927)) (lf 3440927))) (node (node (node (lf 13745036271623) (lf 3342709) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342766245) (lf 9298140884738121613342) (lf 11342766245) (lf 11342766245)) (node (lf 120410416439435) (lf 945849391041364010) (lf 120410416439435) (lf 120410416439435)) (node (lf 131957100495022) (lf 1107996569343279130) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 1171471) (lf 7379472327789397770256) (lf 1171471) (lf 1171471)) (node (lf 7583703087) (lf 9372080996614564446262) (lf 7583703087) (lf 7583703087)) (node (lf 1089988771796639890) (lf 639588114242846732) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 113643749955258445950812216)) (node (node (lf 10256777031044749778950) (lf 9297969744653746339864) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416639157) (lf 725157614727577612) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844770185242) (lf 909809597630562318) (lf 12765696389844770185242) (lf 12765696389844770185242)) (lf 3293443)) (node (node (lf 990895282853224602) (lf 9150422815860589019164) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819226783) (lf 141303619682324) (lf 12819226783) (lf 12819226783)) (node (lf 1827025) (lf 1098971775351734292) (lf 1827025) (lf 1827025)) (lf 3260715))) (node (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 129204361732267) (lf 9372080988917983051816) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 141304023040122) (lf 114912724033677) (lf 114912724033677)) (node (lf 1990867) (lf 9002956954059747770404) (lf 1990867) (lf 1990867))) (node (node (lf 783713206245908618) (lf 9371783738148436525072) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12550856885) (lf 9372026963314640552008) (lf 12550856885) (lf 12550856885)) (node (lf 134704738771141) (lf 9002686724887965515788) (lf 134704738771141) (lf 134704738771141)) (lf 139105067032763)) (node (node (lf 13745439023113) (lf 8043744270026546003992) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751533025091626) (lf 945844441829752844) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 9224371956933029675162) (lf 9076536752677232869390) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326221)) (node (node (lf 8191210140627843104918) (lf 9371927859933582409756) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 1098966829831716886) (lf 1548449) (lf 1548449)) (node (lf 16242262244) (lf 6051225692985136201750) (lf 16242262244) (lf 16242262244)) (lf 3178821))) (node (node (node (lf 11476787339) (lf 7379382255796850196496) (lf 11476787339) (lf 11476787339)) (node (lf 97318390292621) (lf 9298276000423524368428) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197967) (lf 7748272096877392019464) (lf 13893197967) (lf 13893197967)) (node (lf 139104664461493) (lf 1107996570417020970) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 82209907429036952849072136) (lf 9371927853336512643088) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11363716799950966136868) (lf 9298276023513268551766) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609976631447) (lf 7748380185467472363532) (lf 122609976631447) (lf 122609976631447)) (lf 8389566525)) (node (node (lf 50031738740763) (lf 8855148809891132719132) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 765690004797399054) (lf 4094124061) (lf 4094124061)) (node (lf 14832804045) (lf 945866981952339982) (lf 14832804045) (lf 14832804045)) (lf 3408153)) (node (node (lf 160532187676709) (lf 7379508364282998194206) (lf 160532187676709) (lf 160532187676709)) (node (lf 117111478853765) (lf 1157559254988521498) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711753897) (lf 9224119716864478986262) (lf 16711753897) (lf 16711753897)) (lf 3277139)))) (node (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 100067236446375) (lf 7896107270340352737310) (lf 100067236446375) (lf 100067236446375)) (node (lf 1712329) (lf 141300801519654) (lf 1712329) (lf 1712329)) (node (lf 17114734827) (lf 909817295017377818) (lf 17114734827) (lf 17114734827))) (node (node (lf 95118293082253) (lf 6198817656675055681552) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 9372026952319524274228) (lf 11745452199) (lf 11745452199)) (node (lf 16174948553) (lf 909834885995724808) (lf 16174948553) (lf 16174948553)) (node (lf 136905775308983) (lf 9224471030620763357266) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1243039680132513813) (lf 6862945483724127797272) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16577388695) (lf 747686057956655112) (lf 16577388695) (lf 16577388695)) (node (lf 14564368585) (lf 9224470992137856385036) (lf 14564368585) (lf 14564368585)) (lf 1056889)) (node (node (lf 15944730714125) (lf 9150395794262824747036) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 141298384551956) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 111061009383444) (lf 17114587351) (lf 17114587351)) (lf 3309861))) (node (node (node (lf 40133852209159) (lf 3424633) (lf 40133852209159) (lf 40133852209159)) (node (lf 11879653541) (lf 9298275992726942973982) (lf 11879653541) (lf 11879653541)) (node (lf 1053962173263995018) (lf 141300801765444) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1657395039200477232) (lf 7748380198661611896868) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 43433863553039) (lf 8043555114444149587984) (lf 43433863553039) (lf 43433863553039)) (node (lf 7583703081) (lf 9371864826031473524794) (lf 7583703081) (lf 7583703081)) (node (lf 48933972369477) (lf 6272532573176966791180) (lf 48933972369477) (lf 48933972369477)) (lf 16712130777)) (node (node (lf 118207768879251) (lf 8043618169236979400728) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 1157507577001721868) (lf 12416622761) (lf 12416622761)) (node (lf 138003542139083) (lf 6125012664882062114830) (lf 138003542139083) (lf 138003542139083)) (lf 3416479)) (node (node (lf 34636696870935) (lf 8043681221830785957916) (lf 34636696870935) (lf 34636696870935)) (node (lf 516153) (lf 1157509776696098838) (lf 516153) (lf 516153)) (node (lf 1810641) (lf 1107993268392067092) (lf 1810641) (lf 1810641)) (lf 3424565))) (node (node (node (lf 110512261177481) (lf 3539325) (lf 110512261177481) (lf 110512261177481)) (node (lf 129205167055019) (lf 8043618180232095678508) (lf 129205167055019) (lf 129205167055019)) (node (lf 990906280989769868) (lf 7231754255613330292744) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 66528305913909) (lf 9224254833649393369126) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927837191354310794) (lf 8043681215233716191248) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12550856851) (lf 9298140910026889052236) (lf 12550856851) (lf 12550856851)) (node (lf 1098999269854716114) (lf 6272586616372495335436) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 138004481663163)) (node (node (lf 48929945329673) (lf 9372080980121890029592) (lf 48929945329673) (lf 48929945329673)) (node (lf 16845873339) (lf 1107974028415385612) (lf 16845873339) (lf 16845873339)) (node (lf 6241869909) (lf 9002758783581515202574) (lf 6241869909) (lf 6241869909)) (lf 3440913)) (node (node (lf 270367) (lf 6862945487022662680606) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 738678859909857306) (lf 2105529) (lf 2105529)) (node (lf 16443547845) (lf 909811797190721558) (lf 16443547845) (lf 16443547845)) (lf 3293509))) (node (node (node (lf 13624500363) (lf 7895891089861657165840) (lf 13624500363) (lf 13624500363)) (node (lf 97318390243469) (lf 8043618181331607306286) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465229) (lf 1107960283042840584) (lf 5436465229) (lf 5436465229)) (node (lf 9298276040563618513076) (lf 945866985576218692) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7674638256168252850316) (lf 6198808653873847435288) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058213) (lf 9372081016405773746266) (lf 12685058213) (lf 12685058213)) (node (lf 16577716439) (lf 7748398199865981878284) (lf 16577716439) (lf 16577716439)) (lf 9445872513900345000124)) (node (node (lf 1270064576834289691) (lf 6862945485923151052828) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8389107765) (lf 1157532865903755278) (lf 8389107765) (lf 8389107765)) (node (lf 9298154428528259072156) (lf 9002956941965119864846) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3522841)) (node (node (lf 99517145063557) (lf 6863008537417445982238) (lf 99517145063557) (lf 99517145063557)) (node (lf 954875284611965060) (lf 747687708901818404) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 136354744303784) (lf 909834886935248918) (lf 136354744303784) (lf 136354744303784)) (lf 3424597)))) (node (node (node (node (lf 882795696314450053) (lf 3375473) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1384489) (lf 8043699237328807100446) (lf 1384489) (lf 1384489)) (node (lf 14027399365) (lf 1125991177113255974) (lf 14027399365) (lf 14027399365)) (node (lf 17114734767) (lf 7231889373497756303386) (lf 17114734767) (lf 17114734767))) (node (node (lf 112711552835717) (lf 7379409277394614468624) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015105872015) (lf 9371864823832450269238) (lf 105015105872015) (lf 105015105872015)) (node (lf 1522266157846528083) (lf 945866981549686792) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 140204310192311)) (node (node (lf 47830836387863) (lf 7527046284777389129752) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 111061480046600) (lf 3825655833) (lf 3825655833)) (node (lf 16711884953) (lf 111060204027918) (lf 16711884953) (lf 16711884953)) (lf 2105593)) (node (node (lf 51129237069837) (lf 7822239228152575868956) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341855) (lf 107762944606228) (lf 8523341855) (lf 8523341855)) (node (lf 778329) (lf 945846087204503572) (lf 778329) (lf 778329)) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (node (lf 6789194545579406164104) (lf 7379517376979811090472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 51132458639373) (lf 1126007669787672644) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846332147) (lf 9224137738959569895460) (lf 16846332147) (lf 16846332147))) (node (node (lf 9961448981879765196806) (lf 7379508356586416799760) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 11879702673) (lf 8855419042361449857082) (lf 11879702673) (lf 11879702673)) (node (lf 64327135043605) (lf 9076437672385918910476) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 118208171532435) (lf 8043681219631762702360) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622825) (lf 1157515273583230988) (lf 16711622825) (lf 16711622825)) (node (lf 138003676356819) (lf 7748326143371455447054) (lf 138003676356819) (lf 138003676356819)) (lf 3547567)) (node (node (lf 52231030431771) (lf 8043708243428550230044) (lf 52231030431771) (lf 52231030431771)) (node (lf 96718788214909369626001440) (lf 1157516373765963798) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105561) (lf 135253487173652) (lf 2105561) (lf 2105561)) (lf 3350935))) (node (node (node (lf 900812294115631236) (lf 3473791) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1053944578930204810) (lf 8043699245025388494892) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14027448523) (lf 9224002615577585745928) (lf 14027448523) (lf 14027448523)) (node (lf 1675407238955171892) (lf 1126010968658100262) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 26939175854089) (lf 7600977371862391160848) (lf 26939175854089) (lf 26939175854089)) (node (lf 102266796671122) (lf 9372081008709192351820) (lf 102266796671122) (lf 102266796671122)) (node (lf 1761367) (lf 9002704739286475030540) (lf 1761367) (lf 1761367)) (lf 9372081034554964132026)) (node (node (lf 828750302635278472) (lf 6641539521041959993372) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845889723) (lf 141296773791758) (lf 16845889723) (lf 16845889723)) (node (lf 8389369941) (lf 7748398200965493506062) (lf 8389369941) (lf 8389369941)) (lf 3178773)) (node (node (lf 1319071) (lf 7527046288075924013086) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 765700457674129434) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16175112393) (lf 6125057705276382412822) (lf 16175112393) (lf 16175112393)) (lf 3490121))) (node (node (node (lf 42334217707533) (lf 6198808649475800924176) (lf 42334217707533) (lf 42334217707533)) (node (lf 792728653582860428) (lf 9372026949020989390894) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448841) (lf 9224047651573859532808) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040562678857908) (lf 9002956971651933814852) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237139) (lf 7379400274593406222360) (lf 1237139) (lf 1237139)) (node (lf 1499191) (lf 141296371245064) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 909834886264160268) (lf 5973401673) (lf 5973401673)) (lf 14093889002893577470014)) (node (node (lf 120407060603027) (lf 7527046286976412385308) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685107373) (lf 1098966829294845966) (lf 12685107373) (lf 12685107373)) (node (lf 6376087583) (lf 9224470993237368012814) (lf 6376087583) (lf 6376087583)) (lf 3293467)) (node (node (lf 1026915284316102788) (lf 9371765731446508404766) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 14430101705) (lf 111061681578020) (lf 14430101705) (lf 14430101705)) (node (lf 1925323) (lf 9224254824853300346902) (lf 1925323) (lf 1925323)) (lf 3539287)))) (node (node (node (node (lf 1543626759) (lf 3539313) (lf 1543626759) (lf 1543626759)) (node (lf 10920724719606218129416) (lf 8043735266125826129950) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 113813212455051) (lf 111062084231210) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772278959) (lf 7748515301152875118618) (lf 15772278959) (lf 15772278959))) (node (node (lf 7527046280383705464964) (lf 9297870661063897497616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 8043744286519220420662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 120410953392339) (lf 9224317867551502254088) (lf 120410953392339) (lf 120410953392339)) (lf 1144050111280234678)) (node (node (lf 30238650327047) (lf 8043564126041450856472) (lf 30238650327047) (lf 30238650327047)) (node (lf 8120639541) (lf 1098966828892192776) (lf 8120639541) (lf 8120639541)) (node (lf 52232909905947) (lf 5682272792713718054926) (lf 52232909905947) (lf 52232909905947)) (lf 3195139)) (node (node (lf 85837127663781805736230924) (lf 7822257242551085383708) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325179) (lf 13557047316) (lf 17114325179) (lf 17114325179)) (node (lf 1056857) (lf 945847186716147732) (lf 1056857) (lf 1056857)) (lf 3506473))) (node (node (node (lf 9740205152083120300038) (lf 3309947) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 163831125213227) (lf 7822320299542938452008) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912724082829) (lf 141303620386932) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880275) (lf 945866983428735012) (lf 16577880275) (lf 16577880275))) (node (node (lf 113809185431691) (lf 7379535378184181071888) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686381) (lf 9298239979323086733370) (lf 16174686381) (lf 16174686381)) (node (lf 134704738771155) (lf 1098955282677137420) (lf 134704738771155) (lf 134704738771155)) (lf 69827243499579)) (node (node (lf 963870386017198226) (lf 9371864807339775852568) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 34638576050203) (lf 1157518572118163468) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003407855771) (lf 7231862345302922264590) (lf 138003407855771) (lf 138003407855771)) (lf 3260681)) (node (node (lf 86441664369572614550765582) (lf 8043744272225569259548) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1564833) (lf 882794047717539862) (lf 1564833) (lf 1564833)) (node (lf 9445732885817342951584) (lf 1126015363751493652) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473729))) (node (node (node (lf 10403029131) (lf 5829855753602429288464) (lf 10403029131) (lf 10403029131)) (node (lf 3020251173) (lf 8043744281021662281772) (lf 3020251173) (lf 3020251173)) (node (lf 14966972619) (lf 6124958618387998687240) (lf 14966972619) (lf 14966972619)) (node (lf 139104933028021) (lf 9002893906963499352106) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 44533509398537) (lf 7822347307946563190800) (lf 44533509398537) (lf 44533509398537)) (node (lf 133053390700690) (lf 9298122900026426048596) (lf 133053390700690) (lf 133053390700690)) (node (lf 135804250415315) (lf 7748371178268217606156) (lf 135804250415315) (lf 135804250415315)) (lf 8389615733)) (node (node (lf 1269787) (lf 7600770212876601507868) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 1157509776159227918) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832853205) (lf 7748515294555805351950) (lf 14832853205) (lf 14832853205)) (lf 3162391)) (node (node (lf 1351717) (lf 6862972508620426952734) (lf 1351717) (lf 1351717)) (node (lf 178126521434181) (lf 141300801421338) (lf 178126521434181) (lf 178126521434181)) (node (lf 15369576617) (lf 9224110709665224228886) (lf 15369576617) (lf 15369576617)) (lf 3539279))) (node (node (node (lf 1207006484530069517) (lf 6862891436130552741904) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 1433647) (lf 8043618184630142189620) (lf 1433647) (lf 1433647)) (node (lf 5436416017) (lf 909817293809418248) (lf 5436416017) (lf 5436416017)) (node (lf 8121147447) (lf 9224480030123436720196) (lf 8121147447) (lf 8121147447))) (node (node (lf 1728659) (lf 6198817661073102192664) (lf 1728659) (lf 1728659)) (node (lf 12416639143) (lf 725156514947497992) (lf 12416639143) (lf 12416639143)) (node (lf 5973385241) (lf 9224254819355742208012) (lf 5973385241) (lf 5973385241)) (lf 17114816759)) (node (node (lf 120407194820747) (lf 6715398554930970476572) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685058205) (lf 1157562552718147598) (lf 12685058205) (lf 12685058205)) (node (lf 8523604047) (lf 747680004065902612) (lf 8523604047) (lf 8523604047)) (lf 3473693)) (node (node (lf 30239724216359) (lf 7822257243650597011486) (lf 30239724216359) (lf 30239724216359)) (node (lf 1753294) (lf 1107975679092113444) (lf 1753294) (lf 1753294)) (node (lf 15772246187) (lf 1126010967584358422) (lf 15772246187) (lf 15772246187)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p29293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc8c18f8f7114713dd638c87171edf17242f442af8e261c645518715154e0abc7b745578e2e1c542e785569ee329f40f482f49edb13ac09f4f69812e00222abc63b0cd90abe15780250e261c645518715154e16ec2db85b10c063de45258f5f117a155c22880710132266c7b38a9d1ed23dd44fb4f69855e00943898717154a16dc1ea83cf0a0a3df24fbc7150e262a9c1b9855d0e322a8c24082b103aa1c5c552870907aa27da7b3c7150e262a9c1b9855d0e322a8c24082b103aa1c5c552870907aa192c27e89f78d5620b4417872f0e621dec3a78805033a03942d0815f036a029c79c89f68aaf1c4c38c8aa30e2a2a9c3018a4b1ef20abc0128717154a1c242db85b107aa0f3c1e483d907c62a7432584fd0aae1aac416872f0fda12ec0ae892b02063d9a550c06d00110abe3898717154a1c645518715154e16ec2db85b10c0618045258a971ef20abc7b8844b08a2018c0388091013222f44cd81d5056215741b98f690e9a1cbc3bd819d033e3db426684f90a0a2a8449584a11da23dca7bcc7130e2e2a942db83d5079e0c947bc8f7d82ba24aa157c7130e2e2a9454e84fd0e2a2a9c32587191546180454b860314961c241e983c90d5620bc398874f055e3d7c59088bd0b920ac433b8f691ef709f40f485ea855f1c4c38b8aa5153a13f438a8aa70c961c24355882f0e621d3c38c8aa30c022a5c3018a4b0b7616c41578f69083211427b4c071012222f40ea8f689ef30c8c1928a3900a224aa7bbc6ab1eeb192426a42af855e0ac451c804f11793dce2db83d5079e05727b8c7130e322a8c38a8aa707c63dbe3008a969edb057c3898717154a1c645518715154e1c242dd85b70b620f541e484d5034e19244cd86ab031e20bc30186010e62292c54b874f08a2024445e8f6b85623da624080e89ecf266c04c81aa9ecb1c4c38b8aa50e2a2a9c2db85b10c92192c2678a9c9ec720b47b0c84710893d7e2dd83d507a602440794f5d8e2e1c642f54f5b8f1e1f3e3ff87ce8edf1cdc3b74f598aba0dcc0ce4f5581f60d82609c1a717fb03ec0044be78b620f541e481aa94db29b45f38b4d0e2616c41e483d50352266c0c78ba694db1c4c2d883d5079e0f245d381ab133629b40048c1305ea2ff4614c35905ad304e38985b707aa0f3c756800d153a0574081892a97fb30a45a6871307a60f246098bfc94db2d3438985bb07aa0f4c1e48a6d00d601940778f55042622f4112807304e6292a7abc5f50dad304e139825d149529b6609871307a60f04035806518522de414f828114d93d565bc87130b760f541e98b2101e2034c45e4f538c8a0d7407d82de9d53174431d8ea89ea301940c54f4f893a1f9e00087e7102a1c927a6c35d03013c9638c87170e263c943114f4b8002010439d871a9e931e4c39dc8390e753d1e27583fe9e8b03f47a1c06500113d0617281e69e7f1c4c2c985be82fb0e740be81c89e7b0aec0f48f129e771c3c27c85710b413ce61e085a9039105e60ec81a702eb05e40ba80089e6f17340fb4f3583b2069a799c5a10df23c5440048518e72214437e4f3183b20de41cc83d69e5f17340fc4f2d856609e20c3c05f001106160c3800703093cae31e8ee897172e2c5c483d69e5317e43124f278f760eda792c5c50d313c5e78b83b69e4718d434d4f2184520c5278fc64105b93c7639b880c9e371cc44174f19908e1fb2404c7351012168278bc7b91e2b214c428476190761d82789c215046d3c460b78f0f8fca1dce41487729e1b01840044f0b8b960fca784c357060e191416f4f0785760df40f48b37966e2cd41eb4c0385760df40f482729803300460183d69e0b076c77d85b707ad1ebe0cf82e90efa20c43d74f038c7a171a780c37d05760f5a0abc1db02ad30265c68b8f07ad301e6038c0907ad1e963d287608f4f1dd440a87a6972b2e4c5ca83d69dff172c2e34efd8c8a171a77dc1db02b5070e0eb839d03853be62fe85c69def17fc2e34ef58bf2171a779c8290e953bc62ff84309ddf17342e34eed8c8a3ba23d9c8530f653bae2fc835b04b13ba62fa85c69dcf1bfc34f4ee58dfe17d431146fd8e161bf2771c8470ef53b86388862f076e206440d87be9dbf1f9441ec82910793b7620583f89db70184135809a9db317442e347f38c82171a3f4c8530fe51f7640b88530fb91ca624d87e90cae1ca44124ed78c123b563d0880f9072203a3b2c8150ec93b4e2d885a901fe03ec2a34ed18b7616c4004800f1d9f002c2284ecd87a60f2400a801304f93b2e76182409d930a041204ec79d561dca762c05d1d651cb639687aa9d871ea4393c0010e521c9a760c5f50e2a1c4c32286d306b607f438c83d30782188c312846d053d1dc60d6816f017a1dc43a4c83b0e913afe07c84eb02851c8639080008fc7003c00447a590761f8a391c7a503c61c8c3c547918e5a1e4275ec7890f413aee75387e09d33000474c81e68eaf20e43ab416d831e05b275cc7ff0fd13ade40a87e69d6b102c2f44eb380260022758c18f021d3abe0828ba69d5b16dc2d8801509a91e2641c87888e8320e43a04eab90521c82754c7170e2a0bcc3374ea790721f1a752c7170e2613a434c4ea380ba03ac0654ea181fe0b7a74fc0f700113a760f28e9b80023a663c488390e353a5e0058e9580ba0022749c8290f491e5641d87949d231c64389828f0c49) (q (ReplayFast.packedGroup 6 0x1c5c57885b70b6216a4324864b0c9a2b8454784cf0c8e13ac0a184ab06160b1c2a48ac11d8205845ea4f658b6e0f541e7800b02b90ba62d883d507920ba27afc3d5079e16dc0ac4b5f8e321c4c2dd85b107aa0f4c1e4844d084601a4036841f15da03bc0d48f3915b223a44e48a2d015a058c5af4f5b90161db279ec06900113cde38c871305361892797c1351df53abe1b9819e95ef0c7c3554ad5842e17c23a8c76910622012399c7330ea12b46429878282ff05fc0044a418e2e1c4c5204acb80be3ce2520c4f30d31091e38c87150e26091c5208af2958b01bc13c4aaf8b8a19b2552c0f311d12a5638c87150e262bcc12388bd917a0022542c5d103f11a063408ae494b31c5c38a871315ea1a045744a418c0a29a2123c7190e26091a49fc7190e2e17c2123c6010c0e2992047c93f0b921c6438b85eb048e023c389871915a21c5456b860314b222f4004893f0b920f241e9827515461c5c2dd85b70b620f541e7863b01f603fc337866d034e0b24266809d07e210640788237051a3cf249fca41011e1c4c38c8ad10e2a2b5c3018a59117a091c38b8ad50b6e16c41e783c905ea28e42678a85127e2b2c53ac64d1d5d290604787130e322b4438a8ad70c06296445e82470f59286620c83f0936b0f8446ecf5b03c91ebe2e48f5c8e6f1c6438b822d0bd5091e04787130e2a2b5c38c8ad107a60f2450c8247011e1c5c3898ad50e2a2b5c38c8ad10e1216dc1ea83cf00e2002c54a8af702ba180c49f8a590a0a0c9404686ab11ba20dc158848101d20b9e39b8754848f1c4c38a8ad70e322b4455182e70e2e1c4c56a83d5079e00942db8aa302ba24fc192850503a6004c3d78a410e2a2b5c38c8ad1056200d456285df0c06296404989b506e6091c54281710c9a04045d3424787920f4c04782750e261c5c56a8709079e0bd4324863b0d56171c417824704961cc453a8aaf0f7a0e241db4aa387a6023c389871515ae1c6456883c9143309f47af47af804a1c4c2dd85b707aa0f4c1e787af01e623740198f668f5f1c4c012871515ae1c6456885b707aa0f3c0ae893f00660b9e46e808d1ebd023e5528011011e3cdc173808f0e2e1c6455142e7811e2a940088f2e811f1c4c38b871515ae1c64568808f0c0629640f685e882e31c5c38a85b70b6219bc33886390999023e389871515ae1c64568808f1eca2a12047c713011e014449f804f11ba1c5c56a871515ae19340b8408f954a0044389871715aa1c5456b85b70b620f541e4808f0c9219343258a85159607a417381a7099e017c3d6c0ff00110b9e2dd83d507a60294051805d01e1023e552801100e2077c38b871315aa1c5456b85bb0b6e0f541e983cf05ce2374078805d011e26d4051855d06e607a4542831f0f5a04047b347ad83a21eba047caa50e261c5456b871915a2023c7af42e7954a00442d883d50792034417381e9014a027c174c05f034d0b9e38985b707aa0f3c5428f6702e31c5c3898ad5063e1c5456b836f154a00440ef85b107aa0f241748101136a069c02f81710e5e1eb417341718e2e1c4c56a831f0e2a2b5c1b7871915a20ac40ea87090f760edc0ba8009155e05c41c58a1885d31c5c3898ad50a0a0c7c38a8ad706de1c64568848105620754552807103be1c242d483d507820ba43d6872f0e9a1d9c3dd80e502a20edc05381110372072c50c4e918bf23a427b7c5bb07aa0f4c02780f2954b173438b8719154a17aa7b3c15d127d2a963898aa5150a1c5456b871915a23d960f48f5f8c0629625a6c5cd0e321c5c11385ea954b3aa41e483d30e261c64568871515ae180c52c82790e2e2b543268b4d0b9a1c6438b87130b760f541e985eb046603cc59088dd01a62de42fc82950c492a8e0f985ea953b0f7454bcf5b03c52a5638b871315aa1c5456b83cf0792192432682f5150929f63bd88470ecd2066399881894db020c0044a4b80220bd2495c3d3079224ac0f8899b801609f2495c5bb07aa0f4c1e48009117a07a402b808301de019c13c48bd87a60f2413e806104e91f5638c87170bd601442f446778e321c5c2f446718cee170c33845f38c821a6a157c00b0011024638c87150e262a9c5518091149502660ef82f481231c4c4cd8717154a0abc38a8aa7079e0f24048864d14fa0bd438c871703e607a42f940918e261c5c552809912560c9438c8aa3055e2a54280847d0e2a2a9c38485bb0b621aac3008833152e1ccc3ea88bd080a02441ec8450917b1c4c04c892b055e2a5401280351ebe22f204cc7130e322a8c38a8aa713363d943008a97153a02642db85b107aa0f3c26a84cf02b23b3407c8009011229b27b2ca9d1336026415787130e2e2a9438a8aa70b6e16c41e983cf0792193453e84d51eca0bd476680ff0c8e174c51c82df07e202241248278953b1c4c38c8aa30e2a2a9c525c603149527de11981f693371c6438b82af1edd024603887130e322a8c38b8aa5055e2a54280847d0e120c94355882f0e6202440e9874f1336023c45e82b101d1024603887130e322a8c38b8aa5055e2a542808715154e27dc30088bd01222a5a51cc5b707aa0f3c74f815881331c4c38b8aa5055e1c545538a9d0c960264785800500263dd453640998e2a1c4c5538717154a2a7438c8aa3055e16ec2d883cf0792180454b845100e23dd43018a4b0122026445e899b1ece) (ReplayFast.packedGroup 6 0x30c191812d1489030e389871901aa2a3c06b8ae50f76074438a87130e322bcc1b98709105a1c5c57884f902660edc40185b707aa0f3c1e4815d025a030c006813185ea192435540c387aa0f3c2db815d01a2015c51c87130e2e1c6457884f90e2a2bcc2ae81d101061c240618a2d0afa168423d8aa3081a2d7a061c7190e2616a41ea813101220e1c1c78ac114ee030c0be412d87aa0f3c2db815d004a1c4c38b871915e213e4401874d0e2a2bcc2ae81d10e1201440238ac708fe168479d80e70afa2bb40538a2d025a05fc79c413381061c6438985b707aa0f3c15682ab054a29145328a77180609140ae80471471035e38987190f761c54579837303a21c5c5788709026604bc09a8a2d01220c641c883b70e261c6406a8a8f0e2e16dc1ea83cf02ba035c0bb88e9009617c20bbc0830e321c4c15682ab054a29145328a77008e300c122800881af1c64389804d00a223a41568a4481ab1eec3c287670e2a1c4c38c8af306e60744041871715e21c242dd83d507a60c7c0b9894d02ee165c27c850115ca2b1c7af8133026a28b40488391076e06fc05380ef11d2035c38c87130b6e0f3c1d882ad01aa29140df8051145a04cc77d40d78e261c6438b8af102ee140456384f915ca165c3b38173129a0c7c3dd87850e2a2bcc1b981d101061c245978133026a28b40488391076e06fc15680d7148a014458041778e261c6438b8af1063e1c54579864d105a05d638486aa82e70c7c0e8850502020542041c7150e261c64579871715e201c4174894d03a614141928681151e020c5b2808305421c4c38c8173145a0ba44a681d30b620f541e481a702be017c0ba836f00122b04421817707161ce457687830aee06f21b7c7150e261c64579871715e21a04547864d06de0a84384805f02ea0024560817715da154c35e86e89037074c2ae81011d5d1cde2d883d50792069a041c7190e260ba44a68173145a045c57281110d022a3c15080830b6e16c42d483d5079217cc27a80ff0012017402f8f8302022e1c0d68b568be71c5c389830d0be51a0604183cf07922d3417a8083169a1c4c38b871905d2253438a863b0b9219b439b85e910361ec41f18a9501ee0b247be80911e461a0254ac2a10b7616c41ea83d307920024762806100be03c40d382750149206e0418b4d054216ec2db85b1099a03fc0048063152a112c047479d90361e72791c7170e263c8a340c7130e2e1c6457885b70b522f2c27a86808f631c5c38a84c50c7219b23d7c0f5030d0bee418876885431c4c38b871915e20ba44a68011002629d432483250a0a1c243d786ab105e1cc43de882b0e721ec42e4817102e628b404181fd0542024408a839105f529d638a87130e322bcc38b8af10b6e16c41e783c914e905ce56587130e322dfc004801300220ba44a6871515e61c5c57885b70b620f3c1e4817314e92dfe2d483d5078203dc07d81c682e72dfc31d86490e261c5c38c8af105d2253419285050e2a1c242db85b10b520f541e0800500261ebc2e486ab0cda20b441784cd0e5e1cc43bd87bd05420b7c0b98f6d038d05ce389871905d225340e980710e2a2bcc0af81731eb22722150c0830e261c5c38c8af105d2253419281d30e2a2bcc38482c7041a2b0453b836907120edc15282a111d202345324b7f8c761c5c38a8f8096cb27242ae81011d5e29f40a84b5b8f7a0eda565c3d500ba2b2a041cb7f16b6020c74f40858e5e20b435540838e321c4c1ea83d30782018402e805f16ca0a7c79c8a77145a02ac474808501062f56123808e96b71c4c38c82e9129a2d6c5ea8b6516fe002438a8af30e2e2bc42d883d507923df4547864d1eca2e9c08080fb1f07069c4e44f6585d22d6c3898719129a2f545b28b7f00123df438b87151eca3e062e4866e9ecb1c6438985b70b520f3c1e086350c720c5427a8f649efb1c6438985a907aa0f0416480fb0122071c08a8a2c96ff1c4c38c82e9129a1c54579871715e216dc2d883d3079e0f24008800b002608dc2f585c914eb135417a8ae114ea2a3a5b2c7150e261c6457985b10b520f241e0806100ba017c0318b651d820d842a48b7f15821af45764bd596b61c4c38c82e9129a16ec2d483d507a60f3c1e080a7039628b408b8115035a2b940488f8117aa0024008800b046e03c449f88e9015a0fdc56c4bd580c2017c5ec8f7d17a93e0638c87130b620f541e482c901f62a3c0d38b87020227225adcb5b0bf21c64389862308c22f0a7bfc5cb0bd13ca616681fa976f1c643898f2896b72edc5de8f7d16b61c4c38c846d0c4617dc5e14f7d8e321c4c1e983c1014e0a0414f8a769ef3074c0aa80e91ecf1da4418874e9ecb2b9408e80908d9f17342f442e99ebe03dc7b28f5f022201c438c87130b6216a41ea83d307820024030805d00be018c1748f39139228b47b38f79012204d4572857d1efa058c0b08aed15821524367830b053e18927bec7150e261c6457983730aba074438483c9078206743bc87810e721cd43c1884d037a1ba41c586b706c22b027bcc7150e261c6457983730aba074438485b10b520e447bc819d0ef21e0439c87350f0621340de86e90aee1adc2a48aec9ef30e4438987170e322bc418c871515e60dcc2ae87090b6216a40b18aed0a921adc76086e905f6210c7b8c8530f613d9e389871907aa3ce4516871515e6))) (q (q (ReplayFast.packedGroup 6 0x1fbc25c81030269021638987170e322bc438a8af3009604441b9855d0b6e0f541e780d4809b012c08887150e261c6457983730aba1c5c57885b707aa0f3c026815f010a00940488ae101ab04d427e81d1064a040c0aa8a7d03350246042804d0e321c4c0488aed0a7a01b42db85b101aa1f8c26640d58a823b4a042c04d0e321c4c0488aed0a823b4c38c8713010a035457040858e261c5c38c8af107a60f041e483cf00960444782894d064a141438a8af30e12192c042812c81ab01340368009095a1c4c38c83d307820f241e7804b02223c144a685bb07aa020c07988e9009a0244576853d01862b1c01a8b01163a01d424d8aa30fc2035c38e8b150f8e0f82061c5b70b620f9c26640918096044438987190b520f541e080910ae615dc56c8a2d08c6072a048c519009a01b40af804b0222063404187190e2616dc2d483d5079e0f0407d818303960564048894d02062b842dd85b108c610ac1fd800907ce1142048c04b0222020c38c87130b6e0f541e781591656030c4a6404d8096044404187190e2a1c4c2d483d50782071c516804d15da058c2bb8b3307ca253408a80910186040454780d517da17ec16386d681ab1c54389871915e61af41638ac081871c4c38b871915e20c94282871515e60dcc2ae81d101061c242dd83d507a6066c3bd872f0ece200c0aa85a1004a0374552404d8096044438987190b6e0f541e78135009a1c4c38c83c10b52012c08883d5038e28b438a85b70b62045c08a8ae5012203540618ae1093e151c27a85fb0d2a1b4a06ac7130e3201340988ae10187040c5c3404d8e261c641e085a9009604441ea81c7145a0f240d881611582030c1b78ae107ca2534081804d0d6e0d8403780d500110f9602581111ebd0dbe3898719078216a4025811107aa071c5168161158216dc1e782a1826204d60ac894c82631c4c38c83c10b52012c08883d5038e28b438a8af30e2e2bc438485b70b6214141928117022a2b94048849f09ea151c33c86b7026219341638a8e82630dcc2ae86e91ec61a9a061c7130e320f042d4804b02220f540e38a2d02c2030c560404d8e2a1c4c38c8af306e615740e880830e2e2bc438485bb07aa0f4c32584fd0dd22114424884d0e5e1cc439a876710061fbc3c085a109763abc21a8aa308362b6423a847111d22b1c0798f6f009a0094522894d0646055206ac7130e320f042d4804b02220f540e38a2d02c22b040d787150e2e16dc1e78131026a2b840ac80d5129a003c08a8a7501220b1c33841358e261c641e085a902220f540e38a2d0b6e16c41e78159129a045c572849f02670d6c2a341318096044438c87130b6e16c41ea83cf001a00540ac894d022e2b9406a8ae101b7127c26640d58e261c5c38c8af107aa0f3c02581110b6e05644a683250b760f4c04180f311d21c54579837303a21c2409680d50e5e2cac58387bb01b60eda06bc7190e26003c1f283e9158e2b8406a81308187044438c87130b6e0f541e782cf0122056408a894c809704cc061804b0e5e020c38c87130b7616c41e983cf07920f0413e8451089e299409a8b3704be2cfc03782a11da204b406b8ae107c62b1a150c08301ee2cba09ac7130e32020c1e483d3018609f453285b10b7604cc22783d500e6098413188e917e62ecc079806f01ee3b42099c0c301060f4c1e4808f04fa091a061c13301860034025872f0fda1c54389871915e61574041871715e216ec2d883d307920a84228844f07b20f8c2e98ae10c9613f425d8103129a04d40288ed1158a07da150c13301860034025872f0b6e16c404782a106de11ec18f84cd01f203f45c1818f175d11ee1b7804b0e5e030c09982a1011e003404185b70b620f4c1e48b2f048e13345a2827901f20e3e0378008863f020c38c87130b760f541e983c900ea01e418f436f81861064099431f91d22994077831984f2019c00442e98eda1cd441a86aa8543023c00687150e261c6457980830e2e2bc41e983c915c2192c27e824704f20a843f6877b0aba0744757843909750a8604187190e26040c4a68135009a0024474806f00ea2d120bfc5d307e505f613c8177889e2f5209ac3d5079e16dc07b81588267030c119893e81871c64389804b0e5e04b4570877b0266030c389871907aa0f3c2db815d129a040454785bb07a6020c07988e9158e24fc06b81e900e62992099c7130e3216ec1e983d5010603cc474871515e615740e885b11d5e01d4551845107c62b1c098c7130e3216ec1e983d5010603cc47485b7079e05745838035129904b638987190b760f4c1ea808301e623a43f6877b0e2a2bcc2ae81d10e2e2bc42d8864b09fa035475784bb00ea0f642288aa281ab1c6438985b707aa0f3c08180d481af1c4c38c85bb07a60f5404180f311d216dc1e78b01006a03560ae894c81871c4c38c85bb07a60f5404180f311d2012c39787db0e2a2bcc2ae80c307b20f8c047807508f610ea061c5b70b623aa426a404b8e2a1c4c38c8af303a2020c38b8af10e1216ec2db85b107aa0f4c3b3882d01aa2a3c025894d0a0a0c940a98151004a040c0798ae111d200cc01a8a45158e030c0f48a651eee0f8c303808e81871c241e783c90261012e2db83d5079e056404187130e2e1c642dd83d507a6030c47480f3009601342f840c38e261c5c38c8af101ae2b9406a8a8f0266) (ReplayFast.packedGroup 6 0x69c02f8bfc8187010c38a871307aa16c41e783c903560bd44e681011521013e02187150e2616dc2d883d9096e013a043c0430e2a1c4c38b8af50b6e16c41e783c905ea1354042ca910c9e2b8a027c4d515c501264058752808f0ac424080e48087172432487150e261c5c57a87190e120f542d883c9010a010c7ba804703562734024894f064a1414355882f10621d3c0278f6f0bd5013e0e8802500961c5438983d3079223ac02982b1090208cc0434049810a17243ea4047810a172438a8713008e1f544a7404780e2021401286490e2a1c4c38b8af500961c240e983250a0a1aac41788310e9e011c7b588ea808f1c5c0428f750b921c6402785ea8087021401285c90c921c54389871715ea012c38c870907aa16c41e48005001e002c0b881ab139a07440248ac90be211f428080470086253c475832505621aac41788310e9e03a4039892b14d1012638a8713079216c41ea800b035627340e8800d004a192438b8af500961c241e98049008a253c47583250a0a0ac424086ab105e20c43a7808781d201cc13e8a68810b172432487150e261c5c57a870907aa16dc2d883d3079e05744a780c30222091c04280d71eba021c0028011046e18ec185866d027e05ce27584cc810f1c4c38a894f07aa16dc2d883c90f5e069c4e6810315c6133407c84eb00122b2c09e40858e2a1c4c38b8af507aa0f3c2db815d129e141419286490e121aac41a880b0eda074c061811102a63dd441688470fb616ec2d883d307920f640cd808707c62b5c15381ab01e62734475817300662a44523808517a90a9e02584790e2a1c4c1ea85b1079201c43d781a7139a156c21d40878e2a1c4c7ba819b0e1219241ea83cf0b6e05744a7871715ea030c08882470b9216c41e48ae307ea040c4e681a70356021c18f419b87ce155a061c36f1eea1c54389871715ea19241ea83cf0b6e05744a783250e121414355882f10621ef440281d30b92012c1e980d708163d740088171046e18ec2f9866d01860f940cd8aa7058e08345618a79054e0e241db836706ca27340498a6887cb012c38a87130e120fdc24f8adb15de11cc2b985a10aaa15444e6809515ad0dbe7ba87150e261c5c57a864907aa0f3c2db815d129e0c9438485050d5620bc418880503a6172402585b10792035c205836f07ee2b6c239863b0cda133424f84a115de00242b9805f0b42069c2aa89cc86df3dd420580d70e2a16dc2e487170b6216a431d866d0b8e133407f80090956018c02f85f50a910a8631a81358b92171a06ec4eb0279035e06e8bd501ae04d4150831f8b9e1c5c38a863b01f619b41f4800885d3003c50c42a18b76092e2d8845083371c543898a5903362ba2123c1d3064a14141748150848b202c3c041a98c6a171a0cdc11d179505de31d85c6826b0f241e0813502ee0d8431d819b03522f520bbc5bb0b6218dc12281770bf6113a0bbc5bb0b6205dc2e3424597aa037675480dc835316ec2d8844f08a217fc2e785c683370a840bac24b0b8d04b609689c71356059c4b6413581ae04d4122819b02ea17140d485bb0b62113c2308ef0825b04b45058163157906a62d883c907aa06a402587150e26023c21782470c020c7c5ef424780961c543898601139905d609a85b10b7605d42ff844f011e091c0ba87170e2a170433783c90e320f4c7bd4175826a035c0ba431f95de059456142a187a60f242e8827c848b1c5438986370bfa1b4a0cdc13501ae16c42d485490a8e17fc31c817582ea095a0bbc5cf08a105d676c80dc826b04d42d883c901ae1c5438985bb07a63aa431d827302ea1b4c2fd817682eb0f241e98ea904e616c42d485471da600245ea85bb0b6211441f587b0826b0f2402587150e260f4c09a8ea904e605d40cd8ac30c06294a0cdc3c907a63aa413985b107aa06a402587150e26066c577860314c5066e1e483d304e61c5438983cf078205944e6897d0d7a30ac5a9825d180105d61e483d304e61c543898b3317b22fb45e8825d14d2298c35e8a52826b1c5438986370da904c61f1845081af035c0988bd5083e109404841318b7616c40bb40d781ae09145db412d82ca058451440dd87a60f2413e40d787a60f2413c40d5868a08fa048c7190e26188a041c083111a01e4459408380ea01dc4be404b8e321c4c2d883d50792020c02581ab1391013620680548097020c38987190b760f541e983cf07920f040258111009a03cc78288e9129a037404780751602051c595408587a60f240f4827c809b013404185bb0b62035c09681d10e2a1c4c38c8af30aba0dcc012808515c2024406a819d01060f4c1e4807914ca3aa413e412d83a21c54389871915e615741b98025010a2b8404880d5033a16dc2d884cf09aa003c07f80dd063e023a06ec5b1009a020c2dd844e81ab013404185bb0b62035406bc44f1545035606a87130e321c545798025010a2b8404885b70b62192426a83c9001e133c07f804d01060f4c36f824717be0c7c13c8b530bfa0d6429f86d681ab1dec397882d0e261c641f2894d0e2e2bc4282832502e9024602581110e321c4c2db85a907aa0f3c1e0815f038e28b40b0816315820a845764085809a012c08887150e261c6457983730aba1c5c57887090b6e16c42d483d5079e0f0432584fd010a057c0e38a2d02c62bb42a485450d6e125437488490e62)) (q (ReplayFast.packedGroup 6 0x1eae17082dc810b074c042455780da155a206c4ff08191e6e0e88eae8f070cbc78046ab8e1e1aaa354c70f0d5106760e8819c833307440cc419f83a2067a37cc70b0df11bee38586fa8def1c2c37b40e183aa0382071c1d501c503a60ea80e881cb0754072415583a605520a8c1d302a1054e0e981528dd31c3437447818f8a1ed2395c7b70e551d763db875c8e8f1edc3a347778ffe1dda3adc7ff0eb51d163ff87448ef720c43fa477590621fba3b6c8310fa51da642387fa8ecf214c3fc4759902a208a3aac8150ee91d4e40a87588ea320a4408474390521d0a39ec83b0e791d2e41c88208b4320342d04739900e168239ac8050b411cc640185a08e5f20042d043b78f820eda38dc7bf076d000638d80008e571cac00041bd839e06f2073c1d501cd06fe0e781be8337004c0cd404f83b6013a0bfc01502fd0a9e1bb82a6808f0754023472580223b6a079c1dd01e503b60ee80ec81e3077407840ef83ba03ba0e5c1d70395071e0eb81c682bb076c0ae415983b60562379c7150de51ad638b86b4838b075c0e241c983ae0722383c7130e0d1bc638a86f08ddf1c5437746ed8e2a1bb2375c7150dd50f9e0ee83e68e3f01bc778471d843a0edc3de870990621e6a36bc6dd0db11b561db85a11e3a1f0a367c7b9076d1a9e1db87c50f851a560e080c88d0311b41ff467780ba03ac04f467181ea07047a8436f80ce0dba280c5fd0a01199639280008cb30a3410a462f80ce033a2dbc00b0f5d156e38f80008a031c5438986450a010f561ea85bb07a603c400580ee8aaf14f4218450186b61b4a27ecc3b0a462f7a27cc7190e2a012c57586bb156d12863618edf093911f63d586c30f6e210223dc6bf0d7a010a23cc715011e2ab435c8aaa88e3293c35d8a60888722d446b80b5113110ee05680af13c110965678acd0c06295a20fc1ad003e02f40008eab0e9510360e8810306420552201c6590cca171a1f3c493058a03c21f2c48b0ac216fa1b2c7110c5d0c7e38a83330cbe1ad20d5c1d903550a9e1218f2c84970af413c417d8c82056e07f84aa81af075403a855b033d030e0e8837100e6067a043c0011d8e05a2042c3250a0a16843a88150809f14340ac404387920f3c2d885b707aa1c4c38a8043009e035c0be8067010a030c4a784d5063e021c57181ab139a041c54882f5001a28e2061c0c3010f013c042817d00ce035c021824b174e002400680868187035c02187150e260f542db85b10792135418f80c2810b035c02187150e261c5c57a83d50b7616dc2d883d307920c7c07988eb03aa02140888f73129e0c9428282a710621da40a884d5018706ac1b240858e261c541ea83cf0b6e056c4a782a710621da42dd83d3063e03cc475871715ea141419281d50e32021452385eb006617340618154810b1c4c38a83d5063e0f3c2db815b129e013c38b8af50e12141419282a7106220bc355817d00ce0f9404283e687cb16ec1e983d501e6019c2d483cf07920f0411b828d018e071c1ac827d04a1021602187150e261c5c57a81ef1d5a0212153c7130e2a16ec1e983d5063e03cc47580d70096075402780a70e9e0a9c023417d82fa0c7e38a8713063e013c02e8403139a0f940044403879216c41ea831f009e0174609431f81ae002c008831e87cf00245f389cd07cb035c02187150e2616dc2d884d515c6092c0818a39129d092e38a8713008616dc06b85b109aa2b8c5d38b99096203fc5d1417d87a60f240be827917a905f62dd824b01af013c1f280d700ba019c03485bb0b620f4c1e4817c87cb010c38a87130e2e2bd41ea85bb0b6e16c41e983cf0792003c0098015035603cc17a815d139a23ac548894f02022e9c583864f006a2b8c1f38ac881af002406b80430e2a1c4c38b8af507aa16dc1e783e5174e10640ae894f08062b8c3278a91059203dc5bf8aa71706045451940d78e2a1c4c1ea85b70b620f3c1e483e5083205744a7840315c6040c4e680d70355100e02185b70b6203fc26743e58b9619da1b7c28d04b10d9657181031399013e02781718e321c5c2058f7e809f010c0278b7902e2021a191ca9707bd013e0b8804f082a102c18fc0430e2a1c4c1ea85b70b620f3c1e482f502ba021c26a8a91129e2e9c0828ae2809f013c02587150e262b2423e871715ea140420187d7101620d40b880430e321c241e783c90bd2172c17a808715ee2a42027c7150e262b241ea85bb07a6009407888eb01a6013a153c0710e2a1c4c2dd85b117ce11444e6807515ad069e191821e82e31c5438987170e320f542dd83d302e223ac07884150d9d05c60b8841502e20034068823300ad05c602187150e2616dc2d885a9034e01c4008804f159205c45d38b4d08162e3c26a8b9915c612c45d180ff0c8e0024254805f00c63b042a442478c7e3a920b8c7150e2601c40278ac907aa0f3c2db815d129e010c2d880d7139a040c571840b09a9013e389871507aa0f3c2db815d129e010c38b8af5009600d40b88b21009e2c1a0d3c7130e2a0f541e785b702ba253c0ef80430b620f240d581a7139a040c0808ae3152213542e9824700e629a40f48f5c848f0f6438a87130e2e2bd402583cf07822c040b880331592291c1f18f0717a9069e5958b0701a62d5a0cdc44300c602720b8c50509020ac40ea803501d210143aa87c50fb1035e1ea85b10792) (ReplayFast.packedGroup 6 0x150c62387150e26062c5ef84fd035a28a451386bb1405010e38c87150e2616c42d483c10b82170c76c86230c4a114c13f808f0da6010c621846d048e29045b9854303962f0c00f817918460f54779818b18062f7a0c5c06b01f6062a1eaced902f2308c7488c0f0e2617042e1804318861c64311846d16e629045e1801f0e2e1a641fb869b05ee189413f879715aa082a0bcced90e2617040218c430e32188c236862507a60f0411c85f3053d010e76c81791d22308c38987150b82170c04786d3188e1c5c1e983c90b92173461f8bf904ea1b7c12f80430cf6299a0bcced90baa303a047c5c10e321c4c3118ed902f23b64047877118461c4c38a85c30b821b4428c833b0e32189413f862308a60f4c1e080a7053e09043d485cb0b9217345f18bf90a7e097c5ef841f0e460c2c5e1408f8b963b642e087190e26188c047817988da2dca047ced9185e16ec2d8844b0b821c643898625014e023c21c8b45084a2ef42e087190e261894126824307aa05e2212ced9185e023c21c8b450b860f241e08c2306c230ac02f80090016004458c8bf90032211a047c0a71db216ec2d8844b188e170438c87130c4a1c5c38a83d30782023c212829f0be6310c33d8ad30b921b7c61f44258b761c4c2e087191db216c42258625048609346038bfd1db2311c2d885a90a9210947528008980f3b642e087190e26189412185bb0c4616a42d8844b188e09fc22985c3000a0d642a48bdf084a107c27e8bc317b313ac255477184720d7c3b84bbd8b620f2412183591e6a02825b5c2f505b505e6051817900112b3e38a808f159e1aec23c47718e261c542e085c30da60cec36885190e32189413f862308a63b642d885a907a60f3c1e483c11d8215142808bd9180e3cdc0e48b6b0ee22ef2212c7190e2a1092783c06b06b2095a782c30b027519de00586769e0310e45a24efb9e361cd2778c40107bd3ba625883de902f0ac4240881706c93b6e3a8860a8097012c30080428ee3007c3b849ef940227bc08e89029db317046004ed380de095a768c06f04b12ab6302860315593b1e13a809a9d8b1b9c36a4ec384d600440fb4ebf8c7a13d275ec00d044a07da757c2e503c93ab61ee8eab9d4e1e825decbbd06163afa5f1cc3f185e2f8c61d4ea581fe13f20bcc0050b620f240bc4c2b87920f047aa4c139d4e0f7a601c1ad0179300638c871308c2188a23ec47d04812fce26b87c097db0fdc2f44be39d721f3c5f14be78962125a5f1c4b107be2b8c24b4bd59ec21cc2551caa30fc92f46035835f04b121461ac8258902f214440b4bcb84ba1e240f14bb7844a08421dac1d50e721cd439982fb01ce0ed40aa4bb38abe15225d7c3d705fe2e9e115821297470e9c0e4405180a20cd40ae4b998a1e141c1fc4b6f96da2dbc2df4b8f804631ca5c3c6430a7e03f42544b83856e03ca5bfc40107f92de67498a5296cb3b0c11f4b5f844e084a5abc7430e412d4e078809e8447088c17f8212969319943aa816a968f071c0674b3f86fa0acc1eb4b3381a62baa564c6db0da6158c5644b2f96922d1c1eb4b2b97c62f841eb47dd88aa1f741b24b218c6e19a436c4b1d9d8608f258ac4b10cad20be32282ef105d2c1e78d86aa890f121c1fd4b01803a1caa57bcf170df52bd617982da95e7004474a4af187f62bbe2008a5895db17347764aeb84c201fa574c5cd046610542f64ae589322b8e2008ae189ae0ff2531c22704211fbe20587ee91d3106447440a589d63d1c1fe848507fa298c20885368143029400180a095b7190c25484a709ba14da56cc45b080d2b5e17b8838959b1b6c368837b0de5272612f89c8959708342f84ac987021bca563c6190be12b1619686b49587116c560c40f07f52af607f82dc954f08442f28626945b0fec51683fc954b1e2c551ce93047d2a5e2e5840b07e12a5642283e09523007c3954a8f8b9e13141fa4a798bea3bfa53bc5cb14eb190c77445378a5614dc2df4a69803e1c9a532c0ff0951298e32184aa94c308ac1084a59908a0f7252bc5f512d9294e00d8720948f006c3324a45893200643f34a39851208a41084a2d88d213d250cc01f100d273600c8d2493930c2c39149c7830607640d085be93571ad42f8497d896a12624b6c6370269253e1858212929b1f9c24c47478e8e1f42203c40707f524fe20583fa925708640f148e9801e3c2a46bc40b07f922d62f685e9066e22ce28586b490a717d43228efe90933af411e484784be201a422cea70001210e12f81e690830a0411e483b842e084a41cc147003604a43b2866490630064393482f869e0b72416c81906c920a624680f0904720b47b086e88443088410848218512084240ac0d300fd204610b81e2901b0bdc10a480b89ae114c1ff48078e4200047498789047e20160f387ab86761eaa401c01b0e4d200675c878e8fff0a6c10847fb88da0fea1c2c3850de51c8e10a821304fe085c39147f99d2609fc11e47f5848209fc10a47ef88a60fea391c72304791fb625987b68fc7006406987210e8601fa3edc7270fb31e3c3d487c48faf0c2c10a47d58c8a03dc18582de8fa71f2c3a8860c8f8f1cb43e2c1e3047a1f0e10b827f04211ec62fa87b08f8312c424c47bf901221623dec5d3002a0fd23ddc64506ba03ec16e47b99d7212623dbc4990f6b3aec1f047b18c6e3b623d7c0110f5d)))) (q (q (q (ReplayFast.packedGroup 6 0x2a0600e80411e92082a4c6c21714ce2d0400285b9079a075c1e385b307a20efc0ed81030202140459b800d03de2bfc5408147099a0374596404b804a299c5a083cd03ba07641e881db110223dc013803312e22f8c13f8f9505ee083411b8b3903de082c594898d0f3204140254f9583b6076447b81d712b6001409d8995022a2cb25f1c1d903ae256c0ee88810006031c7cc898294cf003c0098aff077e0f441e683c7002a2cdc5f182170432299c59c4be3801e004c57f8b291f2a051c5f14f9981562c9a5f1c00503b6075c0098b2d02762f8c1878f978baa2d3a7cac00f00262bfc00a8005079a0f440ed8911046e2f0c5968f4b80363d2a7c9c73d0ab5299e2dc85cb0bda17bc1088213061a2b1431d8a669f2300140a38be29f1f0cbc19382129f1b1d6c3e78727021a00bc1ef4f8b8a4612727c4c34d07ad3e1e0c08565035509ee20a83fa84ef09dc1e2827a9ecf0ac4240836489cf0c9428281531ece039a0e4c0ff0c8e3e2416f81c3073a07242738f869f13191c07f83a3184607247c3c58b09553e16291849a9f07171410a821305b60b7c1cd82b5065e0bc41eb4f818a1e141c1fe4f7f89ca0ffa794c5c31e5109be137827107ad3df624c8f7b9d760f7a14bc05d052e031c1d182149ee701a47b94f7787fe189c31485f512e93dd62fb8f7388ce10b2188c31104293dbe3ae87d09edb089400685cd14c607e475e8f6b84260e84193883c9ecb174c0fc4f638656084a2cac3fb07fe142427a43ab875616540e44f5f83de0842493c26b124d3d762e683d49e2f17440d4492784aa095c4938f169eb309ac2284f558b121b343834f518bfe0e841cc8ed09e773d5c36d86370de5164e2c98f39874a1c1a79bc5ff1d521c7c799c3fb07fe0f962c283e49e6316445d14f17802209ac7618f051e2e07ea792c6df0cad2f565ea86e89e4709fc12a4f1786ea3c5a78ec5f904a93c5e15a83d68f931f241ef4f0584d60044761832f03f53c0600682251d993b6614d82149da7159c2df4ecd83ee0df40fc4ec189e604fa754c06f085930ee033828d0bf20dbe61d836e9d4b09641bb82549d230a0c1618210988f17e412b4c43845a084261fc6cd12e90f9628483e4985f0844617825898770844617c255073230ae1948c0298470e8c09c85910395303e030827c980f17fc7694c0385760ddc1eb4c01844e17ba5fcc75d0fd52fb65d88b09175f07740ed8bae97c72ce45e18b2c97bf2f4c0c78b8c975f00345d74bc383ae076c7824bbd83ae07641ac8180975f08940294b7383ba075c5a24b4d967e0f825a2c28d018d2cfe75d849a9633191c2534ae7851e085256dc6ff0d312b5629d842e95a7191416e4acf85e60b6255fc64505b50e0e02e80eb001619dc04e83831e692ab63478ac49557141c24f84f492eb163c4ba4a89819a032c2c88139074601940e34975874a1a5c38345178a2e0ce40ae48a792ea01d403c88a692eb25d403b888094fb0b140794a738a2e0562538c5df0b8d299e30985c694a31bc4526c5f5148325b437949c794fa05424d9c5cd03e9196e32d83810b8e17d437849918a76190c21780070951249e03082550736095a46ec5610ace12a2405c5f700c6111421640bd803e1d243b080bd101604aa45ec22b060a084a021c043175d20f60218b3e814b010c05247978086271a3c1c04315b514de021853687cb010c1f2477180861e0a39bc0431e6116fe02185be87af010c1eb471986fe03ec79a4717908a0f7a38ac5f3144d1c4e54489270206264234ac163135118162fb85c68b7729c453986b914dd16c6400849a8b5310842e3450191ba0f7a021c0430bee300227ec44f0026112a27cc261047911ee2c183971e6511e625887b688e3160c1cb86d4884b190c77c43d58c7a3be21e9cf150df50f3e4d98a1702c22aaa1e4c0fd0a7e060a1e0ca4d12ee05844eb424792a627740b289d482e303ac02a4095907a1b02047c3450481012e3e783de8087023c02187190e2e1c543898e911846025410886250c52085c2e285f5188e17a45a6817108020fdc5fc8c2f0d32097c6218a9d03c6012c3c58e93047e19ec34186bb15cd02560478e911846023c02187190e2e17ac5a6820d17f2024612f8722811f010c38c87170e260f4c1e78c0f011e025413f85d5188611b4792824709e617ac2f48171082a024461d8bc3042e08dc2008c2f0b8a008c34d82f704163aa43cc8c3f0f9e3ba20bac0650d29025604787190e2611b4314408f811e0f4c1e0829f0e321c4c312808f181e0f4c1e0829f0e321c4c2e2862900861c6438b87130baa310c5f68698811f303c021808f0c8e3bd2047c501188e2dcc38c87150b6216a41e48543011e03dc212817500d60624004809507aa11ec23c804b0d722afc5568a51012606aa1eac0950e2a13e4567804b0c0a11c476680931e0230ba04ac5bb0b620254227417596e6023c21280f70b6214042d48543188e1c541e081c917be13f40ba87370be61b7c1ea8c3e8be72aec0b089c4884b1404623802106760d6427e83d5187e1b7c3608727107d0f5602181798c763bd20bac7190e2a16ec2d88a23144e180436f8603142e30fc4ee844f012e3aa445e408f8b6214042d48543188e2dcc02187190e2a0f040e58bc3011e0d645ef84fd035a288c51386df0c0630fc4ee863b02e9023e2d885010b52) (ReplayFast.packedGroup 6 0xf4c3bc40d9805203645c280050006075c0ec81830a7a2e7206cc003000a07640eb804b00522e140c0818303b6241447b8a67172e16e42d581dd0b662e8426689330ab212c40cc8245109a04842a1811901b202ac0568b93123624c4121841b0141048635b86c71272047e1b986e881b300a40ed81d911ee299c02585b90b661334499855903323b8c5d08b97095e000c00281d7170a060419d81830a32241457d800b160a07342a08bab023202ac06c847d0b061cc208cc1d7000600a40ee8b5501c3119c06440298096299c07081db03ae24140ec88f700160044002800303ba046408f8181125a05845858bcf024200a400e801b015224445e98bad16ba1f2409d411f80060014008800b0232076c0eb890503b223dc08f8183126e058c5858bcf0242001400e801b17a62f0c5d64121907600040838c12823f04640ed81d7120a076447b85b90b66087408f82e1020e24cc26680db094624d40b989110e2e04840148b0882e7076c0eb8905079a07741e88217046e0b6c10680c7123602ac5818f4b16b1047e19d83cd078e0f440ed892105ea18ec163811f17622c240b982171e2607942e4827f0f16171c749824f04822eea0b9c1db122208641098bb4823f076c49481d7120a047c000873b0f1205cc10b883b04262fbc17c89d117fd20ee000878903ba076452c81e708661d3612d80a082e701040f28b0c82332c4c5fa811902e608745df801b00021cec02082170432302c10982f715c220e210ec1db03b223dc0eb813d0276036c4998107058e24820b9c1db03ae24140ec88f7030224b40b08bda8233076c0eb890503b223dc0c1893702c62f6a070c04b00160044533800503ae076c0708b13028e00cc5df813d17862c4c0a38bbf0b720f340ec85b307a208dc4b8810302e50386001800500960044005883b117604644ca80050066012c0058b0901c200845e18b0e81c300cc156832101c21d3c3848205043904660258003000a0044005883b131a040408183df0fa21e440f3837111760ab40198a670b72075c2d989950226046400f811b141a279c4f880e1141e135433482c70e9a036c3248a1313f23d84508855d0d7a1ba24e8c3cd078e190416d82f50b921ab42f7498d800600140258011001622ec019883b03ae07644ad89d1131a2f0c1878b0f146b175459149d19612044c4cac1dd03b21cac0008a590fa21e2421983df0142041412d81e6931b07640eb895b03b604ec4ca8115161122ee41d83cd03ae07641e881db1e923e744ad8971046e22ec106813b132a045458480270001260e31d82da917707640eb895b03ba031c4c180ab1606051c5e18b5890770f340ee81d703b20f440ed8b0d028e00cc5d8813b1076256c4b88237041a031c45d89829077076c0eb8b0d028e2ec409d8033079a07741e88101107628d44f38237041a031c53588bb81562d8241dc1db03ae04ec1e681d907a22f0c1638237030228ec4e88161179d012e53383cd03ba075c0ec83c707a20efc5a0883b0096225c4ad8f9b13a22ca40808f4913ce07bc59b47c9841a031a025c0051076012c0898b2d03b207743e48881178626323e4c1d70096000c0ee80a9164e1e4e23680c8809720ec5338b41079a07740ec83c707a20efc5948793147e22040258f9b15fe00347c880008f272ca441d81dd03b21e4c44088bf0f92040445d82c7116d1e4e594883b14ce2d041e683c707a20efc51b8f9b17c62ce44c68f9500960bdc57f820b001a1e4c7c8cf9d166d2f8e41d8f9b1652299c5a083cd03ba0f1c1e883bf03b63e4457f8baf00b62cdc7a48be3041a3e527c8c1fd16523e4441d4f9d9d4e1e241ef810503c93e6e0ee81db042e00cc02d8afe907707640ed883b11ed28fe002800303ae076419d816103022cc241dc98d0f92076c4948f9f000a16ac5e1830d07fa2aac0ee81db131a1f24494886703ae241451b891b041a016c5338b4112662ca425b81071f42005a3e4c98d000a075c0ed82f702762cb408c883b0f9104660eb81db023e046448247c9800a076c0eb82f702762cb451f898d14ce2d047cd822503de2bfc59481470082248439e81070f913e6e00281db03ae0bdc09d8b2d14ce2d041e683c707a20efc59b8b291e9224147cf8123126a036c49981071d393d2608181010a0128fe0eb81db13a20454488498d931a2ca251bc00303ba075c7a4498d83ba076c4c6805b15fe2ce45338b410b720f342d983bf002e3e7451b8a3f0b9a3e8c18a85ef0d5a3e6a7d1ca3f1f3e26340ee81db00b6299c00b8b41000a075c09e80db126612dc0838fa196960bcc49040db8b7216cc06d4f9f83b6075c4828005000607640c1893702c62cc251fc98d03ba076c02d8aff14ce005c00285b903ae16cc0818101028e2cb409e8f9f006605ce0b98a3e9f3f16e40ee85b3119622dc17984d4946f07740ed8a37125200cc45d4f9d94ce2d0400285b903ae16cc0ed82f702762cb417c8147169e190416d82f31f3713545a584b71265263659c8005079a075c1e381db1652263417b813b165a0be45a7864105b607bc17a85c905421ab47ccc69b1503183c2f4498d842e000c0ee81d703b62634433890515023d2613f80ab018e2c9a540ca6716820f341e383d1077e2a0457f800d166e3d2410580230baa2cb41fe84f3169d3d263cc87930f9e1e241ef810703c9)) (q (ReplayFast.packedGroup 6 0xefc38386790b660f1c37881d7039a076c28e85230a420d0c1da86950e1a037c0b1857d13de280427d87350ef6136a06fc70d03ae07740e681d912b221fc4c989a1022a0c5c1c884fb09b61fdc3f486e30ede1b3c39780df02a50d0e0eb81d910650bf607185b3078e1adc37881d703b20bf41a1883382ce059435e896a86871adc2d583bf0e0e19e40ee81d90dc20d0c2be816310fe120423a89a50c2a26721a1c34307691ce60ee81d7112a0ac450246e183ae07645038163134d1a560eb81d90d2915f60ee81d7112a120423a8a050c2a27f21dac1d703b2076c47a816312050d0e290851d039a16ea19ec047031e054217ec6b70b560efc07187070cf216cc1e386f103ae07641da833d06861b8417e89c302c2289217ec67b0cf207740e681d90e1e0c9428286a9105620cc41b8f7110321a9c39c85bb126a05842c0857d036222244db89bf05fa0a94310869712fd24d60ee81d7113a3d9c1528a230c2e278239cc1dd03ae1ccc0b0889d1ece11d4511861514351cce0ee81d911123d9c23a89c10c2a26da370c5b3078e1adc37881d703b21bf437089c48e2b17e415046fd82c21574513467b83ae07640ed890902c223f22ddc70f064a141477d86a8876b07740eb81cd03b2076c50188c31576268c4978ab90e1a157419285050d5220cc41a88191ece2adc30a8ab10b0211d440440e38b660f1c35b86f103ba075c0e681d903b604b43858715126a280c4618abb134624bc2c1855d0cf60ac415682a5156e28f42dd85e30bca186455c8aa91562141401a847f015a1ce41da8733031e038a33dc1d9134616cc1e386b70de22aec2ae837303ae280c2c1839703b624bc0ee88c30e16073449b86a710b61bf449c8ab70cf62ae42f08aa908fe140c36a4939839a1a9c40f81dd1ece230a49bc1d71406160c0ed892f03ba230c38581cd06420c9451e8ab90bc62adc24085e706ca2aa440e850310111c6e07387330e351c560eb81d90d7e1aec38a493583ae076435c86958d2a2822499c5cd05e9177637f85f5061a190434d82130bba171a498c327062924b608383e092530f441e381d903ba3b1a490c3fb07fe100426b8f7c9237246c6cc84b31c79246e25884b51b25245607d834d05b924461a582dd000e095a482c25d03c523de2fc862691ab295c38341398272234e2c881c68af313dc2bc85a0899317fc75442bd857a03ca263c4c7099216fa468c5f9052a0962242c3fd090a0ffa467cf8b0a463c42466c42f090610c2465c6ef06f60bbc55e48bf81f60b7419382de917717ec56648b7873207ec6158a84912f12cc24d486789d20ffa41dc5f708611f2612e8eb103ce1e163a9878c8eff126c76f86c08efb0c0c17682d88eeb17f414a8bd08e9b102c2e585ec8e5303ec7a646cd844e17b2335c1dd03b20f1c2de85b307a2112c05084af04e91676002809c8973098c0f144af83ba0764008809c894712c47bd8be688fb17545da43d38dbe1ca21d9c5bd0b663bfc22843ad83ba075c06442ab83ba075c14a8467019908ee0ee81d701c1086e5ba853d16b9078610b8052833303ec5de41738dbe12dc17286568297118421641218836032208cc295018d03760eb81db01f2037206dc6ad0cdd03666068b1712562fda025c5b90b5616f42d98b6f09662dd2014c5b903ba075c0ec85b303b60014533804b002200a44408867112e03640818101119622dc26a86630cd219ac32488d111a60c9428283730aba046406d88cf02c60674583877c823307740eb889703b6219c0ec8881027a233408b8bb1177e3d2410b85ee81b307740eb8029112e076c43381d91102012c005801114ce001400183cd078e0f441df8b0515f62e5c5c580d90296036c09088cb1702156427f813b02e6078408c81bd170a160c0c0819911a904660ee81d7112e076c43381d9110207341df8161117e066446a8583037e006408c883b0642086c1b68151043b0bec5ad41e18f0a1e1c77182fb033e0ecc0a841998d2e3d520b9c3ad075e271c0cf414b83ba075c44b81d91102060c4678163170904861e6804b078e0efc1e880111716002c58280030052299c5cb81210432302410b821104fe086c0ee81d7112e076c43381130296001406c8afb03b222040e680db11961564390883b1d260db40f0819f048a0edc0dc838b16aa08ec5a28b92824307740eb889703b6219c089812081b307740eb889703b6219c09e88cd022e2e02014c04b001600a458280d90066009c1e383cd00220f441df8b8b14ce04645cb4121878e0f341e883bf171604660ee81d9000229643c484330e9a078a06cc04b14ce00a40058b05000a075c0ec81db11ee241406c8163126e04842ac811882432e5c0eb81db12660f7c06d87d1027a1cac00d8b808233012c0148a67172e03640af81db03ae24140ec88f702c605844968119126e00440b981990d8e048449c884d048a1e6a0ccc04b002200a45338b9703b6076447b81d7120a03640b1893702be0584496811902e6000c0cc83c7077e16ac0ee85b30a8e0d8424a86f112721e6c3be877f0eea1ccc25c859d0486028448a84330556296405480e48333076c0eb890503ba031c48d80ab16a905ce1e683c70b66076c32484b105ea2e84490853b0ca21bbc49c411983b624dc0eb890503b223dc2d585b30a921adc36686c7127624e42c183970f36) (ReplayFast.packedGroup 6 0xcc51e81e91df209d20a8c1d7140607641cb82fd0259011e0da848105621b541db8193032e01247ad8047035a05420dac2b1036902161588505064a0dcc04281b5836e06d40d883b700923d6c19e408586e6157424082b10a0a0c9436a85a1036606bc1738047031e0212071c1550186076c49781d91346077446181d71406037c2dc83cd039a0f1c2d9838701c60c8418b831d147a2a4c53f85e3068e2adc09684810b06091437986b50bce17cc33c8aa90aba140c23d424583b624bc0ec89a303ae280c0e686490cc6197c55985f30ab213fc5ea41558186075c50180df03b20f1c2d9870b0e1a2bf409685f30d8a2902071c0c3075e0e1c07181db125e07644d181dd1186075c50180df039a0f1c2d983d1076e3c9c5ad80491eb609147b0870915520c7c51e8033081a2acc0aa86f30be6178410f8ab703be120430180e9149e01c413e431f81860ebc1c380e3063d0ebe0eb8a0303b20e5c1c8812d068e2a4a1c3c1d90186268c0eb8a03078e16cc1b6837314fe12ec2f9431f83b624bc0ec89a303ba230c0e683b7048a179c55442459eb60124281845482ab192432e85f30aba1ba2071c1dd11860ab41588a3d0bc62ada061c0df03ba075c0e681d90cf6038c0b08367113a030c2cb859f0b3613fc27d85030a0a287c5108a11144a055410e812d048a0c7c35382ad0562274c2f28a22863f075c19085e713a509162dc83cd03ae216c42786f90cf21ad4324865d048908762dc85ab079a0efc345819f91aa1ad20aac1d703b20e1c1c689f3068e04b2061c1d701c605840ee889d06ce19ec06f83cd039a07641e380c313a600cc1568321033e04b418f8a230e22120410e838713e60d1c51281551ef203a4080874f13d63c6c38486ab034e192404c415586420ab401981d703b20f1c1e8807100e6063c123815504fa1dac0ef879d034d087619082ad00660edc10e8049079d0c7e0ee81d7113a073430a8617143603344f0847508760e2457c871a833f19ec19081dd03ae058444e82ad00660d9c0e6870b071a087435383b7031e216c02480e90b321bea061c1d701c605840ee889d0cf6037c0e681d9078e16cc0cf80c3075e0c5c192831d13e628944f585e3144612041a3812d063e19e43478a210af61be442c88090dfa12ee32f86f2863f075c0b081dd113a0d9c2dc831f158a1bf451386490dd212ec42543478b7216ac1df868d11aa2b12061c0e302c2067c0eb867b03b2030c1d88389070e0e344f089f3025a083430b8a2309b618742bc86fd068e147450845798b560efc38385218c8a1b6228ec69314e1136e1e385b30de2132e17e86f2868f07740eb889d0c42286c1a3876b097720647b3434783ba075c44e847f006a0f340e683bf08aa054c17381110af20c5434b8a208187038c0b0819f03ba075c44e80df039a07641e385b301860a9415889e11446184c2f286190c2e284450d812d1e7611fc2bf86f10df61bf43df40c381c605840cf81dd03ae22741b3867b039a2d6c1db82fb0092115450880c30bce2892122c6e9144d030e071816103ae030c4f5867b03ba22740e6819f06ce2d6c17d83b70092115450885e51446091436787b30d4e1fc442783c70b660d1c37986490cd2287c2ac80d6818707340718161033e0d9c5ad82fb0cf60404061815481af040c0aa80d70976009c52c434781c60d9c0b080df03ae07641e383d10dfa289c374864d0c0627ac12381e904ea08e41a34455806a11fc1edc155079f063c074419f83ae1c443878a230bc62892061c1d701c605841e385b301861c345288a268187038c0eb81610cf6077444e80270e561f4401a8a1102020d9c06f85b9039a07642de85b3076e091406b83cf0186287c1ed83e3186e112c2ef85fb0b8e25b432184ca8187035c0ee81d70b7a16cc2ac80c3033e01c43f1844f16aa038603480e0843b00cc156821d02a9038e0ec80e3138a10662d983c714a10bf62d583bf0d8a0a8446a40e383ae07644b2838b03ba222433d86dd06d2038c4e183250a0a0bf47ab8419054a0ac44c586171381106636e8f57064a1c340ec81dd1112075c4b281cd0d4e1f7c40f87331dc2270430a89b70b0202b422a42fd83b2075c06f85ab077e0bf4383812d03ae07644b285830e1a077444481cd0832270415884810d4e1b5441b86e50d5510660eb81d912ca160c38681dd1112073437d885510b2216c78d86a70d560a94372898b1012186423a89b685fb1c340ec81dd1112037c0eb81cd0cf21aa441588371e2a1a9c15282b11316270430b86f7025905f607f82df0d2e05f2071c6dd0cf6038c7ab80df03b2077444481d705fa27043008603079e25ec20c8b25006a00cc4d785e712e510660ee85bd0b66076c1a185e708323b3c029434383ba0f1c1e881db00b60154119899a85fb07640ee888903b6178c2f08973023b016c0198b2481c71b742dc85ab079a0efc07187070d6a17d431b86d881c7075c0ec89650cf6037c0ed868d0d1626640a081150dfe2f3206fc5ab03ae07641e385b3077e076c35b86f101c61c1c17e86870d1a1a2c0a080df06860d1433d811d02c217cc4df89990246136a08ec1d703b605042d983c70d6e1bc451389f31442047426dcbbb0dbe0b642fc8bc70cc2171a1a1c1d703b605042d983c70d6e1bc45018abb156a2a4c09186df0d5a2f1a06fc6b70b56))) (q (q (ReplayFast.packedGroup 6 0x1af435d8a2901af1c1c30782a0819b281451186bd1455030e0a880cd010a011c0eb81d9030a0f1c2d981db018603944858a2b01ae1bca072c1d70c2a106450e40cd810a011c0eb81d9030a030c0a8845303ba075c0728617019a2d74074889f015e278a074c3c70b66293206fc0cd01bd03962d983c703ae28ac37981db1216035e06b89ed02022e12071c05d0759030e36e8048810b07640eb8047030a0214061896a81bf02bc5ae40c38b660f1c37885f50de607640eb81db11da035c201895712c204145c2408583ae07644b28959030a011c36e86bd17d601262fa8520808f07740eb81d901be011c024816702ca21d404289670562120406180e3025a0e340aa40e381860764023804902ce07740eb816510ea02144b384810e2207341e385b301c63d9c40e88090aa6153c4b589610de21bcc362840281c707640eb81db11da13ec2828963043a25a2061c1d9008e01240b2816703ae0f1c2d980c306d20d8c4b589570de6035e333865a81870124023816702ca075c0ec8575025a15cc4af862112aa0e240ed88ed0ae2258c10e8969064a077443a808512ce026624082b1039a3b82042c047009205940b381d703b202142ba8573025a18544af4085808e01240b38165018602140eb81d9083225ac1b485530e1a077443a81db11da037c2dc83cd039a202439a884d0f3e1db437486490132256c01a840507b2035c4b485e30d6a016c59286ff1ead035e32481d703b216e42d9864b09aa258204cc64903ae076420c896b03ba21d40ed88ed079a0f1c2f085e512d225443268033055a069c04c89568187075c0ed81d911da140c282895b0bc225a2042c04903ae011c0b3816503b210644b583690e1a077443a81db11da037c0e6859908ea11fc4af895b0c2a18642f0812d12aa25a41c682a5064a2bda024c04701be07740eb81cd03b20f1c2d983b50186256444a80e901ae1b8419280490b32120423a8a0513fa185430c8a51025a277c34a8395054a0dcc57b4049808e0ed406b86e10a0a0c9407481d703b2030c4ac855503ba225406f81cd010a04b42ba88090b422164173876f00921bec1d88455023a27e401985e5139d02160748047076a035c370850503ae076406189590aaa073407185a10ede0b9c4048835064a077444a808513fa047c30b841913be1aac34a82a5015e192c22a80e513fe04c44fc411f83ae030c0748047076a035c370850503b225642aa81cd01c6202440e8a050e720d9208ec76f05ce0f6a071c0c303ae011c2b989fd010b1854024c0c30e72075c5028047076a035c3708505064a07644ac855503ba225406f84191ece1a5440e837300920214324864b0c9a180430189ff13ca27ec08f824681af03a40eb80c3008e076408e80e301ae15c42ba8a01043a04b2074c1d70186037c0ec83c70b661c2c3868afd025a132c50440e383ae030c02383b509fe140c4ff89f90262178439c81d7140a04740ee88950bce273c01980e90092038a098c1d703ba22540ec89590b7a16cc0388075026227ea08ec1d703ba2254240847f140a17844fc40d7808e075c0ec80c312b215540ee8895076a073440487310b4221343cf8ee31e320b9c3b780d7140a178c2f089cf13f20ab4190845481af011c0eb81d9018625642aa81dd112a0ed406f83c70b7a16cc31682b101ae192437986950c02180c4fd8247023a27fc08f89e5063a206c22a8071026227e208fc1d703ba22541e683c7023e01c4074803305ea07a44e7411f878e16f42d983d104fa11442e681e907c617b208ec1d703ba22540ec8959078e0f4408186510f362794038827d03be07a44e780330642087a06bc1d703ba22540ec8959078e16cc08f8a090de6197432f89ff13ca0c741b6845501ad030e0ee81d9008e058c43f811d134a120415881d7028204b4061857701be055637d882d10ad05461e385b30bea3cea08ec1d703b20504096870b01860774023816310fe15dc1da80df03b6106437d86951eae215442c885b0aa63c6c0a886e10bc6178408e896e82a307740ec887f039a0c9428286ab10121b9c23a86a7133a0a9430c89808283030c0ee81d9008e058c43f857701be16e41e681d7039a05044d286170c2a183c20c8981133a03340aa8695054a02ac23a8b7d0e1a1bfc52b8b7b0d6a2ddc37086a30d4a3b120a0c1d9008e058c1da80df0b7216ac1e681d7077e076c0a886e1068e08744c98141022a2f3437f819e82a307740ec816310fe120415887110aee0ed40e6850502a207641e385b30aa626a437886c502ab07641e385b30aa6153c4d4899f08061bca0a8c80901c720741b240c383ba0764023816310fe0ed406f81d707620e5c0d981af07260e4409689811326185c1a389a50dc21204273802700661c9c4b7879909b608341058c170c3a1bfc2bc404783ae07640618a03008e2adc0718397072604b430b8a6e81c7076406189a303ae280c0238ab7083217cc1b9855d03b624bc0718ab90a0a0c940aa81dd1186037c0e68151025a160c37d885910b620243538475054a2ac430c8a6e82a3077446181d71406073430b861514de2ac4152858108ea1b52042c8230d55011e0ed80c3125e038c55c8505064a05540ec89a303ba230c0eb8a03039a0f1c2d983d10562120404285f30de21bcc31b8151008e0db41b88191032a29fc5278f790cce) (ReplayFast.packedGroup 6 0x170c5b88d4b08ca0a146b3446582aa11940118d2688f7100420a850104323192232c4651ad111c626985ad09a1119668b884507c2000422ac2e50f121d2c7a086071629111636f860c88771d643c6441987c226d43e882190f22210c630440d876235ba202c5c108c210b413d843307c226d43e682190eb23c9463543e384be355a1edc33b04fe09621d7c4b71a290de66a284b107090dce22285be863b151c023409587b60dcc1d185c300c6103416d8f1f06120c7404a840506f10c7620c85c300c6103416d830906063c7c0aa86ff069e0c741f18d290046211a04ac33b0612018c20685c106f20ebc6b78d7308c210b421884330a320f8436f80950f950de603185c106c20f141bc829f088a11841d884310c561c0c2a344198762350a206c5c101fe2dd41c84405875e100e68c84b71add0c76031831c86f30f141bb8379025b018c2e0842d025a028218ec53b063a111445d43e396d20f5c23086331dc90f6e1db8384879f10b421884330a322d321dbc4b10966346a1dac72b0fd63e121d8c46110cd0ebe03185c30b8214f42ab88cd0956119461184df06cd0e8e5b1839580c60e4e2e0839188c210b41c3cf3308610e16230892086e70e1c1c28372871b10cc217438b821e3d040c6825b01450dce0aa80630b820dcc5ba8b5908c213a4011842d07f20e262198aee870b0e1424a84610e3e202c1b985ab0332151a1c2c5c30b820e12142c0ff033a0b6c1a9834b06060f5a133c267050a09521c3cb6306e50e1637f835b0da6301c36d856307090dce2308f3686e31f9c24d436d8e1611c21b4c3991f110d9e02f879686cb074c2dd43638c8e232a1a4c5d1116d0d1e617821484430a0c1104171801605c20adc64702b50d060028f28867b03e45ec43398c761df2190cc3b1db10c7e2c28aaa863b17ec56a431780ce2dca17ec0f717850b9e0338b44855b173460042898bf62642123c63d1dcd091631e8ada83170d640c5423b80d621420cac5ff0329055607b815482730e8c09c421f80ce234210ecbaf1ed906660358198837b142c55641b7892629f20dac0ff163106ce19c8a72835f0e7c7aa41a78bfe3b42028c51500a1067e3238ea0833b191c55e4197866a05620cac06f085d064e2b486f083230c2c0c98f8f0321064e18580f703220b7c1ba82f4832303dc16d417d8a9a168c2a54167851208520aac641061e0b6a0a8c63b0ce504b624480f1055e03ba073c5a105ce039a08fc4f307f904167588757000103a60eb81db000a04f2072c063085d037e5e980c38baa2fa204cc63f09d212aa042c4670861011e0eb81d9030a011c096808504b6077404c8bd704be03945e7408581320f1c1e8811f04ea011c0eb81d9030a0214096843301d10216082804703ae07640c281dd0186230446c80df110602145f540c381320f1c1e8811f04ea041402381d703b206140ee85b301861bc45f5815102aa059c35e86b9118d059e46286bf11d5055602381d703b206145f585b3078e1bc42d583bf0e0e1904082804703ae07640c285b903ba16cc0ed815517ca1b7c445887302fa2e14267810311c105562e885c70bee2f720a8c04703ae07640c28beb0b660f1c378810503ba230c47286bb0dbe239c5f2863b0ba20bcc56783470cdd030e08f812d0112030c0a0c5fb08c210c2061c1d703b2030a042c08507161adc0968071008e15541b3819d0ef21ecc1a4411f825a01c4082804703ae07640c280850b7216ac0ee81db10c622944578879071615dc08f855506ce067435b877915a21d9c0de85250222045c24a88ad02a204c637f84f4825b075c0ec8185008e041404c83d1078e09e45eb8b3104c2077445288af023e1adc43c83670aaa02142bb838b0a4e1ff43c08348823f07741e385b30de22fac35e88b0820b075c0ec8185008e02645eb81dd020a096c12f8261179e2cc4072c01101ca026a082c04703ae07640c28bdd03ae07640c2804701320214082811d80d208ea082cbd716ba02ac0548b1c81d312bc072c06317b9037e0ee83c70b661adc35e86f111b5035e2e486ad0bd103361478210818706140238bdc8133075c0ec8185008e2f74230871e810b021404c80c30b660f1c26540c38092021204cc151010b075c0ec8185008e2fac04286df17ca030c30186010b560f1c2de85b307a20efc04c80d7140627ec4ea89df0d72033450540d78b56075c1e385bd0b660f441df86bd0d76285c4ee89e114520336383861d0c4218d42e385cf0ba2112c38f82748133075c0ec8185008e2fac04286df17ca030c30186010b5607741e385bd0b660f441df827f01ae1af435d889d142e277451480cd0e0e026450d40d784fe075c0ec8185008e2fac04286df17ca030c30186010b5607741e385bd0b660f441df8a03112a27ec4ea86b9019a282c4fe87070133186c31a85c70b9e17442258ed104e902160eb81d9030a011c5f585b3078e1bc40618085144e282435f83671466035c04c83890682278c5eb86210e3e2f7204cc1d703ba026444f40d783b6075c4868317064a27d41a38a2e819b09fc0ee81d708a6037a061c04703ae07640c281dd078e16cc06186f117d6033406b8a271412227c35f8a330c2e185407280df13c5035e0eb85b3078e030c378804703b206145f580cd0b560efc36f8be501d2280c35c80d7141503a62d581d7077e)) (q (ReplayFast.packedGroup 6 0x48e03183730b7e115c216409382461754027809301fe0f642e185590a9e13a46b541239a96024e02782e10126018c24a85c10746175423084310a7610142068d74812734ec2ea83b11a8d013e170804f00c601841db8d4101260ff420083df0fa21e440f3847b0245024e26b8d67012613cc26940938126349a0e5cd690962359a049c4990fc21fac3c4872b03ce008c091404f87b2024c02785c308e20edc1c983e307760f0c1e6832f06620ccc19382df0d3a08ac0e583b71a82136c6b541cb87ce0ff41ff8485027e104422f81cb06ce14c42df43e78b820d841fe83ff090a104422f81a509c616fa1f1c3b709760b8417a83c5078e0dfc1be83fd07fe121420880f10142069420c8d408727024c2e185c10aae0bd41e68333064e1a741c984d286f317546b5422b95ba290c54c82030cfe3542049c09306f2135c02782e10b860edc6a0822b07ce0bd41978333064e352c2ea83e31ad60f7c34d84010be218541fd43e786fe0dd416f8c23030108ae1bc8093009e170c1f383bb07860ccc19382df06c208ac26943e789ae0de46a083b70126013c17085c305ea0f141bf837d06ea0b7c0de8009001608dc2b783e308660f7c050840107cd10660048ac3001603c405084330832352a1bcc3790126135c17085c1076e0f8c292456f87c20f8e3e887cd0f223adc0f3849907c50de61bc8d42891b170c2e0835305be0e8412c4093891a350402783d905c2170c2e08471076e155c17a83cd065e0ccc19382df06b60d643768d4b0baa35ac27084ef02fa17040048ac30b7e024c12a851508f60fea049c093012e15ba2abc34b06fa095a246c04f0afe170c2e082f5064e0b7c1ad835908c20b2e218842d0b0a15842a341a588be0dca051c09b1052028a027c005000e0b841db82cb01f6013c1fe83ff090a12ec200848d07be0bd43e883cb0f2203c42ab82750136069479a4557800e170412b825b03ce11846a0404f81ee0edc002800705c2166c494859f1a8215dc1e1837f06fa123402780a30aae16822bbc3d90b36001c00289290b3e0bd41e5832f066209d42d085b50b46169c22585768b6b134c00380051252138456180f10b7e069404d45a1800a105402c459f800e0e4a2cdc2cb076e001c2e0825704b2096c1be82f5065e0ccc28a83fb08020f7c49087d11ade350c68c87911e81166612f8e988b2f07640ee809a891b0dfc1be848d078a0dfc1be80f1013516262e082cb1f1e095c1be82f48aff0df41ba8c068afb3e3c17a457b8dbe25121b6c1cf06d915e636f86c089f70bd41ad8327033d08ae2e184fa8247097c6a440e5874220f204ac09502460edc072822a834b06942b6857784ea2d4a2bac3a90d351236051848d013515ce00385c108aa0a3c133821504b210fe1cc83d681cb0edc26885c100c6154c2b9837301ca10b429484570b7d0dce21f83728ae7117c7bf4403845a084a1dbc3b708050e6e1cc839a8ab3170c2ac455d88260ff22acc4dd1f02129a1cdc39b0429155e2198217136915563e883de838b162c0e24159865605622a7c4a70aaa12aa2a6c3a70395048e04a81230a9a08aa2a5c2b701e114561fb8ac684570f6428185c301fe064416d82ff0a2a08ac46e85df0896120c1fd451587b2154c2ab85c301fe0b6c17b819d07320bfc28a827b0a9514561ec85530aae153c00185c301fe0b6c17f815905ee06741cc83f70a2a152a2abc1b502b615562af84d48a9f03fc004800b0b860b6c17b819d07320bfc2a5c54b0b6616f42a7455389ba10441fe454d80c60f642e180ff03220b6c00482f70016153421f88dd0a9e06d47c084d48a9f135c27284dd0b7e2d64581883916a9153603185c10295152e5618a3901e20f5c39b83770141140e2e184e90a05083e17b820e87cf0f9c2f8422b91ba08ac2254455851e3a921cac3d9086623744da844b042e08ae2da8631091626aa0d3c5c1034e0954108821504563d446014123812a048c6b38b750729048e1c28d69070a14741ec84710b86064469385c31a2e0b9422a87d10f9a1d7475b810d0932051c26b84d9024612ec634445587c20f7c20083fd09ae126422a87e08a4b0f84219814a8a432cfc1ef44fb8dfe1a6a0e1cea708aa0f82091c30d09f60b6453d81c3024627a228ecd410b822d8403183908a2b08b402c450387fa176c186869c89ff176c34e44fb861a03ec16d44e781fe0b6a271c52f01c9137e20884e307f911663508654812b025422c84d289b7175426b8d4f07fa10041ef87cd0eb2136c1728d1489b719f432a44d39ad6125e2ea8d4a88b3025424b84590baa0eba265c5c1099513465bb84b716a90ebe1d78d4e88b3170422c8b7b1aea134425884611ae2202c27284dd0b7d125e04a83a3092e135c2ea84d18b8211640318b7b08c2202c21883f9099710442eb85bf0b12188a24bc3a3092e17542e0845900c62dec6ba8461101610c429a853b0b7e132c6bc449780c617042ea8d7108c210c4216851908661ed424b44cb8dd613745cc86df15bd11660318459087e10b2240c35b03390a1612d8f2282ab157c2df4095812a0a146a0848102aa352c6aa8d6704be13a42654155876e352c6aa825f02aa349c01187e70932135c265c4bb18ca08645bf8322897710541fe4285812a350414284819ad212dc68b447f96fe0f7a232c0230e550a162e0806104ce) (ReplayFast.packedGroup 6 0x7c39387a901fe048c1c1838d03fe398c1e7c28105b3097c11e41ff83c203fc2e0800705b21be40ff841f08a60fec216840108661b8a1c6c38302d603fc091838d1cc61a9c728438d803e07842ad81ad01fe048c16c82170d821b8216cc01f03c2156c3b087210ee61c9c3c7800115221f440d685c303ca0b841c6833b05b20bdc092812b15c63e720b5c3cf003e078400087570e4e1e3c07f812308d605ac25b85b5152a15bc680446b800e03fc09185c11b662e841c843cf83c203fc09185e302d619621c1c0ff0dc9078607d80ff024617040038be10dad05c607581e108660e0c2d6841502e105660ac80eb0e46078412d84da83c312dc1728005079e26d40a281e088270864202c14708090c6e171867a852f13a43404285896e36920e3c1470219056600280eb052e071c106805700a6104c0ac41c781d6001c75180c708d6071a0b5c01f0b820a1418d810702d51bee3a9810c8d83084c10882f70d811be609186590246008c17186e9035a19943b2812b0def135c375c46107fd1176235845d0b7d1ba62e48d6e8dcf10043fd46e58246178a370c5c91cb11b766d982e31a311b5e1c8867a8ccf0634087452188d20ffa1f3c541085d0cfe25d85c907cd0a2e25886b8834b097c3e241238b9a0694259833f0a42048c09c89210f2217242368d41051635a22cdc4b30da9048e2e68111067e14840d280fb0b12008c091839d1a95162625986b88103098c0404521834a0cbe25986d6851719247a0859b04be013c65740818872063c04083e0834f1c9c2904043800e0cbc0d3809505160a0c02143db8cce1b4a19fc12d03490c6e2e08007003e06b43328a950eaa10cc217842d0a32114c0b783db083d06962e681a485c71704003838685470f9c25d41a5834a162409c87910e5a1b7434386171b2a2e6c5cf8da304be1cac0f181e7047e08f4011801b05460c6c171833f0e391b761ec85c10d5116262e485c1000e12c436e41a58b92069421c81110dc212c409c89210b122a441ce804f194d16260af84610d0d06962e480fb02221b8425883e10f6e1f3426b8eb709760ff424d840108221464371839d0b82001c5aa8c591a2e006c0d28589194d1b8e00f8a588dc3170400386dd974a0e446da46d7952204e236ac46d12411b3e26b86808d8b1d540b746c184fe02f20bdc21f052a11b40bd862e834b10c40d2842e870f04741c346bf88c6047479b46bd800e11841c8842d0b6616f40ec81dd0e4a114235cc72b02731fac3e88330825b118409640cf800e1a0414d8ed908da04e406746ab823a2d8a1cec00708da087c3408295019e0e7446946a9800a001c2308391085a16cc2de892908a11a9e12f801f0fb51a9626b8f4e8d4710e434a4697882213841fe469584c61f8a2aec4e10ab90e1e7b98463070d15ce07f85728d2703fc6d6468f81fe36ca30ac0ff0c29183e07f860e8d1b12d424d451581ee1452345c0f71bdd180e07f86028d0f03ec6c7467b81fe19a233bc0fb1c3919a607d8e2289b710cc33b42bb9afe03e46cf412389b62dc409182ba87c717241f146638b9a17246ee46618b9a376232dc5cd0cb5197e6c780f51b050ec621c83b11d6119763a2878e8cb7172472046598b923a0231bc5c91c49185e2e48db48c2b03dc6ed457784c208fa0b5c1ad000e19940438755067605ac12c85190aed183e07b8d8481031d1c040460381ee03ec6e8460184c63a622f9c5cb1cb917c62e485cb1ced178e2e48dba8bbf12dc2da45db8872098c04045bb84ba3d022dac2e50209167e21c8a948b37098c7a042bb8b82001c15d44598e9611622c4c43914b1115625984548aff12cc2588cbe88ab12c46d342bb851e115412a8211057609f22bec74901710e362e0800702de05a428c838d125915de218827f08a6107a142c5c1000e0a140d684530e423a64218877304b6146412b833b02dd15ce07b8df08adf10cc136456d952a19943c784330ea609b2298c54108610a162e080071d320a1420f452584be1f62290c7a91081147628c86d70cad136e00384da8a2b03ec6e6450385ca3a62271c4b31529136e18b836f8b820a36146836f0cb111ee258852088bf01540298401042e2a72191c4b10645106617284b5080910364008eae880b04343c28eae87c7172c738417181d600140b8419786b6095a0b8c171032e015a1e7c2e5096e04341d8cf6f07c10e5625b8a9487173b6c3e5437f84be0df61a28b6484db001400382e50715072e1d381c6825b12cc00385c1079d048e1478a610ae5027e1868ae6812b170c2e0826d1221024e04d809f0ada3cd2027c095009e024c07f85c30afa04b425684a7024613ac1f380ff0b8612b425384d706ea067c17b83b0825b04b404941918b0e2eca096c3d90afa0dd41be837f078e0f147c780ff0ab20b842e1819f0a0606442a782f709ae13941f3812d03962b0c1ca80f101410ec668b8d27107231920e5cd131a4220e462e412d86e604b2049c0930396024c1f180610a3a0b841d843e784f608b41088213037a14521f1c0930a3a3e3c17085c1076e0bd42ab83b19ace35541d7c25f03ce0e8e3c783938f9e3ae4198cae507bd0cbe003858881273e3c2e0806305ea0f1c1c8404f812a170c02780ff012612b425384e902460de41d7412381fe170c25384dd09ca12a42e08529024608ae1e383cd05e9))))) (q (q (q (ReplayFast.packedGroup 6 0xb42fc811102be001c1658da304be17d46dc8d9d0527008c1be413785261a7c016804302be001c3548111059604dc01685c701ea001c68b801f035a156c00086c10f12085c0f1825b05aa095a354c043005a057c00386150dc11a7e2fc82928d0f0b8474e42938d0e0a4c07a81df07b21bea149c6870086057c07a81df07b21aa414946878dd2010c0af85f7052703d437086a7019e345a021c6870d3e010c01182928d0f010c37e87090d9e04dc381801f05270a4c3434709808603d400386a70d0e0e1c381c0fb1a211bf62fb86868d87118c1ff412b803e06b409586648d071a0c36146fb8d52368a358c4110d6217a237cc01f0525081e07a81df040d1b1600f81ad0d8a1992374c5f71b450e7623687ff073a17941fd46e581f603dc6ea469f81f6362a095c7650255197e08882ca840f17dc35440f5840e0aec07a461581ee0b2a15dc495005a001c07b80fb05950a3611780a281eb03d410382bb0c2a0a3432cc0f71bc5186e34f861b07fd18f600f832f89b23d3a146c02d000a001c1ec828d065e3672112cbaf04490cbe1978615805a001400383d905190cbe35e846d065e352a1a3c5f51cad0aee15d80f71bb10aee6ca82070d7a11b41978d4084db0a3c2fc834683ff18d433940f5840e125401681fd057609b432c861503fe001c32f80f5170a0e4230ac5f702be125401680070b8e07fc31e84610c29197e003865e8c7b18f42ea800717520e4235ec4b31241197e23085f707220ffc2e383bf07a216ac2dc811d053e13d4348862a8cb30f642ff86bc859711842fb839107fe171c16585ab0b723afa136c20704da196432f84b302e2248437280f508da05ec69a46e588da05ec693438581ee0e1232cc26d0576081c32c86e08ce71ab433946e181ee360a32cc659096600b407b8dff1f0a06cc3f58b0118e9196601685d501ee3cac6fe426d840e09b432c46d78962167a367c0fb1b19196634380230b110d063208ef484db0aec103865900460d042c486cf096209b46dc46cf822200b40028db91b6a0d1417981fb04b608fc7498a53036631b21a0c6d70962008c016859f124217541a086ce8dbb2a446aa43418bf2171c320834104d6341236bc0230dae36d46d1802d02f11b5e0168007096624842cf86d71cca30f42098d028daf18ec2e385f90d9f11b47348d551f0a2a443f546618baa399a32cc02d1dd911ae13581fa85770aec235461585960ffa1d8c63506df1ab434c42cd8bfa096215dc2bb000e0e44149811d00422d8215dc20709662484236836f1a81081e07f802d040e18541d882cd000a0aea166c3b1059a185407f802d000a04440d9866100360a4a1d8c2cd01fe0ec215dc2bb1742136a317c6190bd9185616680ff0c5d0b36103868e836708cc20a81b30b41081e01680ff040e0b3407f86150c5f001c2308391052609ec00e8b1a8c2b081c1c4c0ff01ee37e2166c0f70c2a198c6f2420781fe18bc103800707220a4c08e801f16e90a4e00384610bee0fec1c4842c840f00b400286590526008c01686691cc617543938e830f52190479585c71d0a15bc1a2808f192e3b241038d670d9e20e2149c02d000a001c07d85b502fa17e42e382cd06820b540fc826904ca0964023823105260f5a331c005044e084c16481f88cc32c6c26d8c848cb330e426d8e508c5f03fc1d88e3e8c1717f44b645e38bf63bf22dac6451df106ce0d985ee844b3c045db82251d7a084c0fc82b307423e3c1eb456f84f61844574456d88da09ea146c2270519136e531822703f23dac0fb44a58036008c641446b800e2e241c88d94851b0844147828c882717e449343b1800e2fec1c8439d88da0a6c7bb8ed8851b07e40fb8ecd042608447c782b304f20e84335826e826f001c18b828c809f04dc02743918bee0e421c6c605094a1baa1c1c0210b3d09b629186df068a1dfa021c0f701f635ea016c02d008603dc5c085c1000e09b2016c0f70059070e2798680825b097c0d3402d871a04b42598383008617246fd82e5038605c435c87e10eba1e4424c810d1d5e135c01684bb18e9069e01081a6871b03fc02185c1000e2f141c8804306350e0e02183830b9a03dc6be438381ee0e0a1c2c0fb1b9d0e0e0218663096e0e0c1c286608707173430a436f80421ae218dc0ff1bf109b61c88d8283ff12cc1c241e19d760f7209bc46d052a1a0409b862e82f700843954171896604e20acc0ff01f634da0a2c281083d010e07f80428247100425683de80a301441fe40599daa182a027c17b0739010e02181230b9a17040038bfb072238fa021c05901f603fc09181450dba078425b8043004616d40ac82e3009e34020acc4b70b6a32cc027c7270ad9010e021812301fe016436e81e1096e0b9407d81450222013c6b38e631ca21f246808159192e05ae0a386fb148d013e25b82e50c9203fc0ef82e31aae1f240274043824603fc02c86dd03c212dc172864901f605140ef81110086008c2da816b1ace34040b88413192d05ae32482e3009f013c659404381fe001c0b580ff0dba03ec0a282e31a9a03fc5ba83b1008632ca0f0c12300b203fc32c80ff05c61ba20b5cd6718720dbc7284145863634da02cc01f03c200043ab87270f1e2a443e880ff024600140b5846b05ca12dc2da8eaf152a0f7c0868217086610040a2814704da0164629416b82d6) (q (ReplayFast.packedGroup 6 0x16ac1df85f708c23ddc1fd862b0bae178c38348338b5616cc06e85450a861eec1e683c714ae24cc776482d98821754606408983ba07642cb8089013920ae2198a5884b317f41e383d1051e09646078252905307740ec88a7135a23240398a54904716ac2d9806b071e152240fc1eb01410fa61f484a8903b086474e481b88163c2a40cc1dd03b2034c0c7887c901701b40c047f7931e040c49247f18816047a3d1c005000616ac0eb81d90b66011c0c085448d53075c0ed88088cd707740eb866b0d521e8c03c8891016a228a3d1c1dd03ae076443d80b510e91aa60eb81d900ee02b403a89528cd719ac03a87a28cd707740ec88a900f222120f9c227061a084a0f6c5ab03ae07642d987e90a8603ec032818283d71e5c1e383d103d6173477687f104f107ae3cb83c707a203fc32381eb04f207b4008819d001207cc3fb41ed8f2e19ac57687e883d7191c07f879703d607b4405466b8d521e5c10982c70e3a19aa408cb17028e2e72405c0090fef1fdc2e34809861e04ea3fec35d0a7e011a3fbc5ab078e16cc1e885f504f21da43ce47a383ae07644c380ab12bd1e563d1879504151aa635487e91dda17343cb47e98b560f1c2d983bf0fd11aa61e383d101f61aa413c879700223a545b846a9981a1aa460f466b878e0f4413c805f0cd51e4e0ee81d70f251fc62d585b30a861e723f4c3610a92011a2cec1dd03b2001c2ce47e79f1a1e3a02acef100a91f7e2d581d703b216cc0c1818106be150a169c727100600645ac42498b5616cc124806b05a51efe02187be8fb7008400f8bb48fb307740ed8a59000210043c4881100b5183e00e860e8f7f1efc1ec85bd0b663d643ec83c707a209f23ecc7d90f7e01bc7b447d987b21f262de85b308951f161ad8b248f7f0f1c1e8808904f11ed600c8021161d1ece11f8b688f3f07740ed80548113022404b879e8f3b011c2dc85ab03ae0f1c2de83bf0f391e7e02180088f3b0d843cdc0fb06cd1e5e1e383d104e91e1628c833b008d117e0ee81db08bd1e0632082da873f0e7c1b0477f8c762bd23bec5cb0bdd054617985d102a11dee37686f30a5615a43874287850e08423bcc5cd13ed1dbe28385690b7d1da602f80630a911cc61a78ad28a4f1cc43b485268edb2a241ff476b89ae0ffa3a3c3990629124e02f800b17f903be24980ee8d1301841358250869318ec17983488ce70084393455789861bea195c32b0e8d10fe193843e81cb0c9c0cb80e51dd502562e080610aae0252188c2990621016602c823c8adf173425d856f0ce61a242e3476780ce013c004475d86761d3e31d82dc8e97175474547478a1a3cba39cc0ff0c8e20e452382f70ea60b6c17081c68e6f387439ace6f0a4639d2399c5f91d221892397ce0f0e5b39142918e3e8e3b00547b2471b9c9610e467247119ca2395c2918e148e1f191c53245618ac2106c2a4470d85e617440fa470b81fe13b418781428e13067c498819c8e0713d428483fa89cf09a417782570b8217140fd800505b90b1632384e681df0b1407746fd86a60d6c383434986920b72020c73b04323e7402046fb8c7212a237cc3a105720f5a374c61314c51b862af85070b0a16fa36ec3f307ea0f9425446cf8b0e16fa360c3f307e2141c7694487881e121c2f4428589620a1235fc5230d891af62e481768d53096c0d3444588721112353c27b1605104e030841281b7172406d41978bfa065a133c06104cd0136007804c87cf01b41f3453180da14c2190c4d708020fe2075c0eb00ba1a0423680c91d4616440e542cd84fe0b3218bc31706411a3e08e868e8d3f1464362468f80d20e42339c233082a17ba334c4b31b6d142e2598d9c867f0cfc28544db8b9a136a285c27b09761054116858d0bde142c27a465f8bf625b230ac061124d183e74d892a8c07018c1c845a1896612c46da438780d20e1a06dc63501b50f9e2fd83e68a6317ec298447b8e4e149208dc49902361c9a0e8c1d103a6042a232c5f91c910f4e259894c871b18d477a43858fd63e2a1bfc6410c090df63d28498866309fc047431b9e1e05b20d9c0190d7102f60d680bc8253006c0a38128825f06cc25d8233025e1682169c545008d0b2e31a82ca85772fe424c4207835a05ba0d2c4b1027105f6258833082e32c043f541598a4611ea09bc0190b11010e0168043071a04dc0af8043005a001c30a404381fe010a07ac2e507a5010e07b8159026e03d40168eed008639446fc8e850046175474186410b8e17e41bf8e628087056409b804301ea1af40b8846d0f2200b477680f7000e05f42fc85c70c8218ec16a825704b63d0472985d51d0d05f6396817d152211946a5417d9bc637fc6938deb068a3b220acc13702be010c07a80cf02fa05640b880ff1cc6359c07b86a7063505660be813702be033c07a8159034905f6016817c834b03dc36e8dea82b31cb43c881a4826f03fc10382bb0c0604dc35f86f902b1081e1ec8207026f03fc09b42bb857604de09b866885971ab4339866f0ad2133209bc137070905f62fc8ae705a6171a09bc04302e21af42368a9101f634d2021c0ff005a001c021815f026e183c08882cb0d1d04de09b802d00861aa4003815f0cbd04de09b80431b3a0df4354815f005a0f642e38eed0c820b4c31d8db902fa36dc2388db50a460be42588a9a86fb1aa4021813701ea) (ReplayFast.packedGroup 6 0x41c0614153804a07740ed8019029f013458441078c9207640ce82c5036a1c3c0de814f02a6193c08386511395054e0ec81db0e26192c3fb414f878e16cc36386ee829b01940c040c3804a2e040a681db1246075c4f480c3026204645e286490c8e067416281b50e1e30fc0de8a8b150e160c1cb83250a0a06fc3c382fb02a6009c01980010f123abc5d885d30f7a171c2108bc0829b009408c8bc5170219240ec85b303b60b945d8819d058a06d438781bd029a053c08089430c9a25120a7c9bb0c9a26f20a6c6c706c5030e01280c3170104ce29e806d030504660128b810c9216e42d98495096a133c08c80c3826204cc061413d880205fa099c02503ba07640698b2d0336037a098c1dd03b2076c45c8887020221b208cc02501d32d64070c11d01bf00945e040dd81f63d0a061c8e9161100fe0cd81ea80632fb43ed402f805e00c4375403985ca27a201bc02517b62db43628bbe806317f44b685b3078e00c42e186f3004a16e42d5835b005e011c369853b026100c601285b90b560f5421284f4805f17f44b685b50b9a16ac1e385b303320d6c023854509f61202015c64506b60b7a014c35b043d00962d585b301c20664012802b005e0084014803706b600c40238b03075a118c06e8544805300ac0178021004a00a420080e10006019c3cf8b02806f03840cc85ab0b6603742a3804703ae076c07b813b05a200dc01484010f3e002c07080390bfe0ecc2174039805e00ac0108b7103ae03840ee8118806f00bc0158021004a2c0c1d68463162d00be07b81d703b620240158025005e28d4018c0e1005210043cf80030686065a017c02b004a00a4200802f01d21e7c51a402f89ae03840cc802f17d2312c39587eb1f160374624402f8baa00ae012802908020bf40ee81db161e1e7c02d800b001a085c59c8bef00561c9c3c784b880570bf40128b0f005210043cf800f181603840cc800b16722f7c5c681d70b7207740ec85b301ba304426684b3110e258460680a90d55009601481dd03b6009401b802f006200ac06f8860806f0bf4070819900722f4c01f80dd006d00fe01483d105fa0f34012803f046e04cc01c8bef171a030c0808e9c818700a409982fd01c206645e985ab03ae16cc0ed88ff02c60584489890f06b603742a3403f85fa03840cc8039004a00a40ee81d90e4a2ce45ef80df026500e601c80e1033200a4200811f018500e60128029080203dc0eb81db01ba047c09e84d7006e037c0998039006a00fc47f413383ba07640ed8877006a23ba06fc1d703b603dc09d80dd05fa03840cc85ab079a16cc1e882370b9a16d42a3804705a23bd201cc0dd006e075c0ed80f7027604f426b80290802047c01282fd01c206642d583cd03ba16cc1e88039007e223c11b85cd0b6a151c02382c705a2224c77b8101173900fe0b185d51e9e312201ccf93007500de01480e1033216ac0ee81d703b216cc0ed80370072217442f816302c221c409988648053092407b82fd01c206640eb81db01ba04f426b803f00522dd45ae8b63160200743f58f4f1f1614645be804186b6011a014c02901ee0384033824f001100fe07b86a905fa03840cc80df01c2092400c81db03ae03dc09e84d701ba00fc5d08f4f0a32148c023835b175500fe01480f70d520bf433582490032075c0ed80f7027604f435480dd01c206642d581dd03b216cc069818f10ea21744408001029a053c1fb873b0e82221401f807b00fa11bc15484330992151402388890dfa0b1c2a8888d10320dac1b6402981c201840ee81d90e4a092407b82fd0d5200240098029182a2ea461a8bff003a0102014c0e100c2076c0eb80f7027a01c4004802907ee0eb400984d701ba07740ec872504920bf41e683c707a20efc0b885d5181105c60b885d5181505c61268bfb17de12cc0b88498849b093402584b300323044020c041000109361ef87d10f9a3adc24c8b0118210926124884b01d2002c00984d7160a2c4c06e87b51635092607b80e103ba075c1e383d103b6037409e84d70492093c12683eb009a00343e287a304fa301a3e2c2fd01c206642d585b306760d6c2a387c5182230c40108a590866065461c47c581c206643e28b850f6a2f6a3e2c0e103320bf40ee81d90f8a148c4678f4f015200844448bdf16711f165d58c370f6b12cc7be43eb85fa03840cc8b0b16361ed47a785190a461f14023424f8006075c0ed80f7027604f406e80e103ba16f42d983ad018e0fdc014811d0f460b44121824f1052171c1f5844c849b076c0eb80f7027a135c06e81dd16ea2c0c0268b5516da012c7be424983b6075c07b813d01ba03840cc85ab03ba16f42d9838f001215140338249008e0934426879f009a0fdc2268b7108862d0a426c0e101ee0e3c58b484b81ee3c340704843895a06d241bc5f91dfd02760ee81d900160272416c1dd03ae019c08c40e181c203dc17e86a9105919ae7cb8b38828312cc04040e181c2011c1e383bf028201b41b085fb0cd620ce23084288cd7038402383bf078e0504036836103ae076c07b813b00c60b442fd83b28283038402381d701ee0efc0ec83c7030605041b040e183ba075c41980e10cd520d6332875502d919ae07b86a91069110e0ee81d703b219ac2218837149201cc4c24837815602bc50a483583b6075c07b813b07a20efc17e829f1066))) (q (q (ReplayFast.packedGroup 6 0x191c0ce819f05ee00fc0018769026602a4061814f185a020c59a8b2705e62ca42a78b4b09ae12dc54888390fa2015457f40838676011c018803f01fe000c41181330152030c0a78c2d03d60cec018819d05c2067c32380ff004e16e40ee81d9188a2dc45fb801f05e62e742a78c3d12ea0e5425b8a910106209c35d8656829f0cec023803101fe00fc0018823026602a40618c1f033a16ac2d98769029e2c9c013801f05c216620a7c0a90c8e03fc013825d14322dc2099c33b006203fc023803f0006208c2d585b30ed2146401383cd078e0f441df8549020e01a4213813317ae2cf45b480df031e2e52099c33b006206740238519004e04cc1a28b5116fa037c0c78baa82670b840138b3116ba007c0998bcf05e62e145f2814d88720e52099c3c707a2077c12e827303ce110c3fc878a826317dc216410797b630dc1a28c1a81d3118426440df803e06b45a4403f8676011c0eb81d9006203fc0c085ab0b66152401cc5f7029500c602385ab03ae07642d985470a8603ec4054027804a00fc0138043177d009e01c803f000a00c42198025004e2f1c2d583c70b660efc54780fb01be0d8418e40df804a009c5e385cf0bc6037a01fc03f01bd0386170874e807f00fc0708025004e2f1c2e7860481c30094013863b178d00fe012803f165a00c421c8bbe807f00c42198025004e2f1c0ee81d900c602740508b0904b6047416987a90b92197c31d8bcd1dee2eec01281d703b208fc06a833b03022eb2018c025178217dc012803f165a2f042de85b301c22d640838bbf02621f8c58480e90fb200c4001846108a210b2074c025007e2cb40708b5902621f8c0138bc717622fb42e881a901d104c60128bc1004e2f1c12d8131176217440d4813300de0532099c025007e04cc596414d9e3a0a3c0744131804a00fc1318b2c815303f40544107804a009c5e385cf02ed04161478f1c81d3009423e8bc88063009400c815300622c2422f8bbe816b097411e40b38a321a9201fc0251782009c5e381dd03b2066c0318bbf007e02245848b81023a2d6400c8a95096617245e286391ded0226005814d013900fe0128bc103b207740cd8bbf00c600fc0058b09023a2d6400c846115e100e601c8025004e17245e34039804a009c0bc8bc6804f00941e681dd03b20f1c324802700722cb4044872505e902260128039165a19240138089007e018c5e04089879a0f1c525403f804a07740ec80890b2e00fc5df4039804a00e4074407d9d2615da018c025003200c203dc4010a0100e601c80270c9200941e683c705ea2e0403d84ad096a12dc5e28bbf020e054c3de8bad0866063c5ab807c80f70094324802700f600e417085b903ba075c2d981050332041c5dd84cf113602cc05a87270f5213e2082c025170207740eb81d9175a04140c780b310e9041e07f802501522f0203dc07b020e19242d985b9099e13542e98647004a171c2fb8bc0820f009c324822a80f7009c32483cd078e0bd40138025020e07c45c0825b007200940ee81d902622eb40c7888700f612dc3a18bbf02a61c82098c0fb03322a840f54107807200940ee81d903b62e04083888510d6040c46f4107804a00e45c081dd0262041c0c788ab175a0664099c261177504c601c81dd03b2221c083c025170212d425b8bc5177e06d41fb817e807300940698b090c9216e40ee85b303b600e402684d4820b00940828b808153075c0ec8132807300940698b0903ba076c026802501a62c2432483cd004e0f1c17a8baf0fb62e040ec8bbf096e00e439587d107c201d403b8978807300945c084b70c920f3401383c705ea2ebc3ed81dd03b607a402d84010e2d009e0128027177e00e40548439165902a6013803901be10cc012814f177e07740ec806301422e0408c809d04b62ec458482e50fce3d0201cc025029e009c32485b90b7a16cc01c8b8109aa112c0b14039829e00940138bbf0c9216e42d981db17021354098816307c21efc3e8879100722cb403185970232002c5d88b0905ca3abc0198922807300945c0814f0c9216e42d9802709aa04c40838b5903ae034c39587db015200e45f64107829e009401386490b7216f42d9810700e22e0426a816102c60474226416383b2076c54189b1020224f20b0c025004e2efc21c8106829f00940138bbf096e2e02083c025004e2efc596805d170204645d882e5023a041a0a6c7bf0b2d04660088088820f00943248027170216e42d984d5177e12dc098805d03ba07640ed8923105a07ac04480a10022002c2198bb1161200cc4da4027804a05845ac8027165a004c02e81070b2e20b43cb40c383ae07640a6402780e2058c012807102322e0406184ad03ba07640ed8bad1d62063c3a9887d11e61994013814e823300940b08b5902322f145c083c707a20b945d880ff0ba6005418c81fa82c3009408c8bc51702054c0b082e517620674162871d0ba600540fd810706760bdc10b825b165a058c5d6818f004a1c9c00080870f321d0403d80d301562fb41058bb482c3054c06184ad004a2e040b08b2d02c604160828bac82c700945968119178a067419d8b81078e0f440cc8bbb02c62ec42e9801504f207ea0b1c5bb04ba2a920b0c025020e2ec4012801302a63a6412d859700c216645dd4107802607640ee819b0ba607ec39281ea8187009408c8bc51702) (ReplayFast.packedGroup 6 0x1c45a08c2d00c600e42cb825b00ea30c40548027003e029c01b8e9906760b840ce403980ea30c461680a917b6009c0d68071168200bc031801f014e075c0ed80970022002c5cb8b13028e242439080370842106c749833b04ae00e2041c0370676041c29d804680e316cc2de802f00e2114203ac5b30b7a00bc0418071089a1254013807500da01a42118bdb16da06b404340758b6616f4017808300e2113408e808316da027404185b30b7a00bc038844d00ea030e0eb81d9015f03ec0c1405580aa2db2041c02f0f92020c5a0408783b2075c4b281db121216e42d98b97099a040c50f4083823a020c2dc85ab03ae16f43cd8047067600da041c02f0836020c0718b6c810700bc03ac41b004e007c3b58f4e80732fd40ee81d7078e0f4460d827504be08f44ec80af112100be0138039005e01d4041825b010e2db400f80c31682018c2578b9717ea1c9c3c78f410cbe30ca061c02f010e2db401c807507ce027602a8bda810f05c403a4083805e00e403a83e717b6009c04181ad02e22db203cc07910c501de0ee81d903b60104478807710b9015602a803e810700bc0ee81d90142016c5a04075805e30b202ac18f172d00fe013801f0cca1d54043402f805e01d41e883c700aa01c4013803f035a09e402d403f80ea015401c803f01060a242568027003e167a041c039007e0f9c0138075003e0f341e383d1077e2cac39587eb0dee2e14259849880eb00e401f83e700ea04745ae4075805e015401c803f004e07740eb81cd03b20f441df81db00ea01a457c8083013a03640618b55053e063c44388fb12c226c44c48149028e06c421a8437054a039a06cc5b90b661332061c027004a16e42d581d703b2076c5aa818f11f6258408a8117132e26e418684f4813b012c5aa40838bf614ec4194075807e00e42fd814a805f00bc01c4055807200fc1f3802700ea2cc4041819500de1324416851908a601545934083837e2cf401383cd078e0f441df8a910fd6020c28c853b165e225c5944083808e0cec322814e80eb00fc01c81dd03b20f1c1e880a100c60464017827480ab1b1420f833b059900fe01f8bdd00720154021807480ab0154041407583ae076403583c90fbd015621c803f007201545ee81d703b20194394405b80b601d2020c1d903b6010447c405596e201540f58027003e1c8474980010e82307c130823d15d602ac03a4055807200fc5ee81d703b201ac1af8043030101060ee81db122e01cc434403f807e0104390877300aa20b40138b9d16e2063c043c1ad02d21e1406f405b83ba075c0ec805b12ba01cc44c405b83ba075c0ec807900ee21d202ac04103d6076460f8b9d031e10e41308976808307740ec8055105a016c5b8802700721b1428c804080b700fc01c81dd03b20cec00087890186058c416805b010e2c9c5b180a100c21c9412d809d02c1021e000878903ba076404380e90142018412d809d01b103a604385fd008e16ac2d9815f0a8a0f1c1e88b3901d209fc13e825281d3190c01385d5083e2d3c22984e91dca1bfc1fc85e10d31021e0ee81d90e4a2ce42ea8f5d169d016e0b181dd03b2016c3928b4280b7058c19d8258807f00fc41681dd03b207ac05080270036008c0ed8c1f16862c5c6068baf17ee097403a8113026500fe013801f16e100e601385ab03ba075c0ec85b3007e016c098808701d2057c01c81630a92011c5a1859d014201840448243018e065c0f4c01b003e2c0a0cbc5ab0b66057c2a4802716e206b40cb855b0c8e12ac3b084d71022049a0dfc171164d03a6043813100b607740ec83c707a206fc074819900da2cf4050811904e903a60df805b01d106fe043805b02c606645ee416383ba076440f8b3c810f00fc01c81630fd220b40138bdd16e2007c0d68087031e2e720cbcc39004e1afc622416380b600e40b1417780ca1e4a0b1c199183d00e60b1806d0071058e0b1817180d23dd20b1c05b02c603a60748bd682c7016c01f8027078e0efc074836116d21a7c023416196c224ac581413180b6306c0cc803f185a065428c82ab006d016e01f80270b5607740ec85b30472016c0988b4101421e743b4825b013a08fc5bc8b128263016c0988c2c8267058c431407583ba075c0ec89d712a601d4448413180b600fc08e8b6d004e007c03ec07d0e41016e11c803f03ba075c09981310fd205845b881ed00ca037406480c704fe09043d487a10f9e1e2402d8171162d016e0ee81db001a2fdc482821700b610041ef83f7108505c6401802682c304c4099803f02c209fc1408c0d0422085c0b88a6317ed05c612e8aa51209058e0ec81db11e201d448b4131807e04cc08e813108c205842fb85ab0b6610b4214806d02c6151a0b0c027003e3b2a098c27f023a04cc11c803f078e0efc230816102c600c41b0806d0261058e11c8027078e0efc24a80a906c2011c28c821b02c6006c3534163906a2d520b0c027003e054c2214133807e04cc0b08b27023a2d0a0b0c239004e16ac0ee81d90b6602843ce876904b607ac044811d16062de43d94133804e007c01f81dd03b2030c09980a102a7096c5b241338bee1184099414f804e007c39387a90bee08fc12f8eef166904ce0138429085a146403686c51661030e11c808383ba076402ac1eb01422d0a01fc0270b7216ac0ee85b303b60cec023803101fe)) (q (ReplayFast.packedGroup 6 0x1c1a0dfc3ef07da00142e184a8837710a421585c100060fd20dcc5cb1d6a1d3419b88b311ad06c6258849906420f7a012c0250efd066e2e583ec8293052466582611c1506662e08aae832f159c245804c832b0c2c2e4863b0112171a0c8c46d0ed9061e03580e6830b2b0c2a9804d09ca14820c1c4bd009906062e088b482ef163c311417188b601320b4c4e50099058e12e8b1c82c3246c71d8e47096e365a0aac2bf0c4d053e1428e5d096a36820a5c4551cbd0526131825f199d037e0c780de827b3d1c19e84eb00f2137c2c38121090a14b402641338b1616440ad413186b20b7a092c483082e0fc2089c58d07e2120c0894121894e064425541158c72131408a4039801600e42e68233025e29b402bc41500ad047670a81198baa389a08ac115094d045e16f82db07360dd40234025804a0d2208ac0250db9044e01286c0821300943b74107804a1be2072c02501c9040e01286e08203009421f40e9804a136a073c02504d9038e012841281b3009430a40c3804a117205cc02506e502be01284ca8157009430140a9804a0e42052c025098d0276012826e813700941b44097804a0f92044c0251f05021e0128c02810b009479b4083804a20f203cc025014901de012878280e7009429b405b804a3cfa029c0250ee1013601285be808f00941eb4041804a0ffc2c38485094e15640aa403f8016061a01bc0250abe133427484850d9e0ffa017c27b18d5009601f802f03b20774012819b00be004c04d819903d5009601f802500da16cc01b85bd089d00c632e8814804b009428c8030806f011c04b8037007e075c0ec80250a32061419d804d00a62d0c0208ecb0a32013460f4041804a146402681eb00b602ac04381dd03b6010403c807680a7009428c804d012e2dc2026c053007d00de01781dd03b601ca018c0c3007d0096012802f004f135c46b4025808e00fc01280a9005e077401381db009a047401b8085013a020c0184085807e02a401781d903ba066c1e683c707a20efc7a78b2e806300fc054811d03b600bc0ee804d006e0224069802f03ba04740ed804d006e00fc43885411e9e00fc05480310676076c0ee802f023a013401b8c2702a609844314083828e020a039c04d006d0096012803f03ae07640398065079202147a78c38810b00bc01381dd03b6006c0268b16810700bc01381dd03b6020c026801b160901ce0128073010a00bc0ee81db009a00dc041409d9e9e2c6a039c027004a00fc01781dd03b61ff47a982f71072013458d80371e9d009604b8025008f066401f402583d6076c01781dd009a00dc01f804701fa009c2d585b316e2204460f8073004a2d0c00987690b2d00960ed802f03ba013458b802710220094069886f10c6156c274831f04ba1cf45fb813d007901ce01f85b90b5607740eb81d90b7a076c1b388fd10e224640398b42812f05dc01f4047807e05dc04381db005e07742d5804d0b66150c0238037011207740ed887103ae242433c8027037606e405680ab1282247c30c86211292205c4a540899e9e2dd2043c1db005e07740268811004d020e7a78ba0808f011c01f8027004a16e42d581dd03ae07642de81db09ea238c4a38a21137e045454f82cf058e06641b38a8d03d6040452f80731651012e230893e807f012c2d580250b72020c27a803e8107021404180870bee1fa2043c5f9010502163238a79005d020e3238eff005d012e02585f5005e01563208efe8097012c1e383bf00aa011c1a0836080ab012c2d585b306fe1522025c5cb005d00fe46b802e806b00141f4403389d2235a017c055006a01b401780330866075c0ec80fb0306106c01f808901c600dc578403f805e16f42d98450806b015408e802f00661efc21985bd0b66114403180890b2e00dc0028a95095a00d45c2839509662f945f085c90c7216a437d4035806601542d985bd005e114403180890f7e047401b843314b210042ad87610e423bcc54a8597000a009c01f804b16aa06b41fd808308a600d405c404b8802015408e8033004e051c04181ad00961342041c401004e01d65708126809712b402a811d005e012c37d841b07f500fe017843300aa00cc3df85bd0b6611440318089023a00dc54a84ad0ab61d842cb8005004e2c145818395096606b401f8b1f1636040c31c812709ae129a038c147148e1d4c0844039801a1de201bc1e9004d00ce019802f004e07740eb85bd0b66008c00d801f18162c4c5b68baf023a0b9c3cb844d001601742cb4033806e14640eb81d9006600e402ac7c9005d00ce01785bd0b66112c5ed803308a600dc28c8047078e0efc38f83610bf610c4031806900aa2d02019c5b30b7a00bc019845080a7075c0ec803980da02ba019cc2d00c600dc28c81d703b200e401980af17b500e623380e2806730b42ad87610e423a4c77980010f1200bc01b8519008e0cec01381dd03b2076c5b6841f035a09fc05c803904b6025c11f8c1b0e4a2fd40f182170066014c5894033842e009c49580331816083c0924039805e018c01381d703b6165c008800b172e2fd45898147120e240420e825f04aa306a01bc02f0f9201c45a0803716da017401c80750bf6021203ac039006e2db40388b4105561e7201cc03716da01c45a0805d005e07740eb8120806f01d461880a7185a02a40418071168207740ec872517ea) (ReplayFast.packedGroup 6 0x13a40204367909224aa0eec02d0b861704035848d03b90d9626c8478867b0cf416d40318872098c01884b886c7058c3e1890486bf0c3408bc167005a170c08b8f8f05b50cd63988abf05fe011a171c64505be1b6416e8381064e011a067c40909ba0ff205ec0cf004602f2067c0cf1a46007462d40cf8042007c06742d98046008469342c99d5e20044be4165866a3d8a067c01918e102f600f801b18bd02de2e185c10a3a126a04bc01f1a7100b62e580ff016e033c01685cd017a17c471d80970be6097c2b9801f0a061a4a04bc02d017a15cc05b80cf017a00b41898e4d0042001c2e68e3b0be2170434980fb05ca387c74c81ad04b63c8c04b40bd816e033c05e836b02ca007c1648a910cca1fac3a985c9005a0b6425a82e512fa071c26b84bb07fe118464742d99ce2021472f42c98b9a0b2205ec0bd02cb03dc0b240bd816e033c0168007017a0b6414080a91c950b6605b80cf003e173416487270f520b62164c02d06cd05960168007015237ba086c40d0d1902de171802d016e057c33b40b7805a0b8c70e804f1cb6029c07f836b1cde0f8c2e6810f016d033e01683491ab902de0168368812f0dac07f802d0cca107c3b28453012e0ffc26b812704f6033a04bc41f0ab61d2405b847508a600b408680971c95043633287650ea61cac41387eb005a17542e4810d07fe09ec26b8c93028e049a086c4b505ca1a3408686550a3e146c1b240cf828e324205ec02d000e173405e80a91c7102f60b285c906d600b405e80cf06260db408780f71be5033e05e802d0ae502f61b580bd062600b42e4835f05ca0a8c07f8c9106c617ca05ec36b0b9200b400380bd05ca02a473840bd8b9200b405e82a30626324c1b18e5e817b04440b2815f092a1724238836b005a046c25a82170426084416482ff04fe02f415181571246051c0678c6282cb0dac0b2836f01f617240168e2105460b9407f8c791c3e12d40b5436f805a14520b2c5cd005a03ec706410f896a0b9412f8f4103ae1e3c3c5875b1d26043c0b2823e86db03dc6f4411b9d5e1e3c75c84b50236106205ec01f083e114c1b6821305ee02f21b6c5c30b8229c41fd436b805a001c0548daa86d334fc1718e3886cf0d2471c43638036166205ec0bd0ab50d7e07f8e768693001c054409787f6170400383ff0862025c21643438a52013219ec19505bd0ade31985ea85670acc15b8092810f0b740438780859717047cc42c58b920b2a01ec01b007909ce0108272845703dc11541d7896a0b1209ec64503ad03e607c813c866f03ec61441f18b9207c20f5c64303d504c607d813085070a0c399432b8b0e1582192c34b09cd08960068224825f173409743218b9a198a0ffc5c903fd01e607c8078849b18fc12641978a1e065a133c5f904cd00ee01d8c24815f103c057431f8d5a18d42e4866d070207fa02dc50f098618fc274805b06dd0c7607b830b027d00f60a3803c863700140894319842e12e2076c49101d90c4e00380e685a3097c16841778b1a05da182c4e100990bf627483f885f7074429c804c83bb01ac1ac823b03ba095a121c30f0c82090c2e342e986260c1402342e785da0bc402342d38a7e2e1c3dd835d0bea2c82168c26119590b3e3e78eb902f90b36291831b1f090b162d88f4085870bb41818abe857719141ad8eeb000e0b720e5c40b0b9617a435886af0371044e2058112819303240e580ca822b001c00185cf0229053e0a78d871be612cc700414f829e361425b8df0829f12d42588d808297053c0a58e6a855703ec012424f849e0b6a154c5cd14e908de21e804c81af1ab42e080d70bde0b0c11b41038852040c1ff42a5858a093e0ca819e83ab115c203419586ea0e6c0b3819483a710e413187d307c1074625584a9039f1394260804c81eb12d407a41959f1e011a0bfc2f70255044e2e583fd02260fea062c40b082a321a060c6eb027900d62e784c50c720fb401a83f2817703dc0ca4075802a03a201dc1d11832102c1278bb903a607540e782a91622006c03a83fd07f6135c22981270ec61d7c779873b0076085c1098211065609fc06080bb10be03145b34075980a093c5dc82a91622006c0e88c1903a607540e782a502fe2fc410c803b0e7e1d9403a42a585522c441278bb915c20a920b8c46902e10a96256801b03a6073c15242a983a2049460c42a586fa049a127c0f703a230640928c1d049e0a2600180a8850b01b4054427d8ace0132127c009183a3cf45b3824f00c62cea127cb1103a230640e787ef049d030624480c0807b3e4c01e41d184fa2e4425981d10ea61f3423f427d89ae2e4425982bb03a312cc0e8427385021e54764426f89e61baa136c3450af1096607f802481070bac041424f8032034c2be855a849b0014124c4e9048b12ac25383ff090a161c2af8f810099090e2e2861a845713cc187869d0a2e3b0210dc63f09d2153a080c3750201083e28986b4824b172c007c00f097623a4174827b0a0e159c2c68125009907c6356863503fe15a43374087873207ec0fc8329010d06de2888244818303042a5408588c202120c8c46d032206dc7bb41439746050a0f6c4e909d637f2020c5c3008212aa02dc3ff090a016a0f5c53b095107a62e185c1058e0f6a0eec0fb05ba22fc04141db85860ca402341d988e61f720ebc3570db60e9416f41cd8752)))) (q (q (q (ReplayFast.packedGroup 6 0x356a058c0b103d6338465c8c5704be20c40d3852519d102b62fb8461051200bc055808507f609bc0bb85e500b2175c0aa80a900da0524347806301de18cc02580970c5a10044a7837519b21754666409784ee09ec04b8c791c1a385c6998cd10292006406988a104320d8c709409787fe135c1fd8097062202b405885231aa63d3c00c80c4815b33fc6b28e61015a393a04bc3ff09e2253c0b0402f86920a241c780ab050a025c017806300b211842fb868f0dd6135c1fd8401017a040c214843302b2007c6ad8d3103c23e2a0acc46100c600bc04b86eb0bee0fec20080bd0d1e040c415842882070fec20084d7092a14642c287031e9e007c01184a31a9235641af81a8817b118402c8063012e1bac1fd840109ae00bc6e58cc31bda3e2c3f08ea7016710e41ee4097809600bc0428de90d1e354c00f806300b239841428e170a461a94375402f815600ba037c5d51c1100be03185f708c20164017806f107601b437584d7009610a4219868f012e02c46998cd104c21f8c13d8c78812f33fc6b282610fc609ec64a406f88c209ec375806308c217dc1fd84d70a3200bc144868f00de02f4025849d01d22a9c3f2827f1d260efa037c0b300c500be14285f708c2018c24a86eb005e0fec20084d70d1e05642518f4f00de127421487eb0b0a1c0c0818f17012e374a081c16f1a3e34b465583ad020505be00f80211982371c1d68dc882b311842fb8519085201be23085f700c612541ec86eb07f6122c219802f09ae1a3c23c806f04f611442d187030542335c63e8e110d2a34e2081c01f004634ba037c0630dd6135c219847908c200bc1fd84010d1e01bc0818a591a3e374c01085d1044a3722037c46107f610cc20082890d1e03a4037410388f2296400f80231a7234bc2e882248163148c081402f80c6118402c85f707b21bac1fd840109ae0d24144868f005e02c428c8523085210cc23c816f02b211842fb8063092a1bac1fd85190852122c2848f1709ea168c1eb40b1805e118402c85f700c61bac1fd840109ae0d24144868f020602c4251816f804a35da058c06307b2125402c84610bee02c4214843307f61bac200848b094611442d187031e2e05663718e068163018c24a80590162151c2c286ea8163018c24a805908c217dc2d183fb0dd6100438184a31e2e381c68780df1b8500be031849500b211842fb868f005e10a40e286eb0b0a151c2fb84290a32135c0818565093a08e413b87eb0e5602c419d815919720b4421c83c082b3007c0108ddf19920eb46f340b18fd61cac3f28e930ee605bc11c8241047e02c40ec4103868a3e2c25087e50dea3a4c198862a805f018c24a805908c217dc34784330206168c1fd86eb0802135c381827b054200bc0ac83451f160e5c1308aa2805f00bc3718ddf18ee1a54664402f9a5600bc6bb8cb900361b5a081c46102060fec28486ea82070f6423085f707f61bac24583d680df02f452c4063820602a423083fb00de018c14485f7039a17942e6815583ee3b340aa41eb84c20dd20e6c1030dd611842fb862302ee1a44777414b88720f42081c059015201b40a581030dd611841fd840100de018c1a485f705620734316862302ee25d4348870505be0be41b041cd839a0a7c67781eb06e90a7e1a1825d06e9073666f8e35053e09840e64375887207321a1cd0d1a12335436f81eb1dae035217cc2df06ea0b6a158c5f70d790a7e21c8cde83d7098c12f8cee839b0e2c1ee41978baa380a0bbc05908c217dc313862302ee07320b0c707053e18aa0a5c14b0207040c230816107f6169c02c84610bee123c313862307fe13a40e6416182c21c3a0b6c5350685058623085350a52013426e83fe829711842fb814b08520164216851900da018c264804b1cf633e472e8e1f04c20d1411f87a90eee05b46d6414b88660164230868f015202ac042804b00da39746af8e7b19f2387c1308345047e1ea43a28b3304f63242081c4610bee0fec37584e5093e065c21440ed85f204aa02cca5708c20fec3758509010a02ac1a485310bee1a3c0258ac3020607ac1eb852f085210cc2b580590bc502b613081a680b309ec1fd80ed09ae10042e185d70b9a1b4436c862704ee0eac19d827f02960f741e68241077201643d487a102c21d143c4880f03ce18343288cfb1ac220546494059877202b402c82b11155052e3e587cd1d263adc120814b09320f5467743d7809a11442c2842887ab397471a8e1b010236921e8cead09f10f367188ceb1aa61a5464343c9896229121e3c21903c907661688caf04c634f2056c9db1156297452d8581015a07621dfc23d0773098412f8cda820711842fb804b1586040c2b3845082ef11842fb817707fd0ece5e587a082ab3cb40aa827886c73a6c1b143ad84ba1e443e3432d88161fea0dec1bd065a083c1fe41518c760bcc0a8877f05ba07fc35987468753172431d808914720bfc183804705ce0b741bd867483d300b42ea8cfd06fe33da0cfc5c10c8a0d5c0cf819d074a07a4564439b805a170c79c86fd05bd0e5e6638cb50d7e335a1c0c01f07010e56167878e87230b7416f8709064e0ee417a41838a6a14a40c181b4870312c426c894c86fb13941b9c4c300990dbe2e08a80869f03fc1dc83c5069e17d4171436d81fe1dec1c0873086d725d42c983fe86d312d44a64041805a) (ReplayFast.packedGroup 6 0x91426b84e9015a049a09bc64301f2360c6fe8c75026e06741728dfa8467135c1224037824a00da116c5d51bf900de04c84e90aba00dc25340ed800200bc076864303fa03e425d84e9022d03b601086430e423a4c07c84bb09ae13a41e78deb01da399a114c5d51935081e2ea8e72816f211c6aa4001816e00040c7c02f1acd02de0178001016e063c0968e628003000405b802f031e355412f860f18ca049425d8d5d09ae081c39587270b321fac3d482e10f8208fc3ae8d68840f0b642798378800302dc000817d8026044a000c02f031e008439387a9079e00843328eb700023a9c72d8a5702fa39920c7c0610057191401540b790a602da0a0c5d51d0502de01780b719ee357433987a90042098c1e78e991cb60b8411440b7805e02dc0108d67004200bc658802f028102de05b802f00021d046808db3031e176a0a0c1411a2d02de01786651d6e1c9c41287a9045a32c465e84b3079e33b4103835b0b6a0b9405b422d805e167c25984b114ae36d2114c35b15a5081e676860b1a0507fe21c8cb283d700740108c6283c3008c0108d2483b30cec78f41198232078a0e9c30b15cd073635a8ac506660b6a0e2c00301cd06fe18d810483770b940b541b1845a310c151841504f6172431740f381ee191418580f30fa906a603082ae80a7014c129419f9586067c2a980ff01620df41d4419f8c7204d2039c55301fe3c240ac82ff158628e403980e5869e011a062c04d081e0312015c0e50055067600e881c81df049420580ee812b01841338095091a011a0b7c641061e13cc08f84ff048502f627680bc82db0b8478f413f84be0a041b3413b84be183a09bc5c91e0613a41d886c902b504a60018112806b102c2e584c5006a24fc19583ec8233096c12940e586b6039416e40c5818a0ff208bc42506b6067c38440bf822e3bf203ac13b1e6204fa02bc119017e01d402b41199c3a02fc02b8119043a089c63d87ff1a6a04dc6c740bf817e383c02b830d02dd029635686350b96235c0ce8487117a13bc114816d014a0c7a05fce0f025202fc2e580571c4a046446b840b09ae363c1648217042606f42f74129817e383c08c805711ae0c6c08984d70026334c0ce821709721e3c75c8499095a04a20cec93f042218643a640bf817e38720cac35f0fe505b617480470aea085208ec043020b1904186833c817f383c08c80bf1c4a047410b83950209047602b8119019a38641678524817f02fc082878f023205b408e416f80ae2b9c0488e1882530ea435e411d87260462082c05703c612e412d825f19a638640308104817f192402b8217017e31ec1088637082a18bc13d40bf842e015c3ff8d35019a3864418852481670b9c3a7405780ae04cc05980be81df18d435682a101ae1df419482ca817f02fc6e78e151c1e31ec10c811d00ae04646c781470832389420586ad0b961fcc32080d70efa0f0c1948129067102fe08e87f100ad02ce0928057816604742b78e0f1c3a02fc02b8e24817f04646c782cf0f1e20947a082e5162a12ec26b86070fd9015e08c849500ae0c242ae86ad0b92105416285ef046a0b9a02bc6410d5a172420a82cb0b8d00e6006823304f600e45748057017e03ba059c11d1c3a31ec70a801d0232125432080b31c4a12c40b78e0f032a0bdc18783031b9e17346c7847102ae171c025814709ae3bd43408e191a6a1cac14087eb0fa2247430f81b0832b04646c780430f020b84258864118f608ac6e78193838e1d4c3ab87cd0fc205f20b7c119008608640b782f706120c0c0bb8f1f0676064c70c825f04e60c8c3738d3483270464258835b069638a402386df04ce074c669417784320074343416f823212c432080430f020b841e3878f0f1a3ae43ac86550d422fcc34e40b3823a046470e849501660bcc0b0c697058902ce0b083031c2a31ec70782190c82010c2e4816f026a035c200850105c23cac78f81ff0166036a0b7c11902db12cc6c741619c2a31ec70782190c820464021878105c20bb46c784b30a02100406b813482ab089c17982590e1a067400882a714c502f60ad81b5061e1c2c12380bc822b04543d641298d361b2c2fc839e818b03141fd40c181fe191c27580c08233388c33d81191c3a191c07c8dcf1b1e049463d80331c4e175470a80b109ae2b5c0ac41199c46191c07c8dcf0cf6046470a80b109ae056417b81291c1e17341128c7b1072363a094c15905ee02c426b864701f2373c0aa8649054631ec6c782e5096e04a40e387570ebd0566323824e82ab02c427285531c4a1af41d48ac306e504667118119029313a40584133802a044a081c63f049103ce0ca82da81a7120c13e40c99e42011a062c4dd018502f60998bb281730e8431440b386f6064a058c64701fe0912056cc9b028e36da04bc6df1add021604b84e509ba021422b83f7039e05b40df4097880e139426e8085039e05b40dd406980d205b4026842b0172237407e8096815737ec64c81471b6902a62778304806b102c01a4097819203cc5c183bd168d0216220823680db0d1404787a7040d016664b80d31acd012e09487a512f900be34785f708c20a2402c8063005e0fec054826f07fe02ac042840100da05dc26b80ef0c5a179413d85d70c6605540258097015a02c405e85231f163d3c3f08ea70166313400c8cae817b323471b8cf50d46)) (q (ReplayFast.packedGroup 6 0xa1c023406981fe191c0af81ce80b7097c06a404d805e396a01bc01108d500d62b680148067154c00a8463070e1b0c026827b0b8a13940344015805e005401b8035011a04bc2694015806600d400a81150c8e067a01bc035006e005402d80330241016e01a8185006f00dc02d80c1029208b202dc037004200d404680090b9a044432380ff029205a477a82070baa399c64d8e871b6e0a0425b8ecb0f5605aa01bc035011a00dc0608de2806f00d4004808d1906367401b8e57029239540888e4b1522209c0b48e53096e1b7c329867d0e7100de1548035805e00d401b80331ad6125c01b8a77018900d60178035006e0214039403580b6000401b80330c8e00d2042c5d500b700dc042864700b600cc72a80b1019e07b40bf80bd00ad02160ea80850306056a02dc6790c8e00dc02d8035806a067a039c0331c85016e53b8037805e00da026c457158100ee75583de806f00dc6a0803b0292390a01dc03b018a0812020c0b1067a139479c80c2807703046ec80b701da082201bc0ff006e357401d8d6d018a352c2ea8d6b09d2026405781b50976355402d8c6504be35a4495878d0eb205cc68b403b806e03fc32380e5009900de07f8647008201cc0d6813f039a008401d811b108e03fc7338e691b4613a404c8037036a322402d82191cca3abc21d81728077008432380c101fe00ec0578dfd036e0bdc16d82e102c500ee01080ff0c8e211c24a803b1cce2a4427487d10245073632380c101fe395405781cc827f39cc72584e9015e12ec72d813f191d06b60398041018203fc323820d035a046c2ea81cd9bc639240e4c01f108d06b60e485d500ae191c33c80c101fe378c00f81ad1522211c3e884651c92048c2e386bd09ba13940db81cd07361a1433f8a30841b17547254073818a01060608073041a007c00080c101fe191c02088471c910396072833c824703fc3238122845306c463a420f841e17aa10dc3451d9508366ec80011bc5082672182058baa38b2026cd4b009a3502100c5d51c8502e607f864705be1c244ba80b883a30c545b5415f82be0e6418a83c306c1073e07f86470721057e16d82f905ea0eec1b041278baa3292090c15f006b18e401a40ed8bea25b453a802d024d016e2af805b097e03b2057c4e901fe191c1a0811b024202ba091c121024506de07f86470236015c119812a833f06e477f840b0c220fea01ac035019e02f2057c02d013218fc27484a70abe02ba0afc1b91036235c318815e83170d64035818b064a3e1a05ecad90179048e0da812307f106162e98a74811b1734113855301d2093432381550b8e02340c0c6e90bd505a607f864702a2130c25f8245158605a2097c63f1dde093427480ff004a086c357841106de1a6201cc01100490026097800d00720022072cf0905fe061451c852b01c9042e0c6810a816f02dc02b817f81620a9426b817e82eb01e439340c98652032209ec13d05c503be1e282b2810f190404340cb8b46032a01bc63f006d02560168094814b0294077415f897a073a0accf09066904de2e686cc81fb00b4246400183be000205ec0fd017902d626e80b4808b17e4022411b8bf2040e0ee85c6818703fc0ac8553020602c4323819f011a030a084c4b70e7103e66f08c810e72366a065c56302121c3a062c0ff020605641b580b109ba191c0cf81cd0187030c1fb80c50c322b2a062c3f7042203142ec86110b8d03160c0862481870fec06185d70bca171c309821081873ddc311820d0b8217aa05ec2fb0a5a0742046c6b5158a2e9a03cc9cd18e5019e0c280fd0a5a155a022c76708da1fec033829511ee032c12a848f008a023415e403b9cc6399c05e8dea800302b403c803b0eea000205ac4e50189022e2ea8d88807701e405b88530076046c03c802f016a325a01dc11b007601e405a800100f2019464386450012005c0458b8f108d02d60bb87ba8077046c03c802f007601e401787bb05c202d2045c35d00ca070426f86710e5214cc04580c302e902d610084b3075d00ee0af86b7007632246108da309661eec07c82e10f1e0f1a040c0b50e4e1e3c09b4079800206dc01780810236081400e8023192e01e463a4205805e02041028645108d08167318645048a13a433041c3803a0812040c08103861914017811b04be183c4038205804631d2100c13b18d9070e040813b0c8a00bc08d822b0451046e2b680008103070c0178001040200bc02b8001036e02044298e5a810300bc00081b71bd612cc1ec8001036e191424a802f03fa0204676805d055e322410c811b0baa399473381350d2e0b0c162807b81ae0b8403d4203803a0a2a0e1c02f000206dc2ea81c31ccd08066d181b780ce00aa0b8c25b0a0500060178001009a03ec02b416384063a7209bc1630402241205ac209040a0ecc05a4117803a319a07cc7cf1d720f841ef8499093615c42a884f708ee149a05bc53f05a60d741b68048809b3bb4017800100ae17242e185c103fa1eec7a9835d064e2b241d287010dfe0c5426f8ac3009a14cc17183c505e9000600080ad805a3bb2000c001005e02b408b864301f200740fe80410c8602da08bc0ad005e319405680010c8600bc01b8378815f02bc17e40ed82e20bf2020c11700821092056c0ed000200bc05641278c8613a410d81b7094d02b632180210baa04dc0d686650eca) (ReplayFast.packedGroup 6 0x390401f8e3900db0084145403f807e17d401785cb1e060802024cb010fd61a3201fc021002a17540398049005e39047228e331c72390c1408043096205bc6ec859f0dbe337403b8c7f007e015c397806c80ef010c4018ecb104a0cec0b68b14809301cc2ea802f1c86172c3f9804900262a5c40d8449088e02a476e861108d2072c06940499c6601240d340738baa0084039802f1c82391471c8e4309620d040ee8075876a015a039c5d5005e390c2e58340808319040814033806600540564033802a00cc0208069805e38fa020c033008204740178e38808300cc0208051805e3502020c033008200bc7214041805e00cc0348e390082007c26c894d09663652020ce3900e6376418582130082135c028831c80830c2c07d831102ce010472083c918fd01a601780331c7200cc24a802f00d201cc6ec804300e901ce24a840306160cfa034c033005e01a4397863c80d300bc058803301e6376471c838100a7196c7764033802a00cc029818e80cf37e40b78e82806700bc02980331bf20c2c0e980911cc500ce00f8053005e00cc23d8e628067039c01980030e4e1e3c03b4053805e019c0298d270fae0a3c4e48d5480a7014c033802f00d206c4632405380ce0234021802f1aaa04146b584d900a635b414785f9030e03345738a6100ae085c183836b1f160a0c3f080470f120d2c08c406780ce0234021802f011e02cc05781051d1637f4185833d0e4618ec12e809f1a0a12c40398057007e06cc64d40af816a190405740b5803e19a435c40b3808602cc07981051bf902ce32280af8086072204fc1051d0d023e033808d008600bc04780af016a027c0e980b31bf902d60828e668167007c021809f051e061c10a8057060e0dac35f828b05060cec0598e86815f023c745809f1cd1023e2ee80531ccd019e05e808d005e02dc05d8043011e019c0578019017e0b3c3c787a901720c2c3eb821304fe085c05a40b998ea360c01f85bb198902be2d086b8811f02f4046802f016e02e405d804300ae02bc00c808f017e18ec19e830b0451023e167878f0f5208a418587d7042609fc10b808f1d5e36e205fc1b1193102be35c80af096636e205ec08d005e02dc05d80431bd60c2c18881670426010410b8e650962368c1d18eae8177007c23d84d9003e25342598da2817302e405b808d005e02ec0798dea817703cc3228043108e006411440b9811a00bc26c801f0bea02fc17b812b00ae0d743dd82e10bea010c1978e9d0a32085c410813c816f0234017828f030e015c05b81d300a617e4147867900860f64108821506d6298410b83070506011c1a582530166096c0f18791029e04e205bc4d9101a04aa05ac1e504820b8405a407389620d140398f8480cf28e4033408d811a00bc6ae80ad837e02c2015c5b5005a00aa046c08d014319040ca830d042a084c30e861f0d36179c1fd408d815a02840588e5d1392028405880ad1be229a404640b586760b5a050c0ad0162028405a802f0362396c7398c8f003200bc51c80af00ae272407d8def00ce1364738894d096a36aa05ac0b11cfe39840d88c95003228e401789c91bee0cbc54884d90e6e1fac07d8db100ce25f473e40b1881624fc0588a2d0fae02ec30c81b88163044c2058ac3005e16b47c084fd033502be1a285230e4e3d3c41f8682815b00bc050809f051e17e40c380e7019a2b9c3eb80570006085c17b830706d618940ed834b04a6096c2f281b102260ff426b81e3025605d43c74075861601d2050c02f015a03cc2fa85dd0c8a02fc53c8a57147205641638ac9027a1c0428c85950c42084410b8e6f1ce204346d54053815a3c242fa828f06b6033402982ba813710e46584099820e0192046c5251cb901de03b80cd06323402044c33b02a502164228ee880eb085403a816502ba1694286814280ef0c4c1c740738fca3a4c3fa406990061492033c6bd01120c1c17f809b0165019610785ec809338cc1308cdc80830b9c4c1403d8606010201dcc63003e01e201ac25d047d00ce03080e6802b030400a829700660cb400a4033802a011400a864701fe091405a84d70066154c01e8035007617342e3804900d239cc64d8dfd1b6e0424743403b806a005432380ff048a02d42d780cb006600f401d8e731936390c6fe8db70432019474382e5096e1012032c5c9098605dc33a403d8baa019400a80ff007a191c2a980330b9a002412285c709ae02d4024806700d303fc261815080cf378c6ce8c830212394a032c5d5002a03fc01e8af30c8e154c2e68009048a171c26b80b5009232046f08ce31b36006c07f86470e7220e425682f70e1e0b7c28c852d067620d470940498b9a088c11381550d6a0602020c2ed05b500f600a80450baa00ee01a80ff0c8e0054019824509ae02d446e803b008201cc23687fb080201247a280670a5a019400b81cf0e1e068419d8355095a07441e582750142034407c83df0f963a4c641823f04be375c01e8d90809316bc06580ff00d21af42ab84c3009206642f080b9035e0d8414e862880e701040198e48808300d401d864701fe0102032c0ff00ca14b41a681a30311012632385c909860bc433a403b802a191c07f8245016a16bc06584d7006614ac03b8049069e12b419d835700e603e4724846d0ff63bb42fa84010bae189c13f803b048101ce19e82ff0192))) (q (q (ReplayFast.packedGroup 6 0x1d614c8a6280e300b410f82d50b8d019e18b803280bb014471540278baa000c01380a5001639b4029c5f90d79009e2e5802700ba19046dc8ef7001636a2013c027005e3a22013c0270816014c0928ca305ca019c08f812680cf049406181250816014c18d81290c023acc62b40278816014c10c8067004e0b22033c015024a102c0298dbf1d1e01c464f405d805e1d2a029c0030ff600fa01bc045007d005e199869c8017005c005813b006e00bc2ea800100a6017403380750976124c26b80571ad63a2c0bd838480eb04b46344067808600bc320816f05b2211a02ec0370baa00540178c9704f6124c22980571ace05140334053805e04b463281251ab900de01b802f0baa02040218d050c8205bc12f8847034e008c654403782761754040803719fa049462a4037805e19040b78003006e07a40f08074806f0494628400b802e04ec017801700a6002c021805d0b36029c01b405d8ada0204628400b80ba002c02e817d191d01762b68081065a313a029c017002a014c0058c9680a715b400a808118a5002e005849300ba03aa00bc02f00fa000c01f801700a6010c74b8003007e1fec2008d9518fe12cc580855480a7000c00a8e3e802f01f400a8083000600fc2b68003007e1a0426b87fb08020f6400a801701ba015c63f801d010a3d3c029872c8107000c71f407d800638e4001832d007d00d63d4878f04ba201401a4037806e31b203ac84719b501c6172819c8093173411781f7057e0192001caed000500de74b8d16800700dc00185d102f100de01780090baa000c00a803700e201f404180750b9a021c3f9809f00ae16842cf8048810f02bc3f98e8d1a1605346de4083800617542fc85cd02661fcc739407d806e023c05a807d0bf23c1c11d8265074e1534023808306020cda03ec5a30b1606ac01240758bf2000a038c045000501ae7c28d06806f00441358061064a00dc2e081dd01fa095405b80ef017900de030832504d6004406c80371e0a3b0c2e280b901260b0402383530d120a441d080a301e20b7c2d78718804b0d6407d806b0311000e0178015000601c47318da3008612cc03a80250022003467680cb191101de01083b480eb002400180711912399400a82031cc501c6001806d8266396a001c13300da01c4001804305e61d3c19d8025001a31b400e801100fa32f2001c13300da01c4043813300da01c4179863b00ee010c25980250efe1d3c006833b0732000c386832900ea162400e8c9d059a02c203ac00d1a0e314400e80bf00e9000e036813300e2010c179874f06760094006825b00062d9400e80d0800701b4179813300e2010c3a7877f07320ddc1b0825b067600940068003002a07f40598089198a0704153824b018d0226021877f05e61d3c1cc81110156054203bc0890e1a085c03b40b1817e015a03bc0151d0a01dc002877f05ee0bcc3a7833b04e6359c0068c97003a3b2c13f8190811300547428077001a325c00e800505e602243a7407785e6174401281fb0cf601dc1c440719cea01c467b8011016101c617980b1000a00343a78071191d02c617985d1004a0aac0fd868b00ee015a043c011010d02ae7c082c50181021e021802480ef096c14940718676007403e406d80e2031400880b10086168474a806d1b6a3a246b4802105021cac76583b50cca1fac19d80570ea6225c02f87af0a320abc0c480ab021501b6062801100e202c40218e950266005423885d500da36e468b8db700420a040b780091b0631b436f807680db175400880431d2a16842e68009019201b46b68d6b18ca05bc0438d2702ae0bbc0a386ed0af502c600a80c5002201c409984711b5639d473884b5015205bc2e68009019237bc0ab8c8f028e1b7c4a286ed05de02c2062c071018a16840668d030baa3a1c0b78009019d034e2918056819b01c406280cd0012168410180d18baa326c0b780cf8386167a066c0c500e200241018c50818b01c4099801519ee36ac73a8e71096a02a40b78009038637bc64780c502d6015c03e82e101f60762038c0151b6604cc06680710022005474084b70b9a002464b85d51d06019c0b582e10086021a038c0151cee39ec0048c91003a1c9c41f85d51cf201c470f873704d901c600a816f1be236b40048c91003a1c9c3d485cd0022017c07d80dd010e357c170884100e2096c0c6828d03ed033600a8e81026600547378d011b6612dc0048c97019700742cf40c98b9a0bac11881f8818b01241a28523059a20d425a801d1931030e00e802318ed01266808d071a06314465e852300910306064831513660f2c13c40bf83de08bc48a8046817b0bac02340b980be00440ee8359064a3c14098868901720e84023405d80ba3a7a05dc4b70cad02e613281f7056a094205bc5cd006d02d6035826906a2311a059c09116c902c613881fa815f008408b40ad805e39ba054c5d5005e39ca04fc021003a31a2048c021003a3192047c0fb031500f631a803c80d338bc028c39d006500fe0288015007e01a2046c63b0b9e3bd201fc033007e00bc716407389660ed201fc073007e00bc32485d51c86196c1c64073807e295c017803f00423914719828100e6086c02b4073805e38cc140802f0c92008431d80fb1d961c9c19d87990e9e0b7c2ea82f70cb6390c10586ad0612085c15b82e6801f173c007403f805e) (ReplayFast.packedGroup 6 0x33da003c003000a00b2001c125000200f4022808d0bf2001c01780290012015400185d5007e36dc01380d301ea3a1a004c03d0baa000c022803f011a17e401480411e0e096c0048c6f1b82371449581b90f1618b43a8804e801300f42ea8003007e00243078ca080130b9425a8f4103ae1e3c28c875b0cce0092003c02f000200f400388370001001e00a8641028100160008005007a001c0108023005e0114693816f06f1001e003802f0012003400c872b0fd60a2c00e84b315ca022200ec6170681006601e85f9008d003600a8db3002a00f42ea801f1d06340432085f90e2a040c74085df00ad0026006802f00110036022802f007a00a40068057193a02440398c6c801b0774017803d0baa0d0464d4009802a325a002c0010bf200f4004802f000a00740234009805e00f40148005003a01043f98057000e067439582e10fd6010c18180950516185c25984e3087201aa002c02f002a00f4004878f000a01143398d18800b0054029800502de00243c7800d0eb6001c17284b7038e37e2006c01510063802004c015007a0014029800704320f1c17080450682010c181809500123abc68480310105002600a8db2800b00540a0803c800300140008009007e00e471940098006004c0748005800a00bc6d1400580be001400480030026016c2008a63001a0a6c017802b011200646444009800200bc7194005805e0004002806d00b9001600080030075000601780050002017a002c04d03be014400985d500be0014092806319763134679816f014a330c0048cf080c7098c09285cb03be014400985d50c1e32241bf8c8a800b05f4026800500bf00540318e62800b00bc000cda303be0144009866103be014400984b3000239a40348deb0daa355403b8057070633b402f8049191208640a384191cca001435e807b010d01a60ef8051002605bc330406786162d7a02dc051044e08441fd8619026d00ee01f804508da24fc718401b8076006c03c40478baa0a2c35e8e86800f001c01e4029805201f2019c033008d013e36f8608809720dc6d5403d80b6013c009803d044217e41478ae7009607ec08082528097004c1478a61007a0884134804a80b70714009404f8b9a00f2025c047007a01d4009403d80ce004a002c0050079012600282ae808700143c04039800a3cf201bc00505b500ce1138048805b0054056400f8006003a015c0150065007e00281a8801312d40dd4007800600da002c02b0012001407b80ff005a0d0400f8007032d007e00f802b0002002407b8005005a0d040374007800a00ac00480f7005a0d040458005005a0d040158009000e17543724007803e001400385f900960b5412b825b0c7600ac00480f7005a0d0429181d70baa3812015c0f70012016c0218080803f016c00f8003001200bc32c401f80720012004c02f00b603fc004801f0006367c027800501f600b4003802b0bf201c40718711010a037c673401f8012016c00280ff000e024c6cf80690bf2012c038863b05aa007c72c817104ad024e0118009000a03fc0168007068217e402580710c760b5401f825704b617546de85031d19013e07d802f00ad012e002802d1de90026021831b0012001401683410151002602d802f001100e6027803e800b0014025803881030c6c6f040398072004a02dc005009703a402840398636010c005804c806b13641b44013805e003e0098009801e0024716400f806a392c6ce85cb0816235c26b8039001e394c25a82c912fa085c3f084590bdd00e66ce82e51ca6003e00784650d7900d60048e2d0a1600e47298d9d05ca00d402581931905012e01c8e53001238b41ec84bb0102135c02b847909261c6a01cc50b001238b401c805b00ad00e60048e2d1b3a00d4049849319ca12ec26b850b08721eda01ac0091c5a00e47298de30966010c31d86bd0726016c02b8465009600d464185b719c900e66f184b3001238b40d282cf05ca1e444128f41017619540b78e550cfa181c23c4009801204cc72540098012320c0258d9c80270054728400f801e1e3c3d4801319ca097411f833b03ce0c6c070400f801e0cb4042400f801e20c464140138636003c641863b0026173c74a8039010a38b400c85c7108e1192049c1110126378c2528e5509b20f4c6ce4093802a3944021803d1906077c1ec8d9d09661af40b080d705c210040e38f6f07bd022625987168103142c040805b8c7604d402d84648103394c02183d90976135c23c8e530e3606a4724810f1b39016e31d83930f52016c1a381348097005472884b30b3606cc042401f803e008c04240498b9a012403282b91ebd00ce040803303e6088c047804b05de089c5af809914c5012e01981330112096c019808f010607cc025822301260c1c0de830b013a027c04b809b005e349a04dc09b059e32dc4098444812f00cc04b81ff0c1a204c15687cf076e3bc204dc365005e026a04fc02f1ab9024e5af8032811300cc11381f4809702246b98d790066012c041808f85e6089c1908a63136600e4153874e809700cc040822518d62d7c17b830b1a3a012c6954089811e0224041408f8f6200ca044c033044619240f982270b9a2d7c1908a6300ca20bc08340878c6a036c0f889150f761bc2042c02f1a95004600880e8810700bc6b440818b9a00ca03ec003000200fa025c4d90095)) (q (ReplayFast.packedGroup 3 0x2005c005000e002c033802f1bdd002e047802d044e1ffc0d88111003602840178dab1ce600d473840098142088c11385cd16be07d418382ef0065001e002802f001d001600180510025000e0058001800a000401e80030bf200bc0038057008202a2003c015000e00bc0008045000600f401480050e6a0024030804903d63d3c26b800d0c820d0404a8303002e00da006c001007a000c00280a88013000401e8005000600240b780a8801300540178001007a00a400280030e6a175402280091ac633f46fa80df1b5d002600a802f000201140038003007a00140f080290e6a0dc432083410b92053c6ae804b01be) (ReplayFast.packedGroup 2 0x1801300a204cc0038017000a002c0078009043a00040178009002a0044680400180020054130843907ba1f2c3a1807f005e0162004c0110002298c13f82270b9a088c050808f00ca002430c825b07fe08f400684d70f5215fc3dc4017873a001a006c00d001f100402d400d8296))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29293 : (runProg 6 (evenMask 217) (s29293,get4 s29293 0) p29293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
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
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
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
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h37 h50 h51 h54 h57 h67 h74 h89 h99 h116 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s29293 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3758,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u51 Z943 51),Z5262,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1818,Z6398,Z1818,Z1818⟩,⟨(R u54 Z2748 54),Z7380,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4758,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨Z1160,Z5610,Z1160,Z1160⟩,⟨(R u48 Z2050 48),Z6808,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,(R Z7800 u37 37),Z3009,Z3009⟩⟩,⟨⟨Z471,Z4922,Z471,Z471⟩,⟨(R u89 Z1389 89),Z5956,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u48 Z2259 48),(R Z7009 u37 37),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u119 Z3251 119)⟩,⟨⟨Z665,Z5104,Z665,Z665⟩,⟨(R u96 Z1558 96),(R Z6170 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),(R Z7178 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,Z5298,Z1016,Z1016⟩,⟨Z1905,(R Z6463 u37 37),Z1905,Z1905⟩,⟨(R u119 Z2833 119),Z7450,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z297,Z4784,Z297,Z297⟩,⟨(R u32 Z1203 32),Z5697,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2113,Z6881,Z2113,Z2113⟩,Z3052⟩,⟨⟨Z530,Z4981,Z530,Z530⟩,⟨(R u32 Z1430 32),Z6020,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2311,Z7054,Z2311,Z2311⟩,Z3321⟩,⟨⟨Z706,Z5142,Z706,Z706⟩,⟨(R u96 Z1603 96),(R Z6206 u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2471 48),(R Z7228 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3517⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3872,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5389,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1955,(R Z6622 u37 37),Z1955,Z1955⟩,⟨(R u113 (R u89 Z2934 89) 113),(R Z7543 u37 37),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z336,Z4850,Z336,Z336⟩,⟨(R u96 Z1244 96),Z5749,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2167,Z6917,Z2167,Z2167⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R Z563 u67 67),Z5031,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1481,Z6062,Z1481,Z1481⟩,⟨Z2341,(R Z7087 u37 37),Z2341,Z2341⟩,Z3372⟩,⟨⟨Z761,Z5183,Z761,Z761⟩,⟨(R u96 Z1647 96),(R Z6262 u37 37),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2507 113),(R Z7290 u74 74),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4735,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u54 Z1105 54),Z5501,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z6736,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨Z2987,Z7651,Z2987,Z2987⟩⟩,⟨⟨Z374,Z4887,Z374,Z374⟩,⟨Z1307,Z5849,Z1307,Z1307⟩,⟨(R u99 Z2223 99),Z6958,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u54 Z3166 54)⟩,⟨⟨Z621,Z5066,Z621,Z621⟩,⟨Z1516,Z6114,Z1516,Z1516⟩,⟨(R u112 Z2376 112),Z7134,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3424⟩,⟨⟨Z894,Z5230,Z894,Z894⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6322,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2671 116),Z7322,(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3762,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u51 Z955 51),Z5266,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R u99 Z1846 99),Z6404,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),Z7397,(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩⟩,⟨⟨Z283,Z4763,Z283,Z283⟩,⟨(R u119 Z1181 119),Z5636,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u112 Z2065 112),(R Z6821 u37 37),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3028,(R Z7816 u37 37),Z3028,Z3028⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4932,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1399 89),Z5966,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u112 Z2273 112),Z7019,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3264⟩,⟨⟨Z669,Z5108,Z669,Z669⟩,⟨(R u32 Z1574 32),(R Z6178 u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2430 112),(R Z7186 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3488⟩⟩,⟨⟨⟨Z147,Z3854,Z147,Z147⟩,⟨(R u116 Z1022 116),Z5306,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1918 u97 97),Z6484,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7467 u37 37),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z305,Z4805,Z305,Z305⟩,⟨(R u32 Z1212 32),Z5712,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2134 u97 97),Z6885,(R Z2134 u97 97),(R Z2134 u97 97)⟩,(R Z3077 u52 52)⟩,⟨⟨(R Z536 u9 9),Z4992,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1444 96),(R Z6034 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2326,Z7061,Z2326,Z2326⟩,Z3326⟩,⟨⟨Z721,Z5146,Z721,Z721⟩,⟨(R u96 Z1607 96),(R Z6226 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2475 112),(R Z7237 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3524⟩⟩,⟨⟨⟨Z182,Z3876,Z182,Z182⟩,⟨Z1076,Z5422,Z1076,Z1076⟩,⟨Z1968,Z6646,Z1968,Z1968⟩,⟨Z2946,(R Z7570 u37 37),Z2946,Z2946⟩⟩,⟨⟨(R Z348 u67 67),Z4859,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1283 89),Z5788,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2179,Z6931,Z2179,Z2179⟩,Z3145⟩,⟨⟨Z569,Z5047,Z569,Z569⟩,⟨(R Z1489 u25 25),Z6076,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2345,Z7095,Z2345,Z2345⟩,Z3384⟩,⟨⟨Z774,Z5189,Z774,Z774⟩,⟨(R u96 Z1651 96),Z6286,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7294,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4742,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1126,Z5508,Z1126,Z1126⟩,⟨(R u119 (R u99 Z2020 99) 119),Z6746,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨Z2991,(R Z7666 u37 37),Z2991,Z2991⟩⟩,⟨⟨Z379,Z4900,Z379,Z379⟩,⟨Z1333,Z5862,Z1333,Z1333⟩,⟨(R u99 Z2229 99),Z6970,(R u99 Z2229 99),(R u99 Z2229 99)⟩,Z3181⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5070,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z6122,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2386 112),(R Z7149 u37 37),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3434⟩,⟨⟨Z920,Z5240,Z920,Z920⟩,⟨Z1756,Z6342,Z1756,Z1756⟩,⟨(R u116 (R Z2675 u115 115) 116),Z7333,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5272,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z6422,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u119 Z2816 119),Z7408,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨Z289,Z4769,Z289,Z289⟩,⟨Z1188,Z5652,Z1188,Z1188⟩,⟨(R u112 Z2074 112),Z6841,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3037⟩,⟨⟨Z512,Z4942,Z512,Z512⟩,⟨Z1403,Z5981,Z1403,Z1403⟩,⟨(R u112 Z2280 112),(R Z7038 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z677,Z5125,Z677,Z677⟩,⟨(R u32 Z1578 32),(R Z6185 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2434 112),(R Z7202 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3496⟩⟩,⟨⟨⟨Z151,Z3861,Z151,Z151⟩,⟨(R u116 Z1030 116),Z5311,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1923 u97 97),Z6542,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z7502,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z317,Z4811,Z317,Z317⟩,⟨(R u32 Z1221 32),Z5727,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2144,(R Z6893 u37 37),Z2144,Z2144⟩,(R u116 Z3092 116)⟩,⟨⟨Z544,Z5013,Z544,Z544⟩,⟨(R u96 Z1451 96),Z6042,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2330,Z7070,Z2330,Z2330⟩,Z3333⟩,⟨⟨Z737,Z5158,Z737,Z737⟩,⟨(R u32 Z1629 32),Z6238,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2479 112),(R Z7256 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3572⟩⟩,⟨⟨⟨Z187,Z3880,Z187,Z187⟩,⟨(R Z1089 u81 81),Z5462,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1976 u118 118),(R Z6723 u37 37),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2965,(R Z7605 u37 37),Z2965,Z2965⟩⟩,⟨⟨Z353,Z4865,Z353,Z353⟩,⟨(R u89 Z1293 89),Z5813,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2186 u74 74),Z6936,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3152⟩,⟨⟨Z588,Z5057,Z588,Z588⟩,⟨Z1500,Z6098,Z1500,Z1500⟩,⟨(R u48 Z2350 48),Z7105,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3395⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5198,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z6296,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2557 113),Z7300,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩⟩,⟨⟨⟨Z247,Z4746,Z247,Z247⟩,⟨Z1138,Z5540,Z1138,Z1138⟩,⟨(R u48 Z2035 48),Z6766,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2995,(R Z7745 u37 37),Z2995,Z2995⟩⟩,⟨⟨Z404,Z4906,Z404,Z404⟩,⟨(R u89 Z1340 89),Z5870,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u99 Z2233 99),Z6979,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R Z3208 u118 118)⟩,⟨⟨Z645,Z5078,Z645,Z645⟩,⟨(R u32 Z1533 32),(R Z6138 u37 37),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2402 48),Z7156,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3443⟩,⟨⟨Z926,Z5248,Z926,Z926⟩,⟨(R Z1761 u97 97),Z6353,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7355,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3829,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,Z5284,Z992,Z992⟩,⟨(R u116 Z1860 116),Z6453,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u119 Z2823 119),(R Z7426 u37 37),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z293,Z4775,Z293,Z293⟩,⟨(R u119 Z1192 119),Z5687,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6860 u37 37),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,(R Z3046 u115 115)⟩,⟨⟨Z520,Z4961,Z520,Z520⟩,⟨(R u32 Z1420 32),(R Z6000 u37 37),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2295,(R Z7046 u74 74),Z2295,Z2295⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z693,Z5133,Z693,Z693⟩,⟨(R u96 Z1599 96),(R Z6196 u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2458 48),(R Z7212 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3505⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨Z1042,Z5362,Z1042,Z1042⟩,⟨(R u54 Z1943 54),(R Z6602 u37 37),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2927 113),(R Z7523 u37 37),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z322 u5 5),Z4831,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u96 Z1236 96),Z5744,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2159,Z6900,Z2159,Z2159⟩,Z3108⟩,⟨⟨Z557,Z5019,Z557,Z557⟩,⟨(R u96 Z1458 96),Z6050,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2334,Z7079,Z2334,Z2334⟩,Z3341⟩,⟨⟨Z741,Z5172,Z741,Z741⟩,⟨(R u96 Z1643 96),Z6245,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2483 112),(R (R Z7271 u37 37) u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3614⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3885,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1094 u81 81),Z5480,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u119 Z2006 119),(R Z6731 u74 74),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2978,Z7615,Z2978,Z2978⟩⟩,⟨⟨Z360,Z4871,Z360,Z360⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5834,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2205,Z6944,Z2205,Z2205⟩,Z3156⟩,⟨⟨(R Z614 u74 74),Z5062,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u89 Z1509 89),Z6106,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2361 48),Z7115,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3417⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5214,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1712,Z6304,Z1712,Z1712⟩,⟨(R u116 Z2667 116),(R Z7312 u37 37),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3660⟩⟩,⟨⟨⟨Z267,Z4753,Z267,Z267⟩,⟨(R Z1145 u118 118),Z5586,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u48 Z2044 48),Z6783,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,Z7752,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),Z4912,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z5883,Z1380,Z1380⟩,⟨(R u48 Z2248 48),Z6994,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3234⟩,⟨⟨Z652,Z5095,Z652,Z652⟩,⟨(R u96 Z1548 96),Z6160,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2406 48),Z7172,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3451⟩,⟨⟨(R Z933 u81 81),Z5258,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),(R Z6372 u37 37),(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7370 u37 37),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u51 Z945 51),Z5263,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1843 u35 35) u52 52),Z6400,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u54 Z2749 54),Z7381,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z276,Z4759,Z276,Z276⟩,⟨Z1175,Z5618,Z1175,Z1175⟩,⟨(R u112 Z2058 112),(R Z6810 u37 37),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3016 51),(R Z7801 u37 37),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z472,Z4926,Z472,Z472⟩,⟨(R u89 Z1390 89),Z5958,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2260 48),(R Z7013 u37 37),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u119 Z3254 119)⟩,⟨⟨Z666,Z5105,Z666,Z666⟩,⟨(R u96 Z1559 96),(R Z6172 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R (R Z7180 u37 37) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3847,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1017,Z5303,Z1017,Z1017⟩,⟨Z1906,(R Z6464 u37 37),Z1906,Z1906⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7461 u37 37),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z298,Z4799,Z298,Z298⟩,⟨(R u32 Z1206 32),Z5704,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2115,Z6882,Z2115,Z2115⟩,Z3055⟩,⟨⟨Z531,Z4984,Z531,Z531⟩,⟨(R u32 Z1431 32),Z6022,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2314,Z7055,Z2314,Z2314⟩,Z3322⟩,⟨⟨Z707,Z5143,Z707,Z707⟩,⟨(R u96 Z1604 96),(R Z6208 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2472 112),(R (R Z7230 u37 37) u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3519⟩⟩,⟨⟨⟨Z179,Z3873,Z179,Z179⟩,⟨Z1070,Z5397,Z1070,Z1070⟩,⟨Z1957,(R Z6624 u37 37),Z1957,Z1957⟩,⟨(R u113 Z2936 113),(R Z7544 u37 37),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z340,Z4854,Z340,Z340⟩,⟨(R u96 Z1245 96),Z5752,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2168,Z6920,Z2168,Z2168⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R Z564 u67 67),Z5039,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1482,(R Z6070 u37 37),Z1482,Z1482⟩,⟨Z2342,Z7088,Z2342,Z2342⟩,Z3375⟩,⟨⟨Z771,Z5184,Z771,Z771⟩,⟨(R u96 Z1648 96),(R Z6264 u37 37),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2508 113),(R Z7291 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4736,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u54 Z1114 54),Z5502,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u99 Z2016 99),Z6738,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2988,(R Z7660 u37 37),Z2988,Z2988⟩⟩,⟨⟨Z375,Z4889,Z375,Z375⟩,⟨Z1325,Z5852,Z1325,Z1325⟩,⟨(R u99 Z2224 99),Z6961,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u54 Z3167 54)⟩,⟨⟨Z622,Z5067,Z622,Z622⟩,⟨(R u32 Z1520 32),Z6118,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2377 112),Z7135,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3425⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5233,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1749,Z6324,Z1749,Z1749⟩,⟨(R u116 Z2672 116),(R Z7324 u37 37),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z957 u17 17),Z5267,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z6410,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),Z7399,(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩⟩,⟨⟨Z284,Z4766,Z284,Z284⟩,⟨Z1185,Z5637,Z1185,Z1185⟩,⟨(R u112 Z2067 112),Z6827,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3031,(R Z7817 u37 37),Z3031,Z3031⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4933,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1400 89),Z5970,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u112 Z2274 112),Z7020,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z670,Z5110,Z670,Z670⟩,⟨(R u32 Z1575 32),(R Z6180 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R Z7189 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3491⟩⟩,⟨⟨⟨Z148,Z3858,Z148,Z148⟩,⟨(R u116 Z1024 116),Z5308,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1919 u97 97),Z6492,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z7489,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z308,Z4806,Z308,Z308⟩,⟨(R u32 Z1215 32),Z5720,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2135 u97 97),Z6886,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3078 u52 52)⟩,⟨⟨(R Z538 u9 9),Z5001,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1445 96),(R Z6036 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2327,Z7067,Z2327,Z2327⟩,Z3327⟩,⟨⟨(R Z723 u74 74),Z5147,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1608 96),(R Z6230 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2476 112),(R (R Z7249 u37 37) u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3525⟩⟩,⟨⟨⟨Z184,Z3877,Z184,Z184⟩,⟨Z1077,Z5453,Z1077,Z1077⟩,⟨(R Z1971 u118 118),Z6710,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2958,(R Z7589 u37 37),Z2958,Z2958⟩⟩,⟨⟨(R Z349 u67 67),Z4861,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1286 89),Z5801,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2183,Z6932,Z2183,Z2183⟩,Z3146⟩,⟨⟨Z573,Z5050,Z573,Z573⟩,⟨(R u89 Z1497 89),Z6090,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2346,(R Z7099 u37 37),Z2346,Z2346⟩,Z3385⟩,⟨⟨Z775,Z5190,Z775,Z775⟩,⟨(R u96 Z1652 96),Z6288,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z7295,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4743,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1127,Z5511,Z1127,Z1127⟩,⟨(R u99 Z2021 99),Z6747,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2992,Z7670,Z2992,Z2992⟩⟩,⟨⟨Z380,Z4903,Z380,Z380⟩,⟨(R u89 Z1335 89),Z5864,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u99 Z2230 99),Z6972,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R Z3205 u118 118)⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5071,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z6124,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2388 112),(R Z7150 u37 37),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3436⟩,⟨⟨Z921,Z5242,Z921,Z921⟩,⟨Z1757,Z6346,Z1757,Z1757⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7335 u37 37),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5275,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u99 Z1853 99),Z6440,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u119 Z2817 119),Z7413,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨Z290,Z4771,Z290,Z290⟩,⟨(R u119 Z1189 119),Z5658,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u112 Z2076 112),Z6845,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3038⟩,⟨⟨Z517,Z4947,Z517,Z517⟩,⟨Z1404,Z5990,Z1404,Z1404⟩,⟨(R u112 Z2285 112),(R Z7039 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z678,Z5127,Z678,Z678⟩,⟨(R u32 Z1580 32),(R Z6186 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2435 112),(R Z7205 u74 74),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3498⟩⟩,⟨⟨⟨Z158,Z3862,Z158,Z158⟩,⟨(R u116 Z1031 116),Z5312,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1924,Z6558,Z1924,Z1924⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7504 u37 37),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z318,Z4812,Z318,Z318⟩,⟨(R u96 Z1229 96),Z5733,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2145,Z6894,Z2145,Z2145⟩,(R u116 Z3093 116)⟩,⟨⟨Z545,Z5014,Z545,Z545⟩,⟨(R u96 Z1452 96),Z6044,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2331,Z7072,Z2331,Z2331⟩,Z3335⟩,⟨⟨Z738,Z5160,Z738,Z738⟩,⟨(R u32 Z1632 32),Z6240,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2480 112),(R (R Z7265 u37 37) u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3589⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3881,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R Z1090 u81 81),Z5463,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1977,Z6724,Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7609 u37 37),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z354,Z4866,Z354,Z354⟩,⟨(R u89 Z1296 89),Z5814,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R Z2187 u74 74),(R Z6938 u37 37),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3153⟩,⟨⟨Z590,Z5058,Z590,Z590⟩,⟨(R u89 Z1503 89),Z6100,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2351 48),Z7108,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3397⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5203,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z6298,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2558 113),Z7304,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3654⟩⟩,⟨⟨⟨Z261,Z4749,Z261,Z261⟩,⟨Z1142,Z5541,Z1142,Z1142⟩,⟨(R u48 Z2038 48),Z6769,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2996,(R Z7746 u37 37),Z2996,Z2996⟩⟩,⟨⟨Z405,Z4908,Z405,Z405⟩,⟨(R u89 Z1342 89),Z5871,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u99 Z2235 99),Z6980,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R Z3210 u118 118)⟩,⟨⟨Z647,Z5083,Z647,Z647⟩,⟨(R u32 Z1535 32),(R Z6140 u37 37),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2403 48),Z7157,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3445⟩,⟨⟨Z927,Z5253,Z927,Z927⟩,⟨(R Z1762 u97 97),Z6356,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u116 Z2680 116),Z7359,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1001,Z5287,Z1001,Z1001⟩,⟨Z1899,Z6454,Z1899,Z1899⟩,⟨(R u119 Z2827 119),Z7427,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z294,Z4777,Z294,Z294⟩,⟨(R u119 Z1193 119),Z5688,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6861 u37 37),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,(R Z3047 u115 115)⟩,⟨⟨Z521,Z4969,Z521,Z521⟩,⟨(R u32 Z1424 32),Z6002,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2302,(R Z7050 u74 74),Z2302,Z2302⟩,Z3317⟩,⟨⟨Z694,Z5137,Z694,Z694⟩,⟨(R u96 Z1600 96),(R (R Z6201 u37 37) u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2461 48),(R Z7217 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3510⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3868,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5363,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1946 u37 37),(R Z6604 u37 37),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7524,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z325,Z4839,Z325,Z325⟩,⟨(R u96 Z1238 96),Z5745,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2162,(R Z6905 u74 74),Z2162,Z2162⟩,Z3109⟩,⟨⟨(R Z559 u67 67),Z5020,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1466,Z6053,Z1466,Z1466⟩,⟨Z2338,Z7082,Z2338,Z2338⟩,Z3351⟩,⟨⟨Z742,Z5175,Z742,Z742⟩,⟨(R u96 Z1644 96),Z6246,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2484 112),(R Z7275 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3615⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3886,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1095,Z5481,Z1095,Z1095⟩,⟨(R u119 (R u99 Z2009 99) 119),Z6732,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨Z2979,(R Z7644 u37 37),Z2979,Z2979⟩⟩,⟨⟨Z365,Z4874,Z365,Z365⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5837,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2212,Z6949,Z2212,Z2212⟩,Z3157⟩,⟨⟨Z616,Z5063,Z616,Z616⟩,⟨(R u89 Z1510 89),Z6108,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2363 48),Z7117,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3418⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5215,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6310,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u116 Z2668 116),Z7313,(R u116 Z2668 116),(R u116 Z2668 116)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4754,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R Z1146 u118 118),Z5591,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u48 Z2045 48),(R Z6785 u37 37),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z3004 51),Z7753,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4914,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R Z1381 u25 25),(R Z5887 u74 74),(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2249 48),Z6998,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R Z3235 u55 55)⟩,⟨⟨Z656,Z5097,Z656,Z656⟩,⟨(R u96 Z1549 96),Z6162,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2407 48),(R Z7173 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3452⟩,⟨⟨(R Z934 u81 81),Z5259,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z6374,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2724 113),(R Z7374 u37 37),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u51 Z946 51),Z5264,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1844 u52 52),Z6401,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u54 Z2750 54),Z7395,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z277,Z4760,Z277,Z277⟩,⟨(R u119 Z1178 119),Z5624,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u112 Z2061 112),Z6811,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z3017 51),(R Z7802 u37 37),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z475,Z4927,Z475,Z475⟩,⟨Z1395,(R Z5962 u74 74),Z1395,Z1395⟩,⟨(R u48 Z2261 48),(R Z7014 u37 37),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u119 Z3255 119)⟩,⟨⟨Z667,Z5106,Z667,Z667⟩,⟨(R u96 Z1560 96),(R Z6174 u74 74),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R Z7181 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3462⟩⟩,⟨⟨⟨Z141,Z3848,Z141,Z141⟩,⟨Z1018,Z5304,Z1018,Z1018⟩,⟨Z1907,Z6465,Z1907,Z1907⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7465 u37 37),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z299,Z4802,Z299,Z299⟩,⟨(R u32 Z1209 32),Z5706,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2125,Z6883,Z2125,Z2125⟩,Z3056⟩,⟨⟨(R Z533 u9 9),Z4988,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1432 32),Z6026,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2318,Z7058,Z2318,Z2318⟩,Z3323⟩,⟨⟨Z717,Z5144,Z717,Z717⟩,⟨(R u96 Z1605 96),(R Z6222 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2473 112),(R Z7231 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3521⟩⟩,⟨⟨⟨Z180,Z3874,Z180,Z180⟩,⟨Z1071,Z5414,Z1071,Z1071⟩,⟨Z1959,(R Z6626 u37 37),Z1959,Z1959⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7545 u37 37),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z346,Z4857,Z346,Z346⟩,⟨(R u96 Z1247 96),Z5760,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2170,(R Z6924 u37 37),Z2170,Z2170⟩,Z3133⟩,⟨⟨Z565,Z5040,Z565,Z565⟩,⟨Z1486,(R Z6072 u37 37),Z1486,Z1486⟩,⟨Z2343,Z7092,Z2343,Z2343⟩,Z3378⟩,⟨⟨Z772,Z5185,Z772,Z772⟩,⟨(R u96 Z1649 96),Z6266,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2515 113),(R Z7292 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4740,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1122,Z5505,Z1122,Z1122⟩,⟨(R u119 Z2017 119),(R Z6740 u37 37),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2989,(R Z7664 u37 37),Z2989,Z2989⟩⟩,⟨⟨Z377,Z4896,Z377,Z377⟩,⟨Z1327,Z5859,Z1327,Z1327⟩,⟨(R u99 Z2226 99),(R Z6963 u37 37),(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u54 Z3175 54)⟩,⟨⟨Z628,Z5068,Z628,Z628⟩,⟨(R u32 Z1521 32),Z6120,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2378 112),Z7136,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3427⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5236,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1751,Z6338,Z1751,Z1751⟩,⟨(R u116 Z2673 116),Z7325,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z967,Z5270,Z967,Z967⟩,⟨(R u99 Z1848 99),(R Z6418 u37 37),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),Z7401,(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩⟩,⟨⟨Z285,Z4767,Z285,Z285⟩,⟨Z1186,Z5638,Z1186,Z1186⟩,⟨(R u112 Z2071 112),Z6828,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3032,Z7830,Z3032,Z3032⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4935,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1401 89),Z5974,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u112 Z2275 112),Z7021,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z671,Z5117,Z671,Z671⟩,⟨(R u32 Z1576 32),(R Z6182 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),(R Z7190 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3493⟩⟩,⟨⟨⟨Z149,Z3859,Z149,Z149⟩,⟨(R u116 Z1025 116),Z5309,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1920 u97 97),(R Z6538 u37 37),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2840,(R Z7493 u37 37),Z2840,Z2840⟩⟩,⟨⟨Z309,Z4807,Z309,Z309⟩,⟨(R u32 Z1218 32),Z5723,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,Z6887,Z2136,Z2136⟩,(R u116 Z3080 116)⟩,⟨⟨Z539,Z5002,Z539,Z539⟩,⟨(R u96 Z1446 96),Z6038,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2328,Z7068,Z2328,Z2328⟩,Z3328⟩,⟨⟨Z735,Z5148,Z735,Z735⟩,⟨(R u32 Z1627 32),Z6234,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2477 112),(R Z7250 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3564⟩⟩,⟨⟨⟨Z185,Z3878,Z185,Z185⟩,⟨Z1082,Z5455,Z1082,Z1082⟩,⟨Z1972,Z6719,Z1972,Z1972⟩,⟨Z2959,Z7590,Z2959,Z2959⟩⟩,⟨⟨(R Z351 u67 67),Z4862,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1290 89),Z5807,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R Z2184 u74 74),Z6933,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3147⟩,⟨⟨Z579,Z5053,Z579,Z579⟩,⟨(R u89 Z1498 89),Z6092,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2347,Z7100,Z2347,Z2347⟩,Z3393⟩,⟨⟨Z777,Z5192,Z777,Z777⟩,⟨(R u96 Z1653 96),Z6290,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7297,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4744,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,Z5531,Z1129,Z1129⟩,⟨(R u119 (R u99 Z2022 99) 119),(R (R Z6756 u37 37) u74 74),(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨Z2993,Z7687,Z2993,Z2993⟩⟩,⟨⟨Z401,Z4904,Z401,Z401⟩,⟨(R u89 Z1337 89),Z5865,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2231,(R Z6974 u37 37),Z2231,Z2231⟩,(R Z3206 u118 118)⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5072,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1531 32),Z6130,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2389 112),(R Z7151 u37 37),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3437⟩,⟨⟨Z922,Z5243,Z922,Z922⟩,⟨(R Z1759 u97 97),Z6348,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7342,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5277,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z6442,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u119 Z2821 119),(R Z7415 u37 37),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z291,Z4773,Z291,Z291⟩,⟨(R u119 Z1190 119),Z5671,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2083,Z6847,Z2083,Z2083⟩,Z3041⟩,⟨⟨Z518,Z4956,Z518,Z518⟩,⟨Z1411,Z5992,Z1411,Z1411⟩,⟨(R u112 Z2286 112),(R Z7040 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z679,Z5128,Z679,Z679⟩,⟨(R u32 Z1581 32),(R Z6188 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2437 112),(R (R Z7207 u37 37) u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3500⟩⟩,⟨⟨⟨Z159,Z3863,Z159,Z159⟩,⟨(R u116 Z1034 116),Z5342,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1937,Z6562,Z1937,Z1937⟩,⟨(R u113 Z2921 113),Z7505,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z320,Z4817,Z320,Z320⟩,⟨(R u96 Z1232 96),Z5738,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2146,Z6898,Z2146,Z2146⟩,Z3101⟩,⟨⟨Z548,Z5015,Z548,Z548⟩,⟨(R u96 Z1456 96),Z6046,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2332,(R Z7074 u37 37),Z2332,Z2332⟩,Z3337⟩,⟨⟨Z739,Z5164,Z739,Z739⟩,⟨(R u32 Z1636 32),Z6242,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2481 112),(R (R Z7269 u37 37) u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3596⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3883,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R Z1091 u81 81),Z5464,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z2002 u35 35) u55 55),Z6729,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7610 u37 37),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z356,Z4867,Z356,Z356⟩,⟨(R u89 Z1299 89),Z5815,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R Z2188 u74 74),Z6939,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3154⟩,⟨⟨Z591,Z5059,Z591,Z591⟩,⟨(R u89 Z1504 89),(R Z6102 u74 74),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2352 48),(R Z7110 u37 37),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3399⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5211,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z6300,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z7305,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3656⟩⟩,⟨⟨⟨Z262,Z4751,Z262,Z262⟩,⟨(R Z1143 u118 118),Z5558,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u48 Z2039 48),(R Z6771 u37 37),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2997,(R Z7747 u37 37),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z443 65),Z4910,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1359 u74 74),Z5872,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2238,Z6981,Z2238,Z2238⟩,Z3211⟩,⟨⟨Z650,Z5092,Z650,Z650⟩,⟨(R u96 Z1546 96),Z6142,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2404 48),Z7170,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3446⟩,⟨⟨(R Z931 u81 81),Z5256,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1763 u97 97),Z6362,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7360,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3831,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1014 u52 52),Z5290,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1900,(R Z6461 u37 37),Z1900,Z1900⟩,⟨(R u119 Z2828 119),(R Z7445 u37 37),(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z295,Z4779,Z295,Z295⟩,⟨(R u119 Z1194 119),Z5692,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6862 u37 37),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,(R Z3049 u115 115)⟩,⟨⟨Z522,Z4972,Z522,Z522⟩,⟨(R u32 Z1425 32),Z6004,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2305,(R Z7052 u74 74),Z2305,Z2305⟩,Z3318⟩,⟨⟨Z695,Z5140,Z695,Z695⟩,⟨(R u96 Z1601 96),(R (R Z6202 u37 37) u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2465 48),(R (R Z7219 u37 37) u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3512⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3869,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5368,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1951,(R Z6618 u37 37),Z1951,Z1951⟩,⟨(R u113 Z2930 113),Z7528,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z326 u5 5),Z4848,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1241 96),Z5746,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2164,(R (R Z6909 u37 37) u74 74),Z2164,Z2164⟩,Z3115⟩,⟨⟨(R Z560 u67 67),Z5022,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1476,Z6054,Z1476,Z1476⟩,⟨Z2339,Z7083,Z2339,Z2339⟩,Z3352⟩,⟨⟨Z747,Z5176,Z747,Z747⟩,⟨(R u96 Z1645 96),Z6248,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2485 112),(R Z7276 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1101,Z5490,Z1101,Z1101⟩,⟨(R u99 Z2010 99),Z6734,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2984,Z7645,Z2984,Z2984⟩⟩,⟨⟨Z366,Z4875,Z366,Z366⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5840,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u99 Z2217 99),(R Z6951 u37 37),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3158⟩,⟨⟨(R Z617 u74 74),Z5064,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1511 89),Z6110,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2364 48),(R Z7129 u37 37),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3420⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5217,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6318 u37 37),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2669 116),Z7317,(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3680⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4755,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R Z1147 u118 118),Z5597,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u48 Z2047 48),Z6790,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u51 Z3007 51),Z7767,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u65 Z450 65),Z4916,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1383 u25 25),Z5951,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u48 Z2254 48),Z6999,(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3236 u55 55)⟩,⟨⟨Z658,Z5101,Z658,Z658⟩,⟨(R u96 Z1556 96),Z6166,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2408 48),(R Z7174 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3454⟩,⟨⟨Z936,Z5260,Z936,Z936⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z6392,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2725 113),(R Z7375 u37 37),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u51 Z954 51),Z5265,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u99 Z1845 99),Z6402,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u54 Z2754 54),Z7396,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z282,Z4761,Z282,Z282⟩,⟨Z1180,Z5635,Z1180,Z1180⟩,⟨(R u112 Z2064 112),Z6819,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3026,(R Z7815 u37 37),Z3026,Z3026⟩⟩,⟨⟨Z478,Z4929,Z478,Z478⟩,⟨(R u89 Z1397 89),(R Z5964 u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2269 112),(R Z7015 u37 37),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3260⟩,⟨⟨Z668,Z5107,Z668,Z668⟩,⟨(R u32 Z1573 32),(R Z6176 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2429 112),(R Z7185 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3463⟩⟩,⟨⟨⟨Z146,Z3849,Z146,Z146⟩,⟨(R u116 Z1019 116),Z5305,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1912,Z6466,Z1912,Z1912⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z7466 u37 37),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z300,Z4803,Z300,Z300⟩,⟨(R u32 Z1210 32),Z5707,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2133 u97 97),(R Z6884 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3075⟩,⟨⟨(R Z534 u9 9),Z4989,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1440 96),Z6030,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2319 u37 37),(R Z7060 u37 37),(R Z2319 u37 37),(R Z2319 u37 37)⟩,Z3325⟩,⟨⟨(R Z720 u74 74),Z5145,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1606 96),(R Z6224 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2474 112),(R Z7235 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3522⟩⟩,⟨⟨⟨Z181,Z3875,Z181,Z181⟩,⟨Z1072,Z5417,Z1072,Z1072⟩,⟨Z1963,(R Z6628 u37 37),Z1963,Z1963⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7549,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z347 u67 67),Z4858,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1281 89),Z5785,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2176,Z6929,Z2176,Z2176⟩,Z3141⟩,⟨⟨Z567,Z5042,Z567,Z567⟩,⟨(R Z1488 u25 25),Z6074,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2344,Z7093,Z2344,Z2344⟩,Z3380⟩,⟨⟨Z773,Z5186,Z773,Z773⟩,⟨(R u96 Z1650 96),Z6282,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7293,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4741,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1124,Z5506,Z1124,Z1124⟩,⟨(R u119 Z2019 119),Z6741,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2990,(R Z7665 u37 37),Z2990,Z2990⟩⟩,⟨⟨Z378,Z4897,Z378,Z378⟩,⟨(R Z1329 u25 25),Z5860,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2228,Z6964,Z2228,Z2228⟩,(R u54 Z3176 54)⟩,⟨⟨Z634,Z5069,Z634,Z634⟩,⟨(R u32 Z1522 32),Z6121,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2385 112),(R Z7145 u37 37),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3433⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5237,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1753,Z6340,Z1753,Z1753⟩,⟨(R u116 Z2674 116),Z7331,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z984 u81 81) u115 115),Z5271,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u116 (R u99 Z1850 99) 116),(R Z6420 u37 37),(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u119 Z2815 119),(R Z7403 u37 37),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z287,Z4768,Z287,Z287⟩,⟨(R u119 Z1187 119),Z5649,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u112 Z2073 112),(R Z6840 u37 37),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3035,Z7831,Z3035,Z3035⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4941,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1402 89),Z5978,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u112 Z2279 112),Z7035,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z676,Z5124,Z676,Z676⟩,⟨(R u32 Z1577 32),(R Z6184 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2433 112),(R (R Z7194 u37 37) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3495⟩⟩,⟨⟨⟨Z150,Z3860,Z150,Z150⟩,⟨(R u116 Z1028 116),Z5310,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z1922 u97 97),(R Z6540 u37 37),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7494,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z310,Z4808,Z310,Z310⟩,⟨(R u32 Z1219 32),Z5724,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2138,Z6889,Z2138,Z2138⟩,(R u116 Z3086 116)⟩,⟨⟨Z542,Z5007,Z542,Z542⟩,⟨(R u96 Z1450 96),Z6040,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2329,Z7069,Z2329,Z2329⟩,Z3331⟩,⟨⟨Z736,Z5152,Z736,Z736⟩,⟨(R u32 Z1628 32),Z6236,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2478 112),(R Z7255 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3566⟩⟩,⟨⟨⟨Z186,Z3879,Z186,Z186⟩,⟨Z1083,Z5459,Z1083,Z1083⟩,⟨(R Z1974 u118 118),Z6721,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2962,Z7596,Z2962,Z2962⟩⟩,⟨⟨(R Z352 u67 67),Z4863,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1292 89),Z5809,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R Z2185 u74 74),Z6934,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3151⟩,⟨⟨Z580,Z5056,Z580,Z580⟩,⟨(R u89 Z1499 89),Z6094,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2349 48),Z7104,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3394⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5197,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z6294,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2556 113),(R Z7299 u37 37),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4745,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1133,Z5537,Z1133,Z1133⟩,⟨(R u48 Z2032 48),(R Z6762 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2994,(R Z7741 u37 37),Z2994,Z2994⟩⟩,⟨⟨Z403,Z4905,Z403,Z403⟩,⟨(R u89 Z1338 89),Z5868,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u99 Z2232 99),Z6975,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3207⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5077,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1532 32),Z6132,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2399,Z7155,Z2399,Z2399⟩,Z3439⟩,⟨⟨Z923,Z5247,Z923,Z923⟩,⟨(R Z1760 u97 97),Z6350,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7354 u37 37),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3826,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z989,Z5280,Z989,Z989⟩,⟨(R u116 Z1856 116),Z6446,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u119 Z2822 119),Z7424,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z292,Z4774,Z292,Z292⟩,⟨Z1191,Z5679,Z1191,Z1191⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6856 u37 37),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3044⟩,⟨⟨Z519,Z4957,Z519,Z519⟩,⟨(R u32 Z1419 32),(R Z5998 u37 37),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2287 112),(R (R Z7045 u37 37) u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z680,Z5131,Z680,Z680⟩,⟨(R u32 Z1582 32),(R Z6194 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2457 48),(R Z7208 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3501⟩⟩,⟨⟨⟨Z160,Z3864,Z160,Z160⟩,⟨Z1036,Z5353,Z1036,Z1036⟩,⟨Z1942,Z6566,Z1942,Z1942⟩,⟨(R u113 Z2924 113),Z7511,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z321 u5 5),Z4828,(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1235 96),Z5743,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2156,Z6899,Z2156,Z2156⟩,Z3105⟩,⟨⟨Z551,Z5016,Z551,Z551⟩,⟨(R u96 Z1457 96),Z6048,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2333,Z7075,Z2333,Z2333⟩,Z3339⟩,⟨⟨Z740,Z5167,Z740,Z740⟩,⟨(R u32 Z1642 32),Z6244,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2482 112),(R (R Z7270 u37 37) u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3613⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3884,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1093 u81 81),Z5476,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u99 Z2004 99),Z6730,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7611 u37 37),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z359,Z4868,Z359,Z359⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5816,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2189,Z6943,Z2189,Z2189⟩,Z3155⟩,⟨⟨(R Z612 u74 74),Z5060,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u89 Z1505 89),(R Z6104 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2360 48),Z7111,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3412⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5213,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z6302,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 Z2666 116),Z7307,(R u116 Z2666 116),(R u116 Z2666 116)⟩,Z3658⟩⟩,⟨⟨⟨Z263,Z4752,Z263,Z263⟩,⟨(R Z1144 u118 118),Z5583,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u48 Z2041 48),Z6778,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2998,Z7751,Z2998,Z2998⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4911,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1360,Z5874,Z1360,Z1360⟩,⟨(R u48 Z2247 48),(R Z6993 u37 37),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3233 u55 55)⟩,⟨⟨Z651,Z5093,Z651,Z651⟩,⟨(R u96 Z1547 96),Z6158,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2405 48),Z7171,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3447⟩,⟨⟨(R Z932 u81 81),Z5257,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u99 Z1796 99),(R Z6370 u37 37),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7361,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3832,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1015 u52 52),Z5293,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1901,(R Z6462 u37 37),Z1901,Z1901⟩,⟨(R u119 Z2829 119),Z7446,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z296,Z4782,Z296,Z296⟩,⟨Z1195,Z5693,Z1195,Z1195⟩,⟨Z2110,Z6868,Z2110,Z2110⟩,(R Z3051 u115 115)⟩,⟨⟨Z529,Z4974,Z529,Z529⟩,⟨(R u32 Z1426 32),Z6018,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2308,Z7053,Z2308,Z2308⟩,Z3319⟩,⟨⟨Z697,Z5141,Z697,Z697⟩,⟨(R u96 Z1602 96),(R (R Z6203 u37 37) u74 74),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2466 48),(R Z7220 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3514⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3871,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5375,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1954,(R Z6620 u37 37),Z1954,Z1954⟩,⟨(R u113 Z2933 113),(R Z7539 u37 37),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z330,Z4849,Z330,Z330⟩,⟨(R u96 Z1242 96),Z5748,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2165,(R Z6914 u74 74),Z2165,Z2165⟩,Z3121⟩,⟨⟨(R Z562 u67 67),Z5028,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1480,Z6056,Z1480,Z1480⟩,⟨Z2340,Z7085,Z2340,Z2340⟩,Z3355⟩,⟨⟨Z749,Z5178,Z749,Z749⟩,⟨(R u96 Z1646 96),Z6254,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2487 112),(R Z7277 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4734,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u54 Z1102 54),Z5494,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R u99 Z2014 99),Z6735,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2985,Z7649,Z2985,Z2985⟩⟩,⟨⟨Z372,Z4876,Z372,Z372⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5841,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2218,Z6952,Z2218,Z2218⟩,(R u54 Z3163 54)⟩,⟨⟨Z618,Z5065,Z618,Z618⟩,⟨Z1512,Z6112,Z1512,Z1512⟩,⟨(R u112 Z2375 112),Z7130,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3422⟩,⟨⟨Z883,Z5224,Z883,Z883⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6320 u37 37),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2670 116),Z7319,(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3688⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4757,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1148,Z5603,Z1148,Z1148⟩,⟨(R u48 Z2048 48),(R Z6798 u37 37),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u51 Z3008 51),Z7768,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4921,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u89 Z1388 89),Z5954,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2255 48),Z7000,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u119 Z3248 119)⟩,⟨⟨Z659,Z5103,Z659,Z659⟩,⟨(R u96 Z1557 96),Z6168,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2409 48),(R Z7175 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3455⟩,⟨⟨Z941,Z5261,Z941,Z941⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z6394,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u113 Z2726 113),(R Z7376 u37 37),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29293 ok29293)
