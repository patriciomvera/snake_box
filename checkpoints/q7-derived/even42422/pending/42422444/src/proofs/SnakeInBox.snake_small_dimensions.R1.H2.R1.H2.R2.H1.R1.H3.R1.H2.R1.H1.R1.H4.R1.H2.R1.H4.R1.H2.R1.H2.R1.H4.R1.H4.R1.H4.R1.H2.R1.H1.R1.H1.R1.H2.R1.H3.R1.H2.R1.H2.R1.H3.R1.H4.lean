import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s12944 : Store4 := (node (node (node (node (node (lf 1204359) (lf 48933166964805) (lf 3178821) (lf 747672307484622856)) (node (lf 12147957907) (lf 120960776315090) (lf 9298239960631389061144) (lf 7784923158)) (node (lf 3557105701) (lf 14967038159) (lf 9372080995515052818484) (lf 1125991174495567910)) (node (lf 3825639449) (lf 139654822838458) (lf 78069889245198) (lf 3825639449))) (node (node (lf 22541666230281) (lf 181425459019852) (lf 3293523) (lf 76970377527308)) (node (lf 1252030385236410391) (lf 5973401685) (lf 9372062967922403770396) (lf 84669374955546)) (node (lf 828759099802173576) (lf 1777825) (lf 9150666026733141884986) (lf 137447141703748)) (node (lf 16845889723) (lf 3416479) (lf 141297579884570) (lf 16845889723))) (node (node (lf 112711552868493) (lf 14966972615) (lf 3285391) (lf 891789696731480076)) (node (lf 102814874558611) (lf 8255135771) (lf 7379535391378320605224) (lf 91266444738596)) (node (lf 1433767) (lf 16107815086) (lf 9372081008709192351820) (lf 1433767)) (node (lf 12819325087) (lf 3408153) (lf 141298385190950) (lf 12819325087))) (node (node (lf 927828394321764486) (lf 1728595) (lf 3391869) (lf 747675611254013966)) (node (lf 17044242358287) (lf 8389369933) (lf 9150566939844758159404) (lf 137447141310500)) (node (lf 1482805) (lf 139654554370230) (lf 9372081028500401651824) (lf 1482805)) (node (lf 5704851525) (lf 3260711) (lf 141301337981010) (lf 5704851525)))) (node (node (node (lf 565257) (lf 57730333745223) (lf 3260743) (lf 945830694041714696)) (node (lf 14295670931) (lf 47834326425623) (lf 9371657643955939688476) (lf 4563812374)) (node (lf 161631833489447) (lf 729169) (lf 9371900852629469298742) (lf 7785185330)) (node (lf 12416639157) (lf 16980599005) (lf 141296774479886) (lf 12416639157))) (node (node (lf 84122371432583) (lf 1679437) (lf 3318163) (lf 76969169682444)) (node (lf 10330573028833030774806) (lf 8120901705) (lf 9150566932148176764958) (lf 747682205102555162)) (node (lf 1523884) (lf 66528037642313) (lf 9372062984415078187066) (lf 1523884)) (node (lf 4094074925) (lf 3547567) (lf 10805084196) (lf 4094074925))) (node (node (lf 112161729937549) (lf 5436465229) (lf 3211639) (lf 1125976880844406796)) (node (lf 981871590655615122) (lf 122610245066907) (lf 9297996775047603634216) (lf 4563812388)) (node (lf 7583703087) (lf 1974481) (lf 9372026969911710318676) (lf 7583703087)) (node (lf 1564861) (lf 3522841) (lf 17247928370) (lf 1564861))) (node (node (lf 82209907429036952849072140) (lf 185823505596499) (lf 3539325) (lf 78072305451022)) (node (lf 86441664369572614550765582) (lf 16980353243) (lf 9372062976718496792620) (lf 115455700910116)) (node (lf 11363716799950966136868) (lf 113643749955258445950812216) (lf 1157502079175065608) (lf 11363716799950966136868)) (node (lf 179225630408775) (lf 3506473) (lf 1157562559697469558) (lf 179225630408775)))) (node (node (node (lf 9597689991) (lf 114912455614601) (lf 3457353) (lf 74771354501128)) (node (lf 98966516727954) (lf 135804250415315) (lf 9371783744745506291740) (lf 7785185302)) (node (lf 100617059360903) (lf 1827025) (lf 9372026953419035902006) (lf 108858631045188)) (node (lf 12416622745) (lf 1056893) (lf 17247387670) (lf 12416622745))) (node (node (lf 110512261111943) (lf 14832738445) (lf 3514795) (lf 76972793561100)) (node (lf 1269787) (lf 16711885015) (lf 9372062969021915398174) (lf 945840589646626842)) (node (lf 1450157) (lf 1621361843598065704) (lf 9298239987019668127816) (lf 1450157)) (node (lf 8389107741) (lf 3293455) (lf 17247830052) (lf 8389107741))) (node (node (lf 43432789811215) (lf 7583965257) (lf 3375481) (lf 6125012664882062114830)) (node (lf 1286173) (lf 999920078253867162) (lf 9298140890235679752232) (lf 7785037860)) (node (lf 7583703081) (lf 68727329169461) (lf 9372081014206750490710) (lf 7583703081)) (node (lf 2105533) (lf 3293467) (lf 108860308766788) (lf 2105533))) (node (node (lf 114908697043081) (lf 119860996235410) (lf 9372062961325334003728) (lf 84664811470870)) (node (lf 270367) (lf 6376087639) (lf 9371765743541136310324) (lf 7785480228)) (node (lf 65424633258023) (lf 2056315) (lf 1157533965012746248) (lf 65424633258023)) (node (lf 113812943986823) (lf 3277107) (lf 6124949611188743929864) (lf 113812943986823)))) (node (node (node (lf 13355835527) (lf 972891882211819656) (lf 3162451) (lf 1125974681821151240)) (node (lf 30238650343447) (lf 135804653068487) (lf 9371927859933582409756) (lf 84665751076890)) (node (lf 1384489) (lf 2105565) (lf 9150485882748046737466) (lf 115456506216516)) (node (lf 11585104751533025091610) (lf 2105585) (lf 141303753916438) (lf 11585104751533025091610))) (node (node (lf 110512261243017) (lf 6375989319) (lf 3260771) (lf 747674508521160716)) (node (lf 50031738740763) (lf 67626341195803) (lf 8043591156435308150824) (lf 91262820859940)) (node (lf 1433647) (lf 16980517037) (lf 9372081006510169096264) (lf 1433647)) (node (lf 4228341791) (lf 3211543) (lf 141304022384676) (lf 4228341791))) (node (node (lf 113809185431687) (lf 16174948559) (lf 3506553) (lf 78069889269774)) (node (lf 10537361549) (lf 6241869853) (lf 9298275998224501112872) (lf 115454224400420)) (node (lf 11879686289) (lf 136905775308983) (lf 9298276025712291807322) (lf 11879686289)) (node (lf 2105505) (lf 3490079) (lf 141303753916484) (lf 2105505))) (node (node (lf 1269907) (lf 12544308438262711230546) (lf 9371765728147973521432) (lf 4563697686)) (node (lf 1319071) (lf 8523603999) (lf 9298239976024551850036) (lf 945847186716393510)) (node (lf 104465954168998) (lf 69827243499579) (lf 141296640262156) (lf 104465954168998)) (node (lf 113263121064070) (lf 3506491) (lf 639585915353808904) (lf 113263121064070))))) (node (node (node (node (lf 1196166) (lf 57729259987013) (lf 3293509) (lf 74770146426888)) (node (lf 14295441555) (lf 1761367) (lf 9372026936926361485336) (lf 135247849357334)) (node (lf 1315079681447624741) (lf 14967038111) (lf 8043618185729653817398) (lf 108856349327410)) (node (lf 8120639541) (lf 114852675792889672658288700) (lf 78073983172622) (lf 8120639541))) (node (node (lf 40133852274697) (lf 181426532761676) (lf 3342675) (lf 693631310845132812)) (node (lf 1252047977422454807) (lf 5973385289) (lf 9372080982320913285148) (lf 84670180261914)) (node (lf 101166882300040) (lf 2105553) (lf 9298239979323086733370) (lf 101166882300040)) (node (lf 16845856923) (lf 3449251) (lf 1157560354500165658) (lf 16845856923))) (node (node (lf 112711552966797) (lf 13893165199) (lf 3457393) (lf 945832893065232396)) (node (lf 102815008776339) (lf 138003542139091) (lf 8043618178033072422952) (lf 91267250044964)) (node (lf 1564847) (lf 17047339182) (lf 9372026966613175435342) (lf 1564847)) (node (lf 12819226783) (lf 3424537) (lf 1157560355305472038) (lf 12819226783))) (node (node (lf 927837190414786694) (lf 50033618231379) (lf 3416479) (lf 78069889384462)) (node (lf 34636696838159) (lf 8389369885) (lf 9298239971626505338924) (lf 945864778902454308)) (node (lf 31339638579237) (lf 66528440393833) (lf 9372081032898448162936) (lf 31339638579237)) (node (lf 5704884293) (lf 3309863) (lf 17247928424) (lf 5704884293)))) (node (node (node (lf 303117) (lf 57729259986953) (lf 3293511) (lf 1107960283042971656)) (node (lf 12147990681) (lf 65426781003799) (lf 8043537106642709839900) (lf 108856349327382)) (node (lf 161631833538599) (lf 106390194915959185433296928) (lf 9371909859828724056118) (lf 135247849619506)) (node (lf 12416639145) (lf 17114816759) (lf 141296774578190) (lf 12416639145))) (node (node (lf 110510650499207) (lf 5167947789) (lf 3408225) (lf 76970377641996)) (node (lf 10330573028833030774792) (lf 8120901657) (lf 9371927861033094037534) (lf 747682208323780634)) (node (lf 1523886) (lf 66528037642281) (lf 9371864833728054919240) (lf 1523886)) (node (lf 8389107765) (lf 3211535) (lf 8657600548) (lf 8389107765))) (node (node (lf 112161730035853) (lf 7583965263) (lf 3252619) (lf 78067741671438)) (node (lf 981886983952629915) (lf 138003676356763) (lf 9371783751342576058408) (lf 108856349179940)) (node (lf 3288702993) (lf 68727597867093) (lf 9372081013107238862932) (lf 3288702993)) (node (lf 1564857) (lf 3195163) (lf 141303753916466) (lf 1564857))) (node (node (lf 82209907429036952849072136) (lf 120410953392339) (lf 3383707) (lf 78073110757390)) (node (lf 999903581619609754) (lf 14832853149) (lf 9372080991117006307372) (lf 115456506216484)) (node (lf 12617973941) (lf 113643749955258445145505848) (lf 1157503178686709768) (lf 12617973941)) (node (lf 179226167279687) (lf 3359023) (lf 5239505895649074839560) (lf 179226167279687)))) (node (node (node (lf 11208302727) (lf 119310502125705) (lf 3244363) (lf 945830694041976840)) (node (lf 116558702772370) (lf 135804250415303) (lf 9371846795140289593372) (lf 135247849619478)) (node (lf 95668787273862) (lf 2105567) (lf 9372062982216054931510) (lf 108859436351556)) (node (lf 1531963) (lf 2105599) (lf 10805084182) (lf 1531963))) (node (node (lf 92919001391241) (lf 120960239378572) (lf 3539297) (lf 76973598867468)) (node (lf 32437673631771) (lf 14564368585) (lf 9372080983420424912926) (lf 84669375217690)) (node (lf 12684992653) (lf 1007723) (lf 9372026963314640552008) (lf 12684992653)) (node (lf 12685107381) (lf 3440913) (lf 10805477412) (lf 12685107381))) (node (node (lf 1216014783430770703) (lf 7583965201) (lf 3408249) (lf 693632412504244238)) (node (lf 10478020867438799962124) (lf 9224371956933029675162) (lf 9371927866530652176424) (lf 135247849472036)) (node (lf 7583703057) (lf 2023543) (lf 9150666044325327929434) (lf 7583703057)) (node (lf 1515681) (lf 3326235) (lf 141300532297796) (lf 1515681))) (node (node (lf 7674638256168252850316) (lf 119861130453138) (lf 9372080975723843518480) (lf 84666958954518)) (node (lf 270365) (lf 6376087631) (lf 9150485879449511854132) (lf 137447141703716)) (node (lf 65424633258007) (lf 69827377979483) (lf 1157540562082611208) (lf 65424633258007)) (node (lf 118210990497927) (lf 3309875) (lf 630578717978099720) (lf 118210990497927)))) (node (node (node (lf 13356032135) (lf 118761216090248) (lf 3195219) (lf 639588115316588556)) (node (lf 47830836387863) (lf 999917878962176198) (lf 9298239962830412316700) (lf 84666959036442)) (node (lf 57727112241189) (lf 1810593) (lf 8855419042361449857082) (lf 135247849914436)) (node (lf 12685107355) (lf 3219847) (lf 88521021095962) (lf 12685107355))) (node (node (lf 1155085) (lf 5302181903) (lf 3309923) (lf 9224119711366920847372)) (node (lf 1270064574955225115) (lf 8255135827) (lf 9297969753449839362088) (lf 91264028819492)) (node (lf 11142112670088899641358) (lf 138554572898476) (lf 9371900864724097204300) (lf 11142112670088899641358)) (node (lf 4228243487) (lf 3277079) (lf 141298384650278) (lf 4228243487))) (node (node (lf 96217938927759) (lf 14027448465) (lf 3187075) (lf 945833992576598030)) (node (lf 14832345229) (lf 6241820749) (lf 9372062974519473537064) (lf 6979878948)) (node (lf 168228903354419) (lf 139654621749462) (lf 9372063002007264231514) (lf 168228903354419)) (node (lf 9445588753034933305504) (lf 3522847) (lf 141304022384708) (lf 9445588753034933305504))) (node (node (lf 1728659) (lf 12544308438262711230532) (lf 9371846792941266337816) (lf 108856349065238)) (node (lf 1319069) (lf 14967070935) (lf 9372026952319524274228) (lf 91266444984358)) (node (lf 1107989974287311014) (lf 13946306040904549089338) (lf 141296640360460) (lf 1107989974287311014)) (node (lf 117661167575174) (lf 3350935) (lf 74769206788104) (lf 117661167575174))))) (node (node (node (node (lf 106505) (lf 40136939708425) (lf 3211591) (lf 74771354386440)) (node (lf 12147990675) (lf 48934106587207) (lf 9372062965723380514840) (lf 137447141048342)) (node (lf 1368103) (lf 14966972575) (lf 9297996782744185028662) (lf 115454224400434)) (node (lf 8120639529) (lf 14020102025499227422780) (lf 141296774184974) (lf 8120639529))) (node (node (lf 40134926016521) (lf 181426532859980) (lf 3391829) (lf 693631312992616460)) (node (lf 1252047979033067543) (lf 8120901717) (lf 9371783745845017919518) (lf 1107970178647621658)) (node (lf 12550791341) (lf 9445732885817342951584) (lf 9372026955618059157562) (lf 12550791341)) (node (lf 1126004373065261210) (lf 3482023) (lf 141298384551972) (lf 1126004373065261210))) (node (node (lf 94568470151309) (lf 14966972559) (lf 3482023) (lf 76972793823244)) (node (lf 120409073868947) (lf 121510733439131) (lf 8855274917277769089064) (lf 1107976775717404708)) (node (lf 1433743) (lf 1657395039200477232) (lf 9372062995410194464846) (lf 1433743)) (node (lf 1056829) (lf 3473689) (lf 1157562554328760358) (lf 1056829))) (node (node (lf 927837191354310790) (lf 185823237144659) (lf 3441021) (lf 891790796243107854)) (node (lf 52228882882575) (lf 14832853205) (lf 9372026947921477763116) (lf 108859436351524)) (node (lf 64324987412517) (lf 66528440393817) (lf 17247830049) (lf 64324987412517)) (node (lf 1459212463857270853) (lf 3326247) (lf 141303753916520) (lf 1459212463857270853)))) (node (node (node (lf 565261) (lf 57729259970569) (lf 3342663) (lf 1125974681820889096)) (node (lf 14295670937) (lf 65427317907527) (lf 9297915703657241051164) (lf 115454224400406)) (node (lf 100617059377319) (lf 1827037) (lf 9298140897932261146678) (lf 137447141310514)) (node (lf 16711622839) (lf 17114783967) (lf 10804822038) (lf 16711622839))) (node (node (lf 92919001325703) (lf 12249052440094493409292) (lf 3440993) (lf 891789696731217932)) (node (lf 12416393353) (lf 14564384981) (lf 9372026940224896368670) (lf 84666959151130)) (node (lf 1417261) (lf 62129453998121) (lf 9371900862525073948744) (lf 1417261)) (node (lf 4094009373) (lf 3244303) (lf 17247535140) (lf 4094009373))) (node (node (lf 1171471) (lf 5436448841) (lf 3277175) (lf 747675606019391502)) (node (lf 981886983818403986) (lf 138003407855771) (lf 9371846801737359360040) (lf 115454224252964)) (node (lf 7583703085) (lf 68727597867061) (lf 9372026971011221946454) (lf 7583703085)) (node (lf 2105535) (lf 3244315) (lf 141304022384690) (lf 2105535))) (node (node (lf 82209907429036952849055752) (lf 981902380739747986) (lf 9371846788543219826704) (lf 1107963581578117134)) (node (lf 8191210140627843104910) (lf 14832804045) (lf 9371846805035894243374) (lf 1108000964973576228)) (node (lf 1499191) (lf 1153058410315055288) (lf 141296371269640) (lf 1499191)) (node (lf 179226167328839) (lf 3195187) (lf 630578716099051528) (lf 179226167328839)))) (node (node (node (lf 13355786375) (lf 118761216090310) (lf 3293515) (lf 74773770567688)) (node (lf 116560313417874) (lf 135804653068499) (lf 8855419025868775440412) (lf 137447141310486)) (node (lf 100066833784966) (lf 1810649) (lf 9372080996614564446262) (lf 1126008766681628740)) (node (lf 33539064487963) (lf 2105597) (lf 17247830038) (lf 33539064487963))) (node (node (lf 110511187435657) (lf 1695823) (lf 3195235) (lf 1107962482066227212)) (node (lf 50029859676187) (lf 16711885013) (lf 8043555127638289121320) (lf 84670180524058)) (node (lf 1548461) (lf 2072817) (lf 9298276015816687157320) (lf 1548461)) (node (lf 12685107373) (lf 3457297) (lf 17247928356) (lf 12685107373))) (node (node (lf 87420906365063) (lf 14027448525) (lf 3449251) (lf 747675606019506190)) (node (lf 10478164998020239958042) (lf 1126021967399051418) (lf 9298239969427482083368) (lf 137447141163044)) (node (lf 11879702673) (lf 66528440148023) (lf 9298239996915272777818) (lf 11879702673)) (node (lf 2105529) (lf 3391773) (lf 17247830084) (lf 2105529))) (node (node (lf 7674638256168252850312) (lf 1744981) (lf 8043537104443686584344) (lf 91262015537174)) (node (lf 270361) (lf 6376054863) (lf 9371846808334429126708) (lf 91264028917798)) (node (lf 65424633159703) (lf 69827377979451) (lf 141296371826696) (lf 65424633159703)) (node (lf 118211393151111) (lf 3326259) (lf 630578719186059272) (lf 118211393151111)))) (node (node (node (lf 891803995215036551) (lf 7181295693) (lf 3227987) (lf 639588117464072204)) (node (lf 47832447000599) (lf 1108007568621101266) (lf 9372026939125384740892) (lf 891797393312612378)) (node (lf 89464347826477860678565896) (lf 1777873) (lf 9150566947541339553850) (lf 137447141605444)) (node (lf 16845873339) (lf 3252619) (lf 141297579343898) (lf 16845873339))) (node (node (lf 42333143965709) (lf 6375989263) (lf 3342691) (lf 76970377756684)) (node (lf 1270064576834273307) (lf 6107586587) (lf 9150404808059149271080) (lf 891803990382395428)) (node (lf 1450159) (lf 17047617742) (lf 9372026965513663807564) (lf 1450159)) (node (lf 8523341855) (lf 3293463) (lf 141298384797734) (lf 8523341855))) (node (node (lf 96217938911367) (lf 14027432081) (lf 3219847) (lf 747675606824828942)) (node (lf 8117414157133615939724) (lf 8389369941) (lf 9372080988917983051816) (lf 7785185316)) (node (lf 168229171789875) (lf 139654621749430) (lf 9298276037806919712880) (lf 168229171789875)) (node (lf 46734412161093) (lf 3309861) (lf 141300532576326) (lf 46734412161093))) (node (node (lf 14161240211) (lf 14564368595) (lf 8855419023669752184856) (lf 115454224138262)) (node (lf 1319065) (lf 14967070927) (lf 9298276004821570879540) (lf 91267250290726)) (node (lf 135252682408119) (lf 139654890217690) (lf 1157562552583929868) (lf 135252682408119)) (node (lf 117661570228358) (lf 3408193) (lf 74771354271752) (lf 117661570228358))))) (node (node (node (node (lf 303113) (lf 57729796874311) (lf 3227975) (lf 891787497707962376)) (node (lf 14295474323) (lf 65426781003847) (lf 9372080980121890029592) (lf 91264028819478)) (node (lf 161631296618535) (lf 761937) (lf 9371846809433940754486) (lf 6979878962)) (node (lf 8120639513) (lf 14020102025498824769596) (lf 1157540562485264398) (lf 8120639513))) (node (node (lf 40134926082057) (lf 181426532859982) (lf 3424597) (lf 747674506507878412)) (node (lf 1252047979033116695) (lf 5973385241) (lf 9371846796239801221150) (lf 1125984577425539098)) (node (lf 1425580) (lf 2900074) (lf 9298276008120105762874) (lf 1425580)) (node (lf 4094124085) (lf 3514795) (lf 4563697697) (lf 4094124085))) (node (node (lf 112160656195725) (lf 999913480378695822) (lf 3506545) (lf 76973599129612)) (node (lf 837756402579759250) (lf 138003676356819) (lf 9150422822457658785832) (lf 1125991174495322148)) (node (lf 3288719401) (lf 13577380161131920359472) (lf 9372081009808703979598) (lf 3288719401)) (node (lf 96718788214909369626001440) (lf 3490073) (lf 17247830066) (lf 96718788214909369626001440))) (node (node (lf 9346855575561) (lf 185823505580115) (lf 3506557) (lf 945833992576860174)) (node (lf 86441664369572614550798350) (lf 14832853197) (lf 9298276000423524368428) (lf 1126008766681628708)) (node (lf 11363716799950966136882) (lf 66528440393785) (lf 17247928353) (lf 11363716799950966136882)) (node (lf 1630279) (lf 3408169) (lf 141304022384756) (lf 1630279)))) (node (node (node (lf 565285) (lf 99135754527527676485877768) (lf 3424585) (lf 747672309497905160)) (node (lf 14295670941) (lf 65426780905495) (lf 9371765730346996776988) (lf 6979878934)) (node (lf 96218610196615) (lf 1827033) (lf 9371927874227233570870) (lf 945864778902454340)) (node (lf 12416622761) (lf 2105473) (lf 141298384551958) (lf 12416622761))) (node (node (lf 110511187370119) (lf 14027432077) (lf 3473761) (lf 945832893064970252)) (node (lf 972878685320454280) (lf 14564384969) (lf 9298275992726942973982) (lf 891797393312874522)) (node (lf 11879686285) (lf 66527500509225) (lf 9371909869724328706120) (lf 11879686285)) (node (lf 8389107757) (lf 3260687) (lf 115459526115364) (lf 8389107757))) (node (node (lf 25840603766799) (lf 7583965261) (lf 3309943) (lf 78069889155086)) (node (lf 981886983952621714) (lf 1126021967399051474) (lf 9150566937645734903848) (lf 6979731492)) (node (lf 3288670225) (lf 66528305913909) (lf 9372062999808240975958) (lf 3288670225)) (node (lf 1548449) (lf 3277083) (lf 108856349327393) (lf 1548449))) (node (node (lf 79724190736521) (lf 117661972979858) (lf 9372026932528314974224) (lf 1125977980356034574)) (node (lf 999903581619609742) (lf 14832803997) (lf 9372080992216517935150) (lf 1126015363751493668)) (node (lf 30239992635415) (lf 140754200232120) (lf 141296371531784) (lf 30239992635415)) (node (lf 118211393167559) (lf 3227955) (lf 630578717038575624) (lf 118211393167559)))) (node (node (node (lf 11208351879) (lf 972891882211819656) (lf 3391821) (lf 74774575874056)) (node (lf 116560313417880) (lf 135804116164807) (lf 9150566931048665137180) (lf 747682203089272858)) (node (lf 100067236438150) (lf 1810641) (lf 8855337977568157040698) (lf 115455700910148)) (node (lf 67623924949019) (lf 2105593) (lf 17247928342) (lf 67623924949019))) (node (node (lf 110512261177481) (lf 5436465167) (lf 3228003) (lf 1125976880844144652)) (node (lf 50031738724379) (lf 1794139) (lf 9297933724652820332584) (lf 84670180818970)) (node (lf 1417357) (lf 1974445) (lf 9372062992111659581512) (lf 1417357)) (node (lf 12685058221) (lf 3490065) (lf 141303753916452) (lf 12685058221))) (node (node (lf 96216999387271) (lf 14027448521) (lf 3473785) (lf 78068681310222)) (node (lf 10478164998020239958028) (lf 6241869909) (lf 9372026945722454507560) (lf 108856349327396)) (node (lf 11879686313) (lf 1684412239320891446) (lf 9372026973210245202010) (lf 11879686313)) (node (lf 2105521) (lf 3490077) (lf 17247928388) (lf 2105521))) (node (node (lf 7674638256168252833928) (lf 64327135158341) (lf 9297915701458217795608) (lf 3355738134)) (node (lf 270353) (lf 6375989279) (lf 9150566944242804670516) (lf 891803990382641190)) (node (lf 135802102669479) (lf 68727731871803) (lf 141296371925000) (lf 135802102669479)) (node (lf 117661570236615) (lf 3391797) (lf 9224002615577585745928) (lf 117661570236615)))) (node (node (node (lf 1122313) (lf 7181393999) (lf 3277139) (lf 76968230043660)) (node (lf 47832447049751) (lf 1108007568621101254) (lf 9298275991627431346204) (lf 945840589646364698)) (node (lf 101166882300070) (lf 2105561) (lf 9371927876426256826426) (lf 135247850012740)) (node (lf 12819325083) (lf 3350935) (lf 141297579786266) (lf 12819325083))) (node (node (lf 112710479126669) (lf 14027448519) (lf 3211625) (lf 1125976880844259340)) (node (lf 1270064576834289691) (lf 67626072694811) (lf 9371765736944066543656) (lf 945847186716147748)) (node (lf 11745419407) (lf 17047617710) (lf 9372062994310682837068) (lf 11745419407)) (node (lf 12819325111) (lf 3326231) (lf 141298385092646) (lf 12819325111))) (node (node (lf 783713206245908614) (lf 14027399313) (lf 3277179) (lf 747675608032788494)) (node (lf 1302559) (lf 6241820701) (lf 8855419034664868462636) (lf 135247849619492)) (node (lf 168229171806259) (lf 1144050661371592886) (lf 9372063014101892137072) (lf 168229171806259)) (node (lf 5167980613) (lf 3211559) (lf 141300532674630) (lf 5167980613))) (node (node (lf 10537345171) (lf 14832804051) (lf 9150566928849641881624) (lf 6979616790)) (node (lf 1319057) (lf 14967070879) (lf 9372062981116543303732) (lf 1107976775717650470)) (node (lf 3825639465) (lf 139654890217658) (lf 141296774037518) (lf 3825639465)) (node (lf 1646665) (lf 3506497) (lf 693629111821877256) (lf 1646665))))))
set_option maxRecDepth 524288 in
private def p12944 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x71e0bc8508821f01a41a5839906460c7c0eb81d5042e178c0a68121021e1dba0a6c39907260534194853a829b0e641c985130a6503b60eb81d50245021619584f080d314fc16e827507320e5c1c9855f0b860ed424282a7010a0004049857105e200ec021803f01b213a4238814d038e0e5c1c9838f06460c4c0ec80ed048e12c42a282f700a20c2c03483a5085d071e0008011002e0d9c288408587260e5c1cc855f0a7e0c8c18981c705e2021412582530a8a11c4037824685e30c8c18c8232838f0e4c1cb84850732157c191831f03b2075c10b853704a2021403b847100460e1a042c397072600ec0e38003010a13fc1a885e0838f0e4c1cb8485054e170c16e8275071e0c6418984a1012606c403c807b0b6e071c168854f05e2156a1dac3970726172c1a884ff01021cac00143a5874a0ed2395c1d703aa07440e6875f07260e5c39e84b106460c4c008872b048e151239ec31f062607640ea81cd0eb60044077472b87260e5c1cc855f00520044017802d08e214dc26d8051065a16222f2c31303b2073407545cb8bca09d439580810b951cae04a85e18bbe0e5c1c9807b0b6e17842cb82890a9d17961cb839300fe022c27f83510b97000c2ef85d706460c7c2e5802f042d172e1cb83930a6e080c2f145c3872e0e4c07980f509421214045856706a213fa2dbc31f062601ec14d457980f60694168837c8ae30e4c1cb83990abe0c8c189824b04a615142388059048d14fe1ca8399067611a429f834b0ae2175a297c5df07260c7c189807b0bc20a6c2cb82890a5d15c61ca8399067604dc115857a8a7f0e5c1c981d50a7e175c1a883ff09fd14fe1cb839306460c7c0ee82150a6d14f6055847901ad112622e8448840b0e1c10682048a770cbc26b45138656133223dc323063e086c1cc83970726120c242851308f5009601285748a570e5c1ca83930ac60d542a8451386520e1c2ea8205840a1772288c397063e0c8c10b83930a6e121426d8027070d143e1cc83970726157c24184d70a660cbc01385748a17172c39e85c28a1305bc04444f1804215d2247c72b064d104e191831f03ae0754018876084470c9c209822288d311a41ca839907260e5c29f85410a7a0c8c18f8319091e0d2c29d828109e20d8c194852b042a1cbc2ec8507801e16da278c579001616c2247c469091d12fe03c8002891f15ec00585b488f30f5423183c088d30e541cc813706750e1e2b8856f040615d21b3c1d703aa1cb409043658102000a146c083000501b603683b307460f0c055408987260e5c28983950a2a0c8c18f83870bc60d2c1a6850909e202242348575051a141c10a82b9802a000a146c3950726145418f8319072e144c1c385e3069614241a684f1011e123c17181b1071e0d742f2836506ce1594046847908d202ac1e083a108c20e141ea80d5078a0e9420883c3074610b414083990a220944107830b051a0ae4285826b0a1d11a61c983950a2a0e5c28983870bc60d2c284834d09e20c7c04684790646075c0ea801f0ee9100e00785d4879310a42014387870e0e4c1cc8511072e144c1948507065612fc191831f043600c41fe438787260e6428883970a260ca4283832b097e0e5428a838f06460c7c18c81d503a20a0410d816b0a12007c01c84f106960a9416e84790356060c2b3838708d202ac1d483c88eeb086c0918507004e12fa06ec31903b2074403c80dc8ee703541eb83a708ce0e1a1d5c39507260df416683aa8ee305bc3a141c7838e035a3b7c393067d03b60e6831301d9030606080028edb0c2c21583a1082e08b23b3c30b0ece09ea3b5c2ed04651da60f88002821b04340bc41c786160f54231842a81a7071c06947678856109623184248ecb0c3c12343b988ba0ee23b1c46307ed1d86090801b043116b600d81168897099c05f841d079b112c1e645a98b5a16a40ed475f81fa1d6c18f81da87ff06dc0b541c787ae071c1d383fe8ebb006c001475b81fa02ba3acc23b0e1d1d2e02983ad080d1d1e0d88390875b112c1d6459d87160d821fec07b00050e461c882e3038e035c1fe846307a915fe1ef8106886b10d419344c587c20eee22083ba89830e641cb84c709820ca4262440b8eb207a21f2c4290815037e06f80be873f0e7c1f243cb87ca07b41cf840c875704143a383aa87370e6c20281ec87570e641ca8393067a0cfc1be837f046a04e415b8193028a1d2c39d859d0afe164407080bf00a60f2c22e83aa8e97172c1ca839306fe064c1cc833f02721d2c3a1c74502151cee0b887430e751d66205842907c51d5e143875583da1d4e1348751880a117420d474f82e20a1c3a644218852108221cc32704ce10e420fc441083d0f7e19383df08ba10d23a6c26902be108421483f28e9705c439e474982e21cd6193873502bd1d1e1cb839303aa07340bc835c8e8b0f7c1cd83ed02bd1d0e08587418e4e0fb239fc3ed07360f7c084473d82de166239dc17102bd1ce621c83268e6f1ca439a83268e5305940ae44138e52104a39ac43907e311041f8402b805601d2399c06f0022018a1cec39d044d105621484148e6316b408d85d488b708941cec39d0825100622d84008e5f0e5c1c9829706b51cb600880028e5710d421bc45d08090e761ce8437064d1ca622584368e4f11741ef472587320e4c0a0833e8e47075c0ea810d023d) (ReplayFast.packedGroup 6 0x11cc01c8031003e00bc129839507260e5c2b184870556061c07a838f01560f1c21884470689010616f8120807f007c1ca8393072e158c01781d90646075c184830704a6093c239854100e600dc01a8041007e00ec26e848709d6128c0c281ad024100c60178395072605440a984dd006e11ca016c021000500ae1ca8393062607340ec80ef096600842c4859501c212fc2cf4021872a0e4c1cb8563005e0e3c0ec831f06260734010853904a20ca4154802b003e005407784b30bba16540438487005200b423984dd02a606141a38443088a115c018836a810f03c41ca8393072e158c154802f06520e3c18f8313030e026c2a8829f06a608541b5403186a60a3c043402b805e0e541c983970ac6008429c832903b20c8c18f81d703aa01d423980af090e008c2ba402186460c4c01081f1048d00861ca83930a8e00c4015847303b20c7c18981d5039a02bc0778487096601442b5802108261372018c02f04960e4c1ca802b08e6054c07b83970ac60e3c0ec8313039a007c01880ef09ba12cc1958051068e01ac2238431076d00ae0ec832303ae00aa043c29f0aa10216239808509b901de28a835f00ed02062188447068d0096017839507260c8c18f81d703aa048c10c84dd004a14e203fc39507260e5c2b1831f062607540e6829d02fa15440448355013e166203bc395072614ac2a8809d0b3100f601e8499092202e4244403d807a129405a851e80cf0ea41ed4043805e0e5c1c985290656132a01ec0b7016612aa017c067008600bc0ec839307320c8c18981d7039a00f4008801500e6162c077846f095a01441238542807b00bc1c98399007a127406e800280cf010c017857b07260e6419181d703b200bc03b846f008615dc033858b07260e640178043007a127406e8003002e071a021c393073200f424e83950ac20e5c2af834b069a020201ec02f07260e6419181d903ae07540e881cd008601dc3af846f0906021c234803d00fe15a2043c393072e0e642af8323005e0e542b0808706961dac2a44087864600bc1c9839903ae07340e881d500861d7c24181d900ee11bc2bb807f804203b426b4043872a0e4c1cc856103620b8c1cb855f003e021c2a4804300fe120c15580d480ff010c1ca83930732023a021c02f07320e4c1918319062607640e680b101d612b405a85570086120c03f857b0bae08cc1158468810f0e541c983990ac206c417183970abe0e3c18c831303b207341a582a501ae02c407584ad016a155c16a82d106e209841c184650746021a06bc393072e0e642af83950ac20d2c0d882e301e60e3c3b940d581e6061c055847901a9023e2b081b105c603cc1c7807f0ee5021e213827880870e4c1cc81cd0626010c0ec80eb095a0c7c18c809b0a9a09ac1404043872a0e4c1cc856103620b8c079838f00860e841ea8461070a0354058837107320e4c18c831305aa07ca021c393073203cc1cb855f0782010c24182ab030e02a2021c07f0b2d00be017839507260e642b083970abe01b427d834d0b2d00be1ca8393073215841cb855f00da13ec1a680e3095a00bc2418187055600ec1c781d5039a0264044817d06a60da422983a107aa021c24e80d90085021e07a82e301ad010e1c983970732157c0178483030e0aac1c783950ac201b427d834d01c612b404c808903aa07340be835306d2114c1d0846107ee06ac02181d102ce000c04385a10a920b741c18371032e023a0a5c59f06c6168a090c0f50a79038e021800300f21792047c1a50a4901b60ea81d102d501a61cc876e80af0e4c19e404387260e5c1cc855f005e120c0c382ab00760e542b08057060e0b8c170849d08d2010c01f84e508de052c0348023004214cc20984d680d303d40364057805e015c00c8011002e01a2040c549011e13ea034c323063e075c0ea81210432143a02bc393073200bc241831f062607640e680ef095a038c04d854d029e0a7c1a98393072e0e642af802f0906061c15580f500760e542b0838f00ae01a400f80810a9107ce1608556810302ac17883c1069a02020a7c39907260c8c0ec81d703ea00540f9854300ea14cc237802300a215aa071c393072e0e642af802f0906061c15580f500760e542b0859701520d2c1a683c10a92020627d83a1011e0f5406b849c80ff0e541c983990ac20e5c2af834b069a152404684fa805f075c0ea81d1039a1d7c01d839907260e542b083970abe01fc001802d005e1cf4014801109ae0534256846f030a15942ca8589029e038c07087470b3e036424e407f83b20e541c983990ac20e5c2af838f06320c4c0e6807900f6020c040807f01d6152427d849d095a0b741a581ab0ace035c2d083d7016a0e9c2ab846705a60dc41c142f1830e0da410ac0ab08b2082e21883c680af0c7c191821700d20e641cb8393063207640eb810f0a6614dc296828100f6082c2b285e3069a13d4047808d092611ec0c380ed099a0544042846d00ee01d401d87470006015402b84a7037613b2105c31f07260c8c10b810f072e14dc0eb81d502460532012c32d0049035e0d880d6840b01ec137410f840a0e1c2e9820b0ba901a6087806906960c8c18f82150bc6175c2ef82030a5e000a0e3c5c90b8207540e681c70b2d043e034810f00260c8c18f81d5039a0854178814d0b2a16fc0e385c685e3004c0eb81d5023d)) (q (ReplayFast.packedGroup 6 0xce191831906260b4c163823305a200be0d1807e804301ac010402585be027c012876900ad00860218021005d009616f837100d20e641ca8323063e0c640ea81cd000201cc0128125067601b410d8233007a01140378037010200d40be8089022a00ca01ec00103a2073406081a4806b00ec00f8399072e0e541c78045006e00d401e837301ba136427e84e70aba127c2578151035205fc05a81bd01a503761ca814b0242123423b84bb05b206b406e412187320e54195818509f2120424d81a905560b64090414b87320e5425b832b09c500f61cc803d02a6052c26f832b0969054e1cc83950aaa0cac268414b835e052c24584b908ea0b8c06ec18301b9052e1958185092a11f417180dd8556048201ec399072e0e542a98559099e12a424b84e108fe13dc0a881bd035a06040a9402586e201cc03481d703aa01fc06e8025007a01ac065c725023d01ae1cc8397072a01ac01083730a46149c19584c880d70e5403580cb065613441ba84c281970e5c1ca855906ea147201ec03d05c100960ea81cd010204fc012403d8726032c01e814b0b410b861cb83930ab6008429442df85be0ccc17085d906c610d407b83310e4a1cc42de42e186660b7c0348399072e0e541c981d503a2141c1b185350a6e03bc1ba83c90a32049419d816b045213cc1a881e485bf16d400785d685bb071c0f642d581c2014a169c06907320e541c9833b024a0dfa163c39507260df2041c08306f50aa609b8126854b0e541c98319062607440e6857900050a7615d8268851b17142f481710b9909e607b833084e30b9416a409d813a056a129c2cd00fa09ca128c3630661093e14381ea849701e4355422b850607b210cc0090c0103560c680d4842f01ec13f8270842b0b0c1638324841f08ec1f281ec83eb05d408541f388360ee40534187830e113a0a7c14f07f107c600780070c1d07be0b2815a83cf0d5c197810883b3061c07741c78ea209920ddc5fb001219e20d8c23503f906ae06c804a830f108413240b980f202e20b3c2bd04d103ce11d81ec81a703cc069415381e60e42020c2a7008102ae07a80aa829f10c41ec414d87f60fd20a4c3fb07a504ee1fd83be824710a41e8410f88520ef2086c463082d040e22083ce81ef117421f40ef88760c9a076c433061503ae215830a80af0e6402b40e781e2039a074c0f101d101d607f807481cb03e407740e381f203aa06bc39706dd03561cb836c8173036406640b7848600640fe40b3827e005c08b40af834604aa054c1a3072a0e4c1bf402582f600cc012409f87320e4c1918313067a0cfc0a28246813b10dc1f6409b82ca040a04cc0e10e95023e21483b0811b004c001404f8476013a045c36306ad021e0f6835708120216220844c8107110422f408183b20c4c0e680ee80ff04dc094407787da117420281e8805f0e5c1c9802f0ab60cac269407386320c4c16a807d059d00960128021072a022401283750a1901ae1cc8395005e15541ba851a80a30f2c085404f8816042a01fc1390e8500ce019858f0a1605cc2dd4039805a0e641cb802706ea1304290832f0a2d009e1cc8397072a009a016c397072600bc0a6802d065a14da019c50b02e205d42c8403187be0422016c3970726053426d402b887a0c9a013c55d09aa0cbc2984025872a022428183730a0900861bc837707260e5401384870042009400883970ac6076418981cd06ca000c280808300f2152c075834f038e04fc089803300bd009e01080250022007c026839507260e5c2b1802f071e076418981cd01ea061c15580ab078e0f0c218845508b20ecc001807b00f203ac259807f06a60dac194832b0a721374018803708e6094c0354025872a0e4c0ec8323063e0c4c0ea81cd004a12fc001807b015e03ac0398487096601fc1a98027043614e2013c39507260e5c2b182ab030e03d4010804d005e0e3c0ea81cd0652009c1b584dd08a21164235843107d60f1c05480990a2a04340bc84ef020a05240dd813a804b00841ca839306460c7c00c8217021e14e2011c13f0255008601680210b0a162c1ca8393063e0c64015858680430084012839507260e5c2b1802f03b20c4c0eb81d5039a008c19584dd024600dc01c8473090e03bc259804f00a213bc2a3872303de01da011c021072a0e4c0ec831f03aa008c243803f015d008e1ca8393072e158c1558022807f008401283950726076418981cd006a11cc077859509660384028859f0a8e01e43b440238102007c01f802281030e541c983970ac600bc0ec832303ae075403a81230109008e1ca8393072e158c0c38565005e0e3c2ba80ab006202041e34021804a079c1ca8393072e158c017853904a20ca41548023041e104422283c50aca00842438187015500861c983950042140401783970ac614e419480230aca0944154802503ce083c2078455085a0e3c0ec8313039a023404580ef0b2a152c25184b301ca0b7c1854021804600bc1ca8393072e158c29c83290aca178c12882a9004a079c1078411088a0f140108183069e02ac2a5828d090d00b603d802c80470e541c9853903b20c8c18f81d703aa007c03a8473004602bc24340738ade15dc1ca8393063e0c642b9802b850209dc2a5402587260e5419181d703b200ac03a802508e500ae1c98395005e0e5c2b1802b065214e419584dd006e) (q (ReplayFast.packedGroup 6 0x52c370409b82ee03bc1f280f30135015e0bb80570d221a3c2c9800b0c4204dc08b82570d0d04ce03d868c822f04a4093819302721ca43a08034813701e4183405780ae05dc04d80a3022e0bc403d86f881370b4c02b8177022e026c005808f027601ec3338643047603e607080f90551045e03d8718814701ec38b407180f21aca02bc1770146015c073811703a2108c0a6800b0e52064c0388128822f01e43544071826e18e202bc0a3013601c4210817b04ea00040998141026a04ac08b81bf00ad028e14480a301ce092c0e882bd083a1d541e682350476198406fc145000204ac032819301bd039e144816f03ae06a4206842304f6029610f82688147028c0e8842103b205b40e640a3851205dc18f81d902da02940e683e5021e108413d80a704d208e415d821f01461cd40e280e6839b0fcc0af80c183260302052c289047603cc0d687550812001c16b83bb07e202940ad82a702c607320ecc001027d07461448166827701e403d86b08137059400083dd07e6026c39440a3851200ac39c843503b204ec20f8437014609a4118827b05e60b5c10482070ecd05de00781d102ee0aae03d867c82ef003c0e882d904060aac004800d00f618bc03f819302ee08d411d831682ef16bc17081e90dda10241f8815f02de05dc35f42ab801e0c920e8c2ab001a003c1938277065219fc10182bd060a10e420d8419086e10040e8432982f6106c21b8329040608c2194c631035a0aa411d814503c90c9e34086f101970af410180ca864b01ec37542ab801e0aac19182030566071c03c807b0d3d0c8e03c86a0863f01e435b4319828a0aa218bc65b0c1218bc0a28732860b09dc01c41a9873e06a2071c30501c508ae11a822a862701e4356430b84ee05ea184c203038f0a2413b81c704610c1e35482d30ca50bde0b7819d87c60fcc0ce412d8d760b4c32c41158c360b4c313409b82b6064c0b68129022a04b408c809a85e300f43a082b085d701ec38242e3817e048c1f942e186c60a3c0b9808685bf0a3c0b980b485b301ec374404b85d6012a169c00100450ac608d82b084af000412b81410317045c0c58112831304e40c442c787160cfa159c001097e19c2158c16f02110aae00084bf0d4505de0008257028205dc08b40cb85121d4c11840238196008a152c07b0db10a3614482bd0ea90186000806084f70a240f64265828a049a0d6c289035a05ea030c06f0e6601840e180e284630a240f541b7846201aa0c1c2fd04e100b60ff8283005901c603881828127036404940d1862e0bb403940bd81a202f20c1c001030605aa038c1b7036604a2024c22f00e2012206dc23101b6012a12bc001026a050406a8117025606fc034425187160df2119c33d066a0df2116c30f071a05561b0809f06b503960e180e4812303f407d809080eb055403a40b3828202ca0f2c08103c908a60c9807e844b0af4112421d823609420acc59d024a056405442158772029201ec1650079083609c82a883cb079403f82a9032604e400786570e8605bc32541e5801e19520edc2bb066610e20ebc02b02de0e7c39a8043021504ce07e80fb012d0496099812481ab04bc09e8126816703542d64023804602ca044c2b10111075615b828304e507460f4821d03c90736055827b084a0f020dcc38b070103d611a839c81e30a5c13940a381ea03c414480a2836b002c007822c835f0c0c0714199828a04aa0a7c1fb04ae07f2050c0e10141039e0dc8199029e039a0d6c39b083506a60a6819c834b0e2c19e419d8216057c021c1390085063e00a81fc8313064c3b84185851205bc3a64183831e062408a4181857e09a20bec2b3055a07ea0bdc28904c905e606c80c682b306340344157803607f209fc141022d047e17e830104e5008e09f8017023e008a09ac135036a054e0a08126826b04d409441518282044a0a5c141015d04c612081fc824b06740944121826e012206ac01b01a9047e0898127037e062c06940d58226062c09581bf01aa04aa088c30301c903fe17f80e481f304e402940dd8382039206bc1330251035609380d382ae06d403440cb81fe03e409f805e818b0a243aa40c1828204aa05ac0a703da04ec20640a987160d6a04fc18d01ad02261ac80d48103050415440738096011c0ac807480db025404981910eb50086010821480d7008419240698042076a02bc021024e044c08b81310316076a021c193025500f60b7815a80730af413340378e720fc40ad403381b201e404a402d803607ea013c01507f9009603d875c8043009c11481d703aa009404f8057046a0084191831903a20734119807f005a16a4106856d0446005419980030b720a9406282c6805b009c1148032804f008401281d703aa1c9408f802703fe00b40348399072e0e5419d82d3024a00dc01c8375065a0ca426340338e4a015c11a82230666003c2de85db075600ca01ac11b020d009e0ff8397072a009c196832909b100860108025880616c2010c04300fe009401e82c700d6008401a406b83ae07540654043804a00f416381d1039a06940128393072e01a41ae81d5039a05e408884be807b027c397831906260b3c05482d0806f04dc01ac5b9001615f2012c025006a179c01280350b7217a41b1839703ae07540e687250b8a0a3408f817b023612f201ac03307561c942de800f0b49) (ReplayFast.packedGroup 6 0x43c091842107e2099c0ad815f0d6a069c0b180e10142010405d40b7814e012403c82bd0ce61a6c058c2f10d69008e0588193032e008c38040a780921b640a1804900ae1c3c08986f9014e04e400582a90c85029e00b80f70092000401a83e3011e04cc09d816f01c202dc05340658326008a00bc065002e014a032c04900ae019436b40178092015c032868b00e2012402b80170dee040e178871281ef01c402980490cd6044c32f865901b70bc4327405380920bac024870902a60124029813900160aa431e405380921a2403c86ad02a6051c33180e101b608d4029800b075e18f408182bd045203d206dc0490626012402b8703000207f414181f903fe054c0b3841b01ee044c06d86f50e16087403840db8092015c381800103f207f415781530262002c003863d0c22084406d806a82a7012436441478092015c03287028287012417540a38e7e07ba038c0490e0e0124038804900f61c5c02b8711003219a400080a3032602c40cb82bd0e3a1a3c07080730e36008e098838b004606e2051c0490146012403882bd0092015c388868f0226006437d866901ea048c17b870682170b940be810a828309dc0a3405d859a017209fc3330381006600c814281f7035407d410b8036042a074c1bd01d103f6007818481bf005406f409f813e03f2089c00101a704fc0a081530226062c069812a8387022c134411184b20d0a074c2f901d1033e328865d0c9a02ac32f406f852e07da02fc01100de017a022c0d9008901760d180af0006033c02e81c30221038e18780e282ff093416d81c6813f0c4418e829a811302a42ce808902fe027a0acc33302b10276199823b02b1021e143808703da0b741a7809c83b3003c040818482af080c0ab41d3863a1d92039c17300e5074614b827304de053e0fe814f05fa0b940be806a839f0d8c13c8434839b0ccc160845a81bb032406e80cc80b3036402c41bf8eb2199a069c1bf01a5071e15181dd0ecd071614a827283830aec22d4185801200342f7408381061ce20c1c2bb0309055e24781e88217055c0a782fd00d5029e08584c5014d05ae137818304e5056615d839c828f08ec16e41298796041a048c091025103f604881468183024406040b3812202ca061c091018503ee048815881a70244069402181220082035c09100d501a60488068812f01e415c40918122074c0e7816a81230c8407d831b01fa025c140807b012106c60a280ae8117107c39c40858116021439c4195847607a20bfc2b504dd05a62248727086e0a1c0b881e7049d050e03280028253050c09440e3862a0b3a039c28b00c70704053405f80be038c0314059808e096c02c8072828f0b9415682fb00d504f60c8816a819708ec14640ab827a032c055800d001e020431840ab827a02ac00786c0827b04f4024875d027a012400180150012003c0068601022a17ba09ec13d001e0034040862c827b003c00686bd022a18b2094c13d00d104760b78126804706c41bf4017802e008a055c009001e0a240b7812907c60fcc085810902be056c0a3819502fe04741f483e704161d8c0b4830b038e106c10080aa83830ee420d8268836f002430641af801e1a0a0bdc00d0c3d02ae055821482530f94210823103c205ea093c127025106a603f82a9032604e439d41898012182a0c3c00f0ce9052e0b9828b02ce03840f9409b81de10840b382bd013504b619986ee81eb038405f40db826e036a04dc28301ea07f2030c2770871012602b80610092003c33d4049801e018433b800f009201841594049801e026c030800d001204b41828421030e00040ce81710bf6187c2c68683026e037c0a58048830f187c0408674825b0184155409b801e1a04030c07b001e018404d812d02de0034317803f855200fc03f4135801a18ba096c00f00c21b32024c04901b601aa04dc12d00c2003c35f406580ca026a096c12d001e01842d780b2825b018402b800f0dc5030611781b680c3061c13b800f0312030402b800d001204d405883050842018417b86cb0136195a030c0b100ae1ae435e86550d82189c300812d00c21b120c4c00d030e09dc00780c1026a0af40708305089610840c9818905ee01fc3144189832601fc3134135826a00240c38277001e0304000832300f21a5c34c85ff025a1a9406f82f7084206a41334135830e003c06080570d7a1b2c09a830508420bda0c3c00f01821b0c00686330da2045603f81890551030600780c1001a041408a82d303c903060c38277035e0af407080c1089506c617482d0835f003403c800f0102188a0d4c59b056e0aec06186a6830f003c2d9800d04ae18ca0bbc2e302bd052e14c822c82630a6409840c3871608cc1be8241047e0e2403540b7850606c40294061816e090c14c806080cb00040cc81450486030c032413580f21a72093c127007f064c01f412d851605cc0c3808a81bf0a4c10981fa813700041218199016e051403281c1035d015e06f809b00ae19da06fc12d0136015c06f412d8136015c36886c906121b3a04dc09b00ae003c344409b8136003c02b82ea8137003c144805700f21ab415e8269018a107411a823b079a026a06fc07b0d99026e06f866280af05dc02b809b0549045e0d0812a8137015c0bb867902ee015c073809b057a031411d812c8137015c0bb869b0512039c04d83330d76)))) (q (q (ReplayFast.packedGroup 6 0x11402a80a480e70014039800700a6001400786128143023400886e8810b002c324407d80920ae2037c687002219e2027c00f001a189a002c0190009006e370800d0c6d00560d78692800b001405e807b0572005200bc6bb001618e200ac00500f6036c00a875d0049005600a8077002206a436f401580ee003c00481d90c0206a430540058036001400a80a8800b006c03d8085003601ec0278017014202cc002833300de075c05a406f80f6013c00280a103ae02da016c6e1000e186200bc07b052e081413e80f101b20b2403e802d002e011c12f806e805b0a5c102827d01810016016860f000a18e206dc0db001e002430140db81ee1b22012c1f100490316007865e8187061c34340a18142188400285fc816f002400685f2816b1844002863c816702cc30c800d0bed02ce00280090c9100b6004800d03b217c200dc01b016609840dd8015005902ce1308007001e17f409982b8805b0aac001402783121b7a012c2190d75006e130801b004e009417586c9000e0422013c01b001e002401280270c0500960b7803f004e01da00dc01b004a02cc37a4025801e009435c401b803602cc35d807b057207c200dc00d001e02d400d81510102046431b86330c620ccc06f8173005902d6004800f004e1802054c07b03a101fe03c807e812701e4049407781fa01da052c07902f1027e135809e80fb01ac03e82c504da0bbc06e408d80220234039c0010db20ae4039408d80221b6404686e304060c6432d823b032a101c154802f075a04e404d82d50cf9010e070804280bf01ec396403580f200d2008c011001e017c18c807680bf029400880a90016003c05a8145033202bc0d0805e816b18840cc816f0562064c3a240a9801e02c408a868e814b0044007800b063218f2051c1a30135025e005800f0c410046008809b00f2004404d807f012e002c007861c812f025c005800f002202a404d40978022026c03f80a3012e002c0078011014a026a054c02f006a190a052c0af047604e407a40978016003c008809b012e00bc3204097801e01fc04b40a38022028c04d407f834602bc05c807f02f1028e005800f005e18f203fc2cb01c90176141814080970a1c0a0403580ba094a008c0010022003c06d866880230044003800f0c2a18442fe82f10c2d00460088035001e002c025807f0476028c070816f016a0a0c13780b70e360bc438f40a38476028c3478693023602241418295052204a4035813901230e2c08882c680ff08ec0b8808f007e1882025c00f0572012a01ac011006a08ec007800b0c7a01fc14180f3080e0eb407c868880ff08ec137868901c2010c05b870a80870a3c0ba80b4806b003c15c87028023003c0088667002202a401a8007001617ac08a85f8806b02a40088035001e160c2c082bd0cd2046c03f80910e6e010c2bf407f8236003c005861d014a19b403f80c3032619ac1f687288153004400786628123116c1ce84350872092411c843705b605fc0f582850ecd00d6008800f05721992008c007001e004430980110069023e07082de806b002c0078643057206fc38b820d006a0f8c04782d50d190046008800b001e08ec15e80c50eaa1d5c1418693015216740c68621024a03ec0488116820708ec06240118206001c007810900220ae408a85fc8023002c008410985721842083c091022e01a2081c00f0095036e33580db0cc503de003861080a305bc028408782e2021a07ac62102de0a240284097812e01da055c6d7015619ea06fc6df001a18d204ac27504c60252058c00f00161912025c71100961c0a052c28702d205c405280b081a7083c077408b8666022a04dc09b01a61a6c040800b0c49034e04080bb801a010204dc09b0175030e393843707160424083816d027216741158342810b0a5c078816b04de053c13880150109026e06980c301361aca069c00f01871a6c34c800d0c4600fc0b7867080430cd412c802106f9008e0008022817b0a5c0008088814b106c05240bb8d2e003c354409b81361ab205bc38b01520ad40aa40b187960422053c19702b90216188808480eb097403a4095817a0252051c2c3042d013e0788297009e09ba050c00d001217b2046c00f0269021618782fb043607da03bc0770016001430240778c56001c2fa4073801e0024304402d839e00b40424071850e03ca032c001023d013e00d810a8083004402086288027004c0694041801e18f4008c04100ca004400786470c720bc4310401180ca0104315862701fa016400a80110c5a186c30f820302de049c19b804f027204ac0c9834102be08d403b406580020194000862b000e02342fa4065811a076202cc0010005014e00082b8808318c40078644804702241c581a5052208cc1a48020802f016425f400180f601c402980490082044c02b86f700021aec053801701ee01e434386a901c20af403986ff004603d41e683ef0e521bf2020c04900ae010436b804b82061a2a020c0a7009601e400b80f700920194020809b816219ca020c11b002e03dc02482bd00821a4c34881710145019636f867902961a6a025c079000204c4053804900ca19e4339809b06661a5400385fd0016037c31080c3018204dc02582d080cb005c07b80b70002029c024816f00821a6c04d80e1066605dc03286e0808305bc02482f105620f8c1f080070016) (ReplayFast.packedGroup 6 0x5600e801700e20fc4053800700290096001807680470014025864e803b003c00b401b802e003c0028026802b004c00b8011002a1862002c017000e003c00980050096006c331800100ad006e0b78037020200c2002c01300ee041400280590632007200bc00d009601dc18c800c802b012c00a804b00dd0056009800d00921a54390802b029a00f438640138026005c00d86f9002e006c0078014802f005c01280230d2e0af401a8082804b005c007802e804700cc011401f82c2011200dc01b000a008a00dc01b003e009200dc0410002006a020c04100be183a020c0090082006c02f800f0c0100060008084808b000404a402f806600bc3544043809219ba01dc04d001900ce0298024802f000c00b402f8dee01a400d80cb0d0d00a6144808080471af400786f6800700bc001809300460bb402e40238006024c011803301b201e409b80450552016c14080e30191008e019800301b2008c04980d100f200a2011c003012600cc06c80790e5a008c014c0470501008e18682e501b9000e019807900861cb4001804f015a01fc011803b0051010e09b804503560aa41328074806704dc019827d04fe001406c8079008601ac16481c5013e09ca01dc12f0075010e022825d035500ce0198042808f0c5418782cf01b900a606c80790172029417f82cf062a0b941738093008e00a403640338066024c0c884bf01ca0ffc0d98054809f01e402280290005010e072807901b200cc0e481b30085002e005804e810b002c06940838016070a03ec00b010501ee0058224806f002c01b4073801610e2038c00b0e710196005822680c7002c39a402b801600aa021c0cd01fe031a018c00b006101060058040807f002c07740218016075a00dc0c50019002e00580090026002c00386bb0036002c00f80da801700fc00d833300160034010800f0e1900fe010801300160ccc006800f0e01002e010814500160aa419980430da9002e0a2801300420ccc00d86c70552002a010c03f00220084008800d00970004396403f802600fc02980630136019403d872d00e21a1c37b86f50cbe08ec04786ff0112012c1418139013203ca038c07b0e5a01be007800c80cb01940098069001901960098065001e1be2032c01300ca01a61328137002d0196009806301360af402980cf001e030c08186f680c700bc0098016807f004c01240218036180a00cc01b00320044010800d028a02bc04d806301420af401f4063802200340cc8265026e064c3a480de80430984010401986e2006200dc01b00c60ccc00cc011001a00641328061026e02da031c06300360086008800d04ca04dc0108011001a023402f807680c7006c008800d04ca05140cc8137015e064c04d82bd0e9e037c01fc145015e0994130838b058e0d0c19c8235048a09443aa82d105060c540aa401b807e0ccc007800d04ca04dc00d403f86661a540b7803f0035002e005863a80c31b5c008871480bb04dc0d540578e0601460298610809f08ec1ce40418476088c0ef804080970e2c048834303a6091c1808154809300440064043801618fa01dc19f00d1009e002868a804302c405e401b810a006a00bc04f002d005600986be801b005432c800d03ca186a00ac0150042009c03986e2804f009c00980210d7a1aec02482b90049009e01d8021004e1b2c36b800d0c5a00bc055402780a601dc01d805300fe026c15e80db008600fc0b880268087049406a8107039603ec0dd828301c205bc03140278dbe01f4013403b8042010c19982bb00760184372403b8042010c19980ef0842056411a803b053a01dc141818e807700ec0108043066603bc210813f02b208dc11e81db053a078c16d82a10b56169c3b640438dce1b8402482b9015101062478194806b0a2433a40238336035a010c0150026008401180a10d7d008e010801300461b0c35d8041006a02ca020c04b0d8900d609280d5020e072c02e80fa804700d40118040806b008401186d30086040c33b40238476014402b800d006a00fc0b7802280af1b7404386de80a308ec01080130086040c3aa82830b3a05b411d819d07ca10540ca822103be01ba021c2b7057a028c0dc404180420a1c0388409081a107c1cf8167013602bc09c81f50ced00d631980870c69008e34180870d01008600a823b0082008401a81590045010636c812d02ae1ba201ac09d0de5008e13b81ad0d09008604e86e0802b005400286d700261af4365800504c200343168137023a022a00ac0bb000a004c00a838b00ae010435d823b0d92008c04481d300420a0c163803500dd010605d8015000a008c032824704aa096c0068121008100d609c8050802b02ec02180150dbe00d411d809b011e19e200ac043002602ec01a809b016a08ec00a80df011e05ea00ac137007e04740b88014816b08ec362808f0ce9010e05d80b5002608ec35c86d3008619da05dc0f101ee004c07880f501f202ec09b811d06661a1207cc3330d8d03d607a80f081ef0ccc37040f586661b52078c07b01a5022e33e80050cf5020604581808027004c04040d38476034c0ea839c8103020403b40a782ca029a072c093027a00ca030c0610dad0306007800b0c8102f636d800d0c6102de006862c815702ac34e40b5806a026a042c00f010902ce02786ba815306dc370409f813e0a7c18180c880ab)) (q (ReplayFast.packedGroup 3 0x1400940038002004c00e8003000b1c14010868c8007000c004801b0135000e04d800d000a00540018096800b0074006802300260034008801d0e1a0aec0058007000a198a006c01d0d36003400d8008801b000400e80130d921b6400681b103321b840c981830cf1008e00380568037014c0124017803a032c34a401581ce004a007c05300130054007800d0096002430340158dae0054357800301810056000870f002601842e885cf0dae00fc0e681db02b2108416d824902ce0a8417a80eb021a06d2002c04b0c2100060008005002e003c3484001802e003c00080050d11000600d801d0002005404d80230049) (q (ReplayFast.packedGroup 2 0x65c076806300fa02fc033816f01d1001e009801100020014001801d0012001c0164009801e004c008800100060074004804b002e010a004c001000a000c003c2bf032e00ac01f807302920534210815d003e09a2002c0010006007400980050022001c3868051001200a43444005803a1b22000c001003a) (ReplayFast.packedGroup 1 0x3a004c00385ab0b4e0014000803f0842105401581490076000c00c82bd00f601940b380390dc2092416d82f50542)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12944 : (runProg 5 (evenMask 217) (s12944,get4 s12944 0) p12944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h57 h69 h74 h75 h85 h89 h114 h117 h118 h119
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s12944 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z1820,Z3632,(R Z6793 u82 82)⟩,⟨(R u74 Z488 74),(R (R Z2183 u98 98) u122 122),Z5052,(R (R (R Z7317 u75 75) u82 82) u122 122)⟩,⟨(R u2 Z897 2),(R u112 Z2432 112),Z5652,(R Z7596 u98 98)⟩,⟨(R u32 Z1425 32),(R (R Z3157 u117 117) u121 121),(R Z6129 u98 98),(R u32 Z1425 32)⟩⟩,⟨⟨Z158,(R u37 (R (R Z1893 u5 5) u33 33) 37),Z3704,(R (R Z6922 u75 75) u98 98)⟩,⟨(R (R Z533 u3 3) u9 9),(R u48 Z2243 48),Z5191,(R (R Z7405 u82 82) u116 116)⟩,⟨(R Z1040 u116 116),(R u112 Z2483 112),Z5747,(R (R Z7767 u98 98) u122 122)⟩,⟨(R u85 Z1507 85),Z3331,(R Z6340 u122 122),(R u85 Z1507 85)⟩⟩,⟨⟨Z289,(R u119 Z2020 119),Z3823,(R Z6992 u98 98)⟩,⟨Z650,(R u37 Z2315 37),Z5363,(R (R Z7495 u82 82) u116 116)⟩,⟨(R u119 (R u85 Z1187 85) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5816,(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u96 Z1601 96),Z3433,(R Z6440 u122 122),(R u96 Z1601 96)⟩⟩,⟨⟨(R Z348 u69 69),Z2083,Z3874,(R Z7104 u122 122)⟩,⟨Z735,(R u48 Z2362 48),Z5500,(R (R Z7530 u82 82) u98 98)⟩,⟨Z1307,(R (R Z3051 u115 115) u121 121),Z5871,Z1307⟩,⟨(R u2 Z1727 2),Z3503,(R Z6644 u122 122),(R u2 Z1727 2)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z1826,Z3647,(R Z6799 u82 82)⟩,⟨(R u74 Z495 74),Z2204,Z5072,(R (R (R Z7343 u75 75) u89 89) u98 98)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u48 Z2465 48),Z5692,(R (R (R Z7694 u89 89) u98 98) u122 122)⟩,⟨(R u96 Z1440 96),(R u118 Z3192 118),(R Z6148 u116 116),(R u96 Z1440 96)⟩⟩,⟨⟨Z172,Z1924,Z3756,(R (R Z6948 u82 82) u89 89)⟩,⟨(R Z588 u10 10),(R u48 Z2259 48),Z5304,(R Z7413 u98 98)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2645,Z5751,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1530 32),Z3339,(R (R Z6362 u82 82) u98 98),(R u32 Z1530 32)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u48 Z2032 48),Z3852,(R Z7000 u98 98)⟩,⟨(R Z666 u69 69),Z2334,Z5371,(R (R (R Z7512 u82 82) u89 89) u98 98)⟩,⟨(R u32 Z1210 32),(R u119 (R u118 Z2869 118) 119),Z5849,(R u32 Z1210 32)⟩,⟨(R u96 Z1643 96),Z3439,(R (R Z6524 u89 89) u122 122),(R u96 Z1643 96)⟩⟩,⟨⟨Z377,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3879,(R (R Z7131 u98 98) u116 116)⟩,⟨Z749,(R u112 Z2377 112),Z5507,(R (R Z7546 u82 82) u116 116)⟩,⟨(R Z1333 u10 10),Z3075,Z5956,(R Z1333 u10 10)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3514,Z6712,(R (R (R Z1788 u3 3) u33 33) u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1851,Z3656,(R (R Z6829 u89 89) u98 98)⟩,⟨(R u74 (R Z506 u66 66) 74),Z2218,Z5147,(R (R (R Z7359 u75 75) u98 98) u122 122)⟩,⟨Z979,(R u112 Z2474 112),Z5704,(R (R Z7735 u98 98) u116 116)⟩,⟨(R u96 Z1451 96),(R u48 (R u32 Z3280 32) 48),(R (R Z6252 u75 75) u89 89),(R u96 Z1451 96)⟩⟩,⟨⟨Z177,(R u118 Z1970 118),Z3763,(R (R Z6953 u82 82) u116 116)⟩,⟨Z618,(R u112 Z2274 112),Z5311,(R Z7446 u98 98)⟩,⟨(R u118 (R u85 Z1125 85) 118),(R (R Z2652 u50 50) u51 51),Z5784,(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u32 Z1535 32),Z3388,(R (R Z6380 u82 82) u116 116),(R u32 Z1535 32)⟩⟩,⟨⟨Z309,(R u48 Z2047 48),Z3858,Z7069⟩,⟨Z671,(R Z2343 u101 101),Z5410,(R (R (R Z7519 u82 82) u89 89) u122 122)⟩,⟨(R u32 Z1219 32),Z2965,Z5862,(R u32 Z1219 32)⟩,⟨(R u96 Z1651 96),Z3447,(R Z6535 u98 98),(R u96 Z1651 96)⟩⟩,⟨⟨Z392,(R (R Z2134 u97 97) u121 121),Z4902,(R (R Z7293 u75 75) u82 82)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2402 48),Z5597,(R (R (R Z7554 u82 82) u116 116) u122 122)⟩,⟨Z1375,Z3105,Z5996,Z1375⟩,⟨Z1798,Z3559,Z6718,Z1798⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1869 u116 116),Z3697,(R Z6847 u98 98)⟩,⟨Z518,Z2232,Z5186,(R (R Z7400 u82 82) u89 89)⟩,⟨Z989,(R u112 Z2479 112),Z5714,(R (R Z7751 u98 98) u122 122)⟩,⟨(R Z1490 u21 21),(R u112 (R u96 Z3310 96) 112),(R Z6288 u75 75),(R Z1490 u21 21)⟩⟩,⟨⟨Z187,(R u37 Z1988 37),Z3771,(R Z6961 u98 98)⟩,⟨Z634,Z2311,Z5347,(R (R Z7490 u82 82) u89 89)⟩,⟨Z1148,(R u118 Z2775 118),Z5788,Z1148⟩,⟨(R u32 Z1575 32),Z3424,(R Z6400 u82 82),(R u32 Z1575 32)⟩⟩,⟨⟨Z333,(R u112 Z2064 112),Z3863,(R (R Z7085 u82 82) u98 98)⟩,⟨(R u74 Z702 74),(R u48 Z2352 48),Z5415,(R (R Z7524 u82 82) u98 98)⟩,⟨(R u96 Z1241 96),Z3035,Z5866,(R u96 Z1241 96)⟩,⟨(R u96 Z1657 96),Z3465,(R Z6564 u98 98),(R u96 Z1657 96)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z2159 u10 10),Z5001,(R (R (R Z7310 u75 75) u82 82) u98 98)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2411 48),Z5648,(R Z7590 u98 98)⟩,⟨(R (R Z1407 u75 75) u89 89),Z3121,(R Z6080 u116 116),(R (R Z1407 u75 75) u89 89)⟩,⟨(R (R Z1814 u97 97) u115 115),Z3595,(R Z6732 u75 75),(R (R Z1814 u97 97) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),Z1821,Z3639,(R (R Z6795 u82 82) u89 89)⟩,⟨(R u74 Z489 74),Z2189,Z5053,(R (R Z7318 u75 75) u82 82)⟩,⟨(R (R Z905 u17 17) u50 50),(R u112 Z2434 112),Z5658,(R (R Z7688 u89 89) u98 98)⟩,⟨(R u32 Z1426 32),Z3181,(R Z6131 u98 98),(R u32 Z1426 32)⟩⟩,⟨⟨Z159,(R u37 (R (R Z1894 u5 5) u33 33) 37),Z3706,(R Z6932 u82 82)⟩,⟨(R (R Z534 u3 3) u9 9),(R u48 Z2253 48),Z5192,(R (R Z7408 u82 82) u122 122)⟩,⟨(R (R Z1041 u82 82) u116 116),(R u112 Z2484 112),Z5748,(R (R Z1041 u82 82) u116 116)⟩,⟨(R u85 Z1512 85),Z3333,Z6344,(R u85 Z1512 85)⟩⟩,⟨⟨Z293,(R u119 Z2022 119),Z3829,(R Z6994 u98 98)⟩,⟨Z656,Z2327,Z5368,(R (R Z7498 u82 82) u122 122)⟩,⟨(R u119 (R u85 Z1189 85) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5834,(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u96 Z1606 96),Z3434,Z6444,(R u96 Z1606 96)⟩⟩,⟨⟨(R Z349 u69 69),Z2084,Z3875,(R (R Z7118 u89 89) u98 98)⟩,⟨Z741,(R u48 Z2364 48),Z5504,(R Z7532 u82 82)⟩,⟨Z1309,Z3054,Z5872,Z1309⟩,⟨(R u2 Z1730 2),Z3505,(R (R Z6664 u116 116) u122 122),(R u2 Z1730 2)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z1828,Z3649,(R Z6804 u82 82)⟩,⟨(R u74 Z497 74),Z2205,Z5083,(R (R Z7353 u75 75) u98 98)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u48 Z2471 48),Z5697,(R (R Z7695 u89 89) u98 98)⟩,⟨(R u96 Z1444 96),(R u119 Z3248 119),(R Z6160 u122 122),(R u96 Z1444 96)⟩⟩,⟨⟨Z174,(R u37 Z1931 37),Z3759,(R (R Z6949 u82 82) u98 98)⟩,⟨(R Z591 u10 10),(R u48 Z2261 48),Z5306,(R Z7420 u122 122)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z2646,Z5760,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1532 32),Z3384,(R (R Z6363 u82 82) u98 98),(R u32 Z1532 32)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u48 Z2038 48),Z3854,(R (R Z7054 u75 75) u82 82)⟩,⟨(R Z668 u69 69),Z2337,Z5372,(R (R Z7513 u82 82) u89 89)⟩,⟨(R u32 Z1215 32),Z2958,Z5852,(R u32 Z1215 32)⟩,⟨(R u96 Z1644 96),Z3443,(R Z6528 u89 89),(R u96 Z1644 96)⟩⟩,⟨⟨Z378,Z2110,Z3881,(R (R Z7134 u98 98) u122 122)⟩,⟨(R Z773 u75 75),(R u112 Z2378 112),Z5508,(R (R Z7549 u82 82) u122 122)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z3077,Z5960,(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3536,Z6713,(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1853,Z3665,(R Z6841 u98 98)⟩,⟨(R u74 (R Z507 u66 66) 74),Z2223,Z5156,(R (R Z7360 u75 75) u98 98)⟩,⟨(R (R Z985 u81 81) u115 115),(R u112 Z2475 112),Z5706,(R (R Z7738 u98 98) u122 122)⟩,⟨Z1466,(R u112 (R u96 Z3300 96) 112),(R (R Z6254 u75 75) u98 98),Z1466⟩⟩,⟨⟨Z184,(R (R Z1972 u98 98) u101 101),Z3764,(R (R Z6956 u82 82) u122 122)⟩,⟨Z621,(R u112 Z2279 112),Z5312,(R (R Z7447 u98 98) u116 116)⟩,⟨(R u85 Z1129 85),(R u49 (R u37 Z2698 37) 49),Z5785,(R u85 Z1129 85)⟩,⟨(R u96 Z1546 96),Z3394,(R (R Z6390 u82 82) u122 122),(R u96 Z1546 96)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u48 Z2050 48),Z3859,(R Z7072 u98 98)⟩,⟨(R Z692 u10 10),Z2344,Z5411,(R (R Z7520 u82 82) u89 89)⟩,⟨(R u32 Z1221 32),Z2999,Z5863,(R u32 Z1221 32)⟩,⟨(R u96 Z1653 96),Z3449,(R Z6536 u98 98),(R u96 Z1653 96)⟩⟩,⟨⟨Z403,(R (R Z2135 u97 97) u121 121),Z4903,(R (R Z7297 u75 75) u98 98)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2403 48),Z5614,(R (R Z7565 u82 82) u122 122)⟩,⟨Z1376,Z3108,Z6004,Z1376⟩,⟨Z1800,Z3560,(R Z6720 u89 89),Z1800⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1870 u98 98) u116 116),Z3699,(R Z6887 u82 82)⟩,⟨Z519,(R Z2237 u75 75),Z5188,(R (R Z7401 u82 82) u98 98)⟩,⟨Z993,(R u112 Z2480 112),Z5743,(R (R Z7757 u98 98) u116 116)⟩,⟨(R u85 Z1500 85),Z3320,(R Z6294 u82 82),(R u85 Z1500 85)⟩⟩,⟨⟨Z247,(R u37 Z1990 37),Z3773,Z6970⟩,⟨(R (R Z640 u5 5) u9 9),(R u37 Z2312 37),Z5350,(R (R Z7491 u82 82) u98 98)⟩,⟨(R Z1169 u21 21),(R u118 (R Z2784 u117 117) 118),Z5801,(R Z1169 u21 21)⟩,⟨(R u32 Z1580 32),Z3427,(R Z6408 u89 89),(R u32 Z1580 32)⟩⟩,⟨⟨Z334,(R u112 Z2065 112),Z3866,(R Z7088 u82 82)⟩,⟨(R u74 Z715 74),(R u48 Z2359 48),Z5416,(R (R (R Z7525 u82 82) u98 98) u116 116)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z3046 u115 115) u121 121),Z5867,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u96 Z1658 96),Z3467,(R Z6568 u98 98),(R u96 Z1658 96)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z2162 u10 10),Z5020,(R (R Z7311 u75 75) u82 82)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2428 112),Z5649,(R (R Z7591 u98 98) u116 116)⟩,⟨(R Z1408 u89 89),(R Z3131 u57 57),(R Z6092 u122 122),(R Z1408 u89 89)⟩,⟨(R (R Z1815 u97 97) u115 115),Z3613,(R (R Z6765 u75 75) u82 82),(R (R Z1815 u97 97) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z1822,Z3644,(R (R Z6796 u82 82) u98 98)⟩,⟨(R u74 Z491 74),Z2191,Z5055,(R (R Z7319 u75 75) u82 82)⟩,⟨Z936,(R u112 Z2436 112),Z5661,(R (R Z7690 u89 89) u98 98)⟩,⟨(R u32 Z1431 32),(R Z3182 u54 54),(R Z6132 u98 98),(R u32 Z1431 32)⟩⟩,⟨⟨Z160,(R u37 (R (R Z1896 u5 5) u33 33) 37),Z3708,(R Z6936 u98 98)⟩,⟨(R (R Z536 u3 3) u9 9),(R u48 Z2254 48),Z5267,(R Z7409 u82 82)⟩,⟨(R u85 Z1070 85),(R u112 Z2487 112),Z5749,(R u85 Z1070 85)⟩,⟨(R Z1515 u89 89),Z3335,(R Z6352 u82 82),(R Z1515 u89 89)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),(R u119 Z2023 119),Z3830,(R (R Z6995 u98 98) u116 116)⟩,⟨Z663,Z2328,Z5369,(R Z7499 u82 82)⟩,⟨(R u119 (R u85 Z1190 85) 119),(R (R Z2864 u54 54) u55 55),Z5836,(R u119 (R u85 Z1190 85) 119)⟩,⟨(R u32 Z1635 32),Z3436,Z6448,(R u32 Z1635 32)⟩⟩,⟨⟨(R Z352 u69 69),(R (R (R Z2107 u9 9) u33 33) u57 57),Z3876,(R Z7128 u98 98)⟩,⟨Z742,(R u112 Z2375 112),Z5505,(R (R Z7536 u82 82) u122 122)⟩,⟨Z1316,Z3055,(R Z5930 u116 116),Z1316⟩,⟨(R (R Z1733 u33 33) u50 50),Z3506,(R Z6668 u116 116),(R (R Z1733 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z1834,Z3651,(R Z6805 u82 82)⟩,⟨(R u74 Z501 74),Z2206,Z5086,(R (R Z7355 u75 75) u98 98)⟩,⟨Z967,(R u112 Z2472 112),Z5700,(R (R Z7696 u89 89) u98 98)⟩,⟨(R u96 Z1446 96),(R u119 Z3254 119),(R (R Z6238 u75 75) u82 82),(R u96 Z1446 96)⟩⟩,⟨⟨Z175,(R Z1950 u54 54),Z3760,(R Z6950 u82 82)⟩,⟨(R u74 Z605 74),(R u112 Z2269 112),Z5309,(R (R Z7434 u89 89) u98 98)⟩,⟨Z1095,Z2647,Z5773,Z1095⟩,⟨(R u32 Z1533 32),Z3385,(R (R Z6364 u82 82) u98 98),(R u32 Z1533 32)⟩⟩,⟨⟨Z300,(R u48 Z2041 48),Z3855,(R Z7055 u75 75)⟩,⟨(R Z669 u69 69),Z2340,Z5381,(R (R Z7515 u82 82) u89 89)⟩,⟨(R u32 Z1216 32),Z2959,Z5859,(R u32 Z1216 32)⟩,⟨(R u96 Z1647 96),Z3445,(R Z6532 u89 89),(R u96 Z1647 96)⟩⟩,⟨⟨Z379,(R Z2131 u97 97),Z4867,(R Z7135 u98 98)⟩,⟨Z774,(R u112 Z2385 112),Z5550,(R Z7550 u82 82)⟩,⟨Z1360,(R Z3101 u122 122),(R Z5976 u82 82),Z1360⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3555,(R Z6715 u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1865 u98 98) u116 116),Z3668,(R (R Z6842 u98 98) u116 116)⟩,⟨(R u74 (R Z510 u66 66) 74),Z2227,Z5183,(R (R Z7361 u75 75) u98 98)⟩,⟨(R (R Z986 u81 81) u115 115),(R u112 Z2477 112),Z5707,(R Z7740 u98 98)⟩,⟨Z1472,(R u112 (R u96 Z3306 96) 112),(R (R Z6272 u75 75) u116 116),Z1472⟩⟩,⟨⟨Z185,Z1977,Z3767,(R Z6957 u82 82)⟩,⟨Z622,(R u112 Z2280 112),Z5322,(R (R Z7450 u98 98) u122 122)⟩,⟨(R u118 (R u85 Z1130 85) 118),(R u118 (R u114 Z2771 114) 118),Z5786,(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u96 Z1547 96),Z3395,(R (R Z6392 u82 82) u122 122),(R u96 Z1547 96)⟩⟩,⟨⟨Z331,(R u112 Z2058 112),Z3861,(R Z7082 u82 82)⟩,⟨(R Z694 u10 10),(R Z2345 u101 101),Z5413,(R (R Z7521 u82 82) u89 89)⟩,⟨(R u96 Z1235 96),Z3009,Z5864,(R u96 Z1235 96)⟩,⟨(R u96 Z1654 96),Z3452,(R (R Z6548 u98 98) u116 116),(R u96 Z1654 96)⟩⟩,⟨⟨Z404,Z2136,Z4947,(R (R Z7307 u75 75) u82 82)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2406 48),Z5616,(R (R Z7578 u89 89) u98 98)⟩,⟨Z1380,Z3109,(R Z6008 u116 116),Z1380⟩,⟨Z1809,Z3561,(R Z6721 u98 98),Z1809⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),(R u37 Z1874 37),Z3701,(R Z6891 u98 98)⟩,⟨Z522,(R Z2238 u75 75),Z5189,(R Z7402 u82 82)⟩,⟨Z1015,(R u112 Z2481 112),Z5744,(R (R Z7758 u98 98) u116 116)⟩,⟨(R u85 Z1501 85),Z3322,(R Z6308 u89 89),(R u85 Z1501 85)⟩⟩,⟨⟨Z262,(R u37 Z1992 37),Z3774,(R (R Z6982 u89 89) u98 98)⟩,⟨(R (R Z643 u5 5) u9 9),(R u37 Z2313 37),Z5360,(R Z7492 u82 82)⟩,⟨(R u119 (R u85 Z1178 85) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5813,(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u32 Z1582 32),Z3428,(R Z6412 u98 98),(R u32 Z1582 32)⟩⟩,⟨⟨Z343,(R u112 Z2071 112),Z3868,(R Z7096 u89 89)⟩,⟨Z721,(R u48 Z2360 48),Z5417,(R (R (R Z7528 u82 82) u98 98) u122 122)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z3047 u115 115) u121 121),Z5869,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1723,Z3495,(R Z6580 u116 116),Z1723⟩⟩,⟨⟨(R u65 Z450 65),(R u74 Z2166 74),Z5047,(R (R Z7313 u75 75) u82 82)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2429 112),Z5650,(R (R Z7594 u98 98) u122 122)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R Z3152 u117 117) u121 121),Z6100,(R (R Z1409 u75 75) u89 89)⟩,⟨(R (R Z1817 u97 97) u115 115),Z3615,(R (R Z6769 u75 75) u98 98),(R (R Z1817 u97 97) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z1824,Z3645,(R Z6797 u82 82)⟩,⟨(R u74 Z492 74),Z2203,Z5056,(R (R Z7322 u75 75) u98 98)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u48 Z2462 48),Z5671,(R (R (R Z7691 u89 89) u98 98) u116 116)⟩,⟨(R u32 Z1432 32),(R Z3184 u54 54),Z6144,(R u32 Z1432 32)⟩⟩,⟨⟨Z161,(R u37 (R (R Z1897 u5 5) u33 33) 37),Z3710,(R Z6946 u82 82)⟩,⟨(R (R Z538 u3 3) u9 9),(R u48 Z2255 48),Z5276,(R Z7410 u82 82)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z5750,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 Z1520 32),Z3337,(R (R Z6361 u82 82) u98 98),(R u32 Z1520 32)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z2025 u101 101),Z3831,(R (R Z6998 u98 98) u122 122)⟩,⟨(R Z665 u69 69),Z2333,Z5370,(R Z7500 u82 82)⟩,⟨(R u32 Z1206 32),(R Z2865 u55 55),Z5837,(R u32 Z1206 32)⟩,⟨(R u32 Z1642 32),Z3437,(R (R Z6512 u89 89) u116 116),(R u32 Z1642 32)⟩⟩,⟨⟨Z354,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3878,(R Z7130 u98 98)⟩,⟨Z748,(R u112 Z2376 112),Z5506,(R Z7538 u82 82)⟩,⟨(R Z1330 u10 10),Z3056,(R Z5942 u122 122),(R Z1330 u10 10)⟩,⟨Z1765,Z3509,(R Z6708 u122 122),Z1765⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z1843,Z3654,(R Z6808 u98 98)⟩,⟨(R u74 Z504 74),Z2209,Z5137,(R (R (R Z7356 u75 75) u98 98) u116 116)⟩,⟨Z968,(R u112 Z2473 112),Z5701,(R Z7734 u98 98)⟩,⟨(R u96 Z1450 96),Z3264,(R Z6244 u75 75),(R u96 Z1450 96)⟩⟩,⟨⟨Z176,(R u118 Z1966 118),Z3761,(R Z6952 u82 82)⟩,⟨(R Z616 u75 75),(R u112 Z2273 112),Z5310,(R Z7444 u98 98)⟩,⟨(R u85 Z1124 85),Z2648,Z5778,(R u85 Z1124 85)⟩,⟨(R u32 Z1534 32),Z3386,(R Z6374 u82 82),(R u32 Z1534 32)⟩⟩,⟨⟨Z308,(R u48 Z2044 48),Z3856,(R (R Z7058 u75 75) u98 98)⟩,⟨(R Z670 u69 69),(R Z2342 u101 101),Z5409,(R (R (R Z7516 u82 82) u89 89) u116 116)⟩,⟨(R u32 Z1218 32),Z2962,Z5861,(R u32 Z1218 32)⟩,⟨(R u96 Z1650 96),Z3446,(R Z6533 u98 98),(R u96 Z1650 96)⟩⟩,⟨⟨Z380,(R (R Z2133 u97 97) u121 121),Z4900,(R Z7136 u98 98)⟩,⟨(R Z775 u75 75),(R u112 Z2387 112),Z5586,(R Z7551 u82 82)⟩,⟨Z1374,(R (R Z3104 u116 116) u122 122),(R Z5992 u98 98),Z1374⟩,⟨Z1796,Z3557,(R Z6717 u82 82),Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1866 u98 98),Z3672,(R (R Z6845 u98 98) u122 122)⟩,⟨(R u74 (R Z511 u66 66) 74),Z2229,Z5184,(R Z7398 u82 82)⟩,⟨(R (R Z988 u81 81) u115 115),(R u112 Z2478 112),Z5713,(R (R Z7748 u98 98) u116 116)⟩,⟨Z1485,(R u112 (R u96 Z3309 96) 112),(R (R Z6284 u75 75) u122 122),Z1485⟩⟩,⟨⟨Z186,(R u37 Z1981 37),Z3769,(R Z6958 u82 82)⟩,⟨Z628,Z2295,Z5325,(R (R Z7476 u116 116) u122 122)⟩,⟨(R u118 (R u85 Z1131 85) 118),(R u118 (R u114 Z2773 114) 118),Z5787,(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u96 Z1556 96),Z3397,(R Z6396 u82 82),(R u96 Z1556 96)⟩⟩,⟨⟨Z332,(R u112 Z2061 112),Z3862,(R (R Z7084 u82 82) u89 89)⟩,⟨(R Z697 u10 10),(R u48 Z2349 48),Z5414,(R (R Z7522 u82 82) u98 98)⟩,⟨(R u96 Z1238 96),(R (R Z3023 u51 51) u57 57),Z5865,(R u96 Z1238 96)⟩,⟨(R u96 Z1656 96),Z3456,(R (R Z6560 u98 98) u122 122),(R u96 Z1656 96)⟩⟩,⟨⟨Z405,Z2144,Z4950,(R (R (R Z7309 u75 75) u82 82) u89 89)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2410 48),Z5644,(R Z7588 u98 98)⟩,⟨Z1395,Z3115,(R Z6020 u122 122),Z1395⟩,⟨(R (R Z1812 u97 97) u115 115),Z3564,Z6730,(R (R Z1812 u97 97) u115 115)⟩⟩⟩,⟨⟨⟨Z141,(R u37 Z1885 37),Z3703,(R (R Z6918 u75 75) u82 82)⟩,⟨Z531,(R Z2240 u75 75),Z5190,(R Z7404 u82 82)⟩,⟨(R (R Z1037 u82 82) u116 116),(R u112 Z2482 112),Z5746,(R (R Z7766 u98 98) u122 122)⟩,⟨(R u85 Z1506 85),Z3328,(R Z6328 u116 116),(R u85 Z1506 85)⟩⟩,⟨⟨Z288,(R u119 Z2009 119),Z3794,(R Z6991 u89 89)⟩,⟨(R (R Z644 u5 5) u9 9),Z2314,Z5362,(R Z7494 u82 82)⟩,⟨(R u85 Z1186 85),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5815,(R u85 Z1186 85)⟩,⟨(R u96 Z1599 96),Z3430,(R Z6428 u116 116),(R u96 Z1599 96)⟩⟩,⟨⟨(R Z347 u69 69),(R u112 Z2074 112),Z3870,(R Z7097 u98 98)⟩,⟨Z724,(R u48 Z2361 48),Z5499,(R (R Z7529 u82 82) u98 98)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z3048 u121 121),Z5870,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u2 Z1725 2),Z3500,(R Z6592 u122 122),(R u2 Z1725 2)⟩⟩,⟨⟨(R u74 Z486 74),(R u74 Z2169 74),Z5048,(R (R (R Z7314 u75 75) u82 82) u116 116)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2431 112),Z5651,(R Z7595 u98 98)⟩,⟨(R u32 Z1424 32),(R (R Z3153 u117 117) u121 121),(R Z6128 u89 89),(R u32 Z1424 32)⟩,⟨Z1818,Z3618,(R Z6779 u82 82),Z1818⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12944 ok12944)
