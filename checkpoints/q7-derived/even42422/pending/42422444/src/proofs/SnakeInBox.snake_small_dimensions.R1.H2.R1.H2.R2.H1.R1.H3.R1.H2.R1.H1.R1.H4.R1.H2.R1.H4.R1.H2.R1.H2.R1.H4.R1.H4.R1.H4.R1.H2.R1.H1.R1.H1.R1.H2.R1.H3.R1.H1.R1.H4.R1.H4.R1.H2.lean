import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
private def s40640 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3375425) (lf 286731) (lf 286731)) (node (lf 1450159) (lf 9371765723749927010320) (lf 1450159) (lf 1450159)) (node (lf 630859) (lf 9150512904345811009594) (lf 630859) (lf 630859)) (node (lf 7584178253) (lf 9076545758776975998988) (lf 7584178253) (lf 7584178253))) (node (node (lf 113809185431687) (lf 3482023) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443220149) (lf 6862999529118679597084) (lf 16443220149) (lf 16443220149)) (node (lf 5973385299) (lf 9372063014101892137072) (lf 5973385299) (lf 5973385299)) (node (lf 9298276040563618382004) (lf 8560199055398266290190) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 50029725442059) (lf 981868287690563608) (lf 50029725442059) (lf 50029725442059)) (node (lf 12550824091) (lf 9298077834343338311710) (lf 12550824091) (lf 12550824091)) (node (lf 122610245066955) (lf 945844442769276954) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578857179) (lf 9076545771971115532324) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 810742502202318980) (lf 1117002666804314147) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 2105505) (lf 9150503889449974857772) (lf 2105505) (lf 2105505)) (node (lf 2105567) (lf 1107994370789785670) (lf 2105567) (lf 2105567)) (node (lf 3326217) (lf 7748542335944778924082) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4899151889) (lf 3260743) (lf 4899151889) (lf 4899151889)) (node (lf 7583703081) (lf 7379400274593406222360) (lf 7583703081) (lf 7583703081)) (node (lf 52232104501263) (lf 8855355999663247949896) (lf 52232104501263) (lf 52232104501263)) (node (lf 16174932143) (lf 9076707888363561631756) (lf 16174932143) (lf 16174932143))) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (node (lf 16577405111) (lf 8043681221830785957916) (lf 16577405111) (lf 16577405111)) (node (lf 12618104422856315822150) (lf 1157522970164740108) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 136905775308983) (lf 7453223280784909303834) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 927848736225869854) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 9372080983420424912926) (lf 12685107373) (lf 12685107373)) (node (lf 6241869901) (lf 891802896977936420) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658288700) (lf 8560199067492894195748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1035927981531660455) (lf 1117009263874179107) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 179226167328839) (lf 9150485876150976970798) (lf 179226167328839) (lf 179226167328839)) (node (lf 1876163) (lf 1126010968322555978) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 9224281872839343685702) (lf 3490073) (lf 3490073)))) (node (node (node (lf 24740957921293) (lf 3293523) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378133375302656034) (lf 9297996766251510611992) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 7583965263) (lf 9372026963314640552008) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011328954544) (lf 9076491716680959082510) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14295670941) (lf 3359103) (lf 14295670941) (lf 14295670941)) (node (lf 3825639449) (lf 7527046288075924013086) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 747686058359308302) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950812216) (lf 7748434236359582302234) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10551960982613844549646) (lf 981879282806915107) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 4228243487) (lf 9297996775047603634216) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1157522971909570598) (lf 16980353229) (lf 16980353229)) (node (lf 17114783967) (lf 7748434242956652068902) (lf 17114783967) (lf 17114783967))) (node (node (lf 128105521160357) (lf 5756068777307456864272) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028807) (lf 9372026952319524274228) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 6051171644292049518604) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 9076843030437243453514) (lf 3260709) (lf 3260709)))) (node (node (node (lf 112711552966797) (lf 3260771) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950966136882) (lf 7895918118056491204636) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728595) (lf 9372062995410194464846) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 9076545759876487626766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905031) (lf 756683904920084496) (lf 14429905031) (lf 14429905031)) (node (lf 1531963) (lf 9150404802561591132190) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 1107974028549603342) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979483) (lf 8560235090792355086362) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 303139) (lf 954863182198259747) (lf 303139) (lf 303139)) (node (lf 1056831) (lf 9150548923247225389096) (lf 1056831) (lf 1056831)) (node (lf 17114587355) (lf 909824992068845618) (lf 17114587355) (lf 17114587355)) (node (lf 3227907) (lf 8560235097389424853030) (lf 3227907) (lf 3227907))) (node (node (lf 11879686309) (lf 7379409277394614468624) (lf 11879686309) (lf 11879686309)) (node (lf 58829979623499) (lf 9371927874227233570870) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789388457) (lf 9224065668171392303116) (lf 132506789388457) (lf 132506789388457)) (lf 3195187)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 12819226767) (lf 7527172381168909221904) (lf 12819226767) (lf 12819226767)) (node (lf 6241755149) (lf 9298122885732774887482) (lf 6241755149) (lf 6241755149)) (node (lf 7181279277) (lf 7748434228663000907788) (lf 7181279277) (lf 7181279277))) (node (node (lf 113811198828687) (lf 3228021) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368595) (lf 141303753916449) (lf 14564368595) (lf 14564368595)) (node (lf 2023543) (lf 8560235084195285319694) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707979) (lf 900827138327379996) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029082) (lf 9298086841542593069086) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245001371) (lf 1098966830100152346) (lf 122610245001371) (lf 122610245001371)) (node (lf 1144052860663513306) (lf 7748434241857140441124) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1026919682631049348) (lf 963882476215304227) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1728707) (lf 7896161321232462676012) (lf 1728707) (lf 1728707)) (node (lf 2105565) (lf 1126008767151816774) (lf 2105565) (lf 2105565)) (node (lf 3293453) (lf 9224281861844227407922) (lf 3293453) (lf 3293453)))) (node (node (node (lf 145140366901264) (lf 3195211) (lf 145140366901264) (lf 145140366901264)) (node (lf 11879702673) (lf 6420178589958019465240) (lf 11879702673) (lf 11879702673)) (node (lf 14027448519) (lf 7896134315027861192776) (lf 14027448519) (lf 14027448519)) (node (lf 17114456239) (lf 9076842996352382992396) (lf 17114456239) (lf 17114456239))) (node (node (lf 792721505079378060) (lf 3162491) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 135801968418983) (lf 8043744272225569259548) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384967) (lf 1157536164304470028) (lf 14564384967) (lf 14564384967)) (node (lf 9372063017957968363734) (lf 9076536759274302636058) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10478164998020239958028) (lf 981891931754414110) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12685058205) (lf 9150368779262130241576) (lf 12685058205) (lf 12685058205)) (node (lf 8389369941) (lf 1157536165915082788) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 8560235096289913225252) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1384489) (lf 1135024762163740707) (lf 1384489) (lf 1384489)) (node (lf 118211393151111) (lf 9371909855430677545006) (lf 118211393151111) (lf 118211393151111)) (node (lf 133056343867586) (lf 1098993768604794962) (lf 133056343867586) (lf 133056343867586)) (node (lf 3293467) (lf 9224317901636362715206) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9887652997286160605194) (lf 3391835) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 133603213631667) (lf 9298077831044803428376) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436416017) (lf 9298122895628379537484) (lf 5436416017) (lf 5436416017)) (node (lf 16443662515) (lf 7453223274187839537166) (lf 16443662515) (lf 16443662515))) (node (node (lf 116560313417880) (lf 3473791) (lf 116560313417880) (lf 116560313417880)) (node (lf 8120639513) (lf 7600842271570151194654) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 1157522970298957838) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554777) (lf 9224173762259030786074) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 122608365592731) (lf 918829986595848227) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819325103) (lf 7896107275837910876200) (lf 12819325103) (lf 12819325103)) (node (lf 6376087639) (lf 1157536166049300518) (lf 6376087639) (lf 6376087639)) (node (lf 1056895) (lf 9224173768856100552742) (lf 1056895) (lf 1056895))) (node (node (lf 1044936279962468516) (lf 8043465042451602014224) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107132035271) (lf 9297996782744185028662) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 7453124193896525578252) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 9224480033421971603530) (lf 3211559) (lf 3211559)))) (node (node (node (lf 918828892453707908) (lf 3211625) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416622771) (lf 9297870667660967264284) (lf 12416622771) (lf 12416622771)) (node (lf 185823505580115) (lf 9150566962934502342742) (lf 185823505580115) (lf 185823505580115)) (node (lf 1675407238955171892) (lf 7748434229762512535566) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 117659959230598) (lf 819734300642795536) (lf 117659959230598) (lf 117659959230598)) (node (lf 67624193450011) (lf 7527109338470707314718) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195859) (lf 738678859909857306) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727731871803) (lf 9003056027753991962650) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 29140078370853) (lf 963872580610506787) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564849) (lf 9371927866530652176424) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 1157552659529269298) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 9003056034351061729318) (lf 3293443) (lf 3293443))) (node (node (lf 12684992653) (lf 8855148803294062952464) (lf 12684992653) (lf 12684992653)) (node (lf 58829979607051) (lf 9372062982216054931510) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789159081) (lf 7453223273088327909388) (lf 132506789159081) (lf 132506789159081)) (lf 3326259)))) (node (node (node (node (lf 1351813) (lf 3195205) (lf 1351813) (lf 1351813)) (node (lf 1450033) (lf 8043699229632225706000) (lf 1450033) (lf 1450033)) (node (lf 120960239378634) (lf 9298140900131284402234) (lf 120960239378634) (lf 120960239378634)) (node (lf 8389238829) (lf 7453376395475658784780) (lf 8389238829) (lf 8389238829))) (node (node (lf 927837191354318991) (lf 3211639) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65425170161703) (lf 7822257242551085383708) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443449557) (lf 725164211797442572) (lf 16443449557) (lf 16443449557)) (node (lf 69826975031351) (lf 9003056021156922195982) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194837147) (lf 981891931620196380) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107771) (lf 9150566932148176764958) (lf 8389107771) (lf 8389107771)) (node (lf 138003407790235) (lf 1125988427864424474) (lf 138003407790235) (lf 138003407790235)) (node (lf 1144052310303523002) (lf 9224173767756588924964) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1324083581899038754) (lf 1117004865827602467) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 21743894600) (lf 9372026947921477763116) (lf 21743894600) (lf 21743894600)) (node (lf 1777825) (lf 945866981079924810) (lf 1777825) (lf 1777825)) (node (lf 3244303) (lf 9003056040948131495986) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1812045835) (lf 3342667) (lf 1812045835) (lf 1812045835)) (node (lf 16174686381) (lf 8043492068447412797464) (lf 16174686381) (lf 16174686381)) (node (lf 14966972619) (lf 8043744296414825070664) (lf 14966972619) (lf 14966972619)) (node (lf 139654084542638) (lf 6051225688587089690638) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 10537345157) (lf 3277179) (lf 10537345157) (lf 10537345157)) (node (lf 16577388711) (lf 9371927859933582409756) (lf 16577388711) (lf 16577388711)) (node (lf 135804116164807) (lf 1157552656979132428) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372063017957162926262) (lf 7453232287984164061210) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12684861581) (lf 918826688060915747) (lf 12684861581) (lf 12684861581)) (node (lf 16980091037) (lf 8855256902879259574312) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 1098968479837356068) (lf 8389369885) (lf 8389369885)) (node (lf 69827243728959) (lf 9003056033251550101540) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 3825541159) (lf 1135026961187029027) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 9371765743541136310324) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134155989721252) (lf 1157559260223012968) (lf 134155989721252) (lf 134155989721252)) (node (lf 3473693) (lf 9076897071433748742214) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9887797121271134789642) (lf 3440993) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 133053390684339) (lf 6346391615862070296604) (lf 133053390684339) (lf 133053390684339)) (node (lf 16174948559) (lf 9150666036628746534988) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 9076536752677232869390) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282224793) (lf 107212852977692) (lf 12282224793) (lf 12282224793)) (node (lf 16711622839) (lf 9297942726354516951070) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 1157536164438687758) (lf 14564384981) (lf 14564384981)) (node (lf 136905641238713) (lf 9002902905366661087258) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270367) (lf 918833285130780707) (lf 270367) (lf 270367)) (node (lf 12819292319) (lf 9371846801737359360040) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 1098969579348983846) (lf 6376054863) (lf 6376054863)) (node (lf 2105599) (lf 9002902911963730853926) (lf 2105599) (lf 2105599))) (node (node (lf 12483674284) (lf 7379400270195359711248) (lf 12483674284) (lf 12483674284)) (node (lf 127557309112518) (lf 9371846809433940754486) (lf 127557309112518) (lf 127557309112518)) (node (lf 1621361844068098120) (lf 6051225687487578062860) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3424553) (lf 9076897078030818508882) (lf 3424553) (lf 3424553)))) (node (node (node (lf 25840603766799) (lf 3195245) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460787) (lf 8043537106642709839900) (lf 134702859460787) (lf 134702859460787)) (node (lf 133605361361107) (lf 9372026971011221946454) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028021) (lf 9224173755661961019406) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1515673) (lf 927820693310300176) (lf 1515673) (lf 1515673)) (node (lf 12685107379) (lf 8043618172535514284062) (lf 12685107379) (lf 12685107379)) (node (lf 67626072694811) (lf 801729254693158938) (lf 67626072694811) (lf 67626072694811)) (node (lf 67627146502203) (lf 9224470999834437779482) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1315079681447600162) (lf 1144016568389681187) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1548465) (lf 9298275998224501112872) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 1125997774183022642) (lf 778329) (lf 778329)) (node (lf 3416479) (lf 9224471006431507546150) (lf 3416479) (lf 3416479))) (node (node (lf 26941189316623) (lf 8043537100045640073232) (lf 26941189316623) (lf 26941189316623)) (node (lf 12175328519691929477130) (lf 8855337977568157040698) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 8855486620552901755048) (lf 9076536751577721241612) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359031)))) (node (node (node (node (lf 1368199) (lf 3342661) (lf 1368199) (lf 1368199)) (node (lf 7583703087) (lf 9372062961325334003728) (lf 7583703087) (lf 7583703087)) (node (lf 120960038027404) (lf 9298276008120105762874) (lf 120960038027404) (lf 120960038027404)) (node (lf 1639378441197944876) (lf 9076689873965052117004) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 26939175854093) (lf 3342711) (lf 26939175854093) (lf 26939175854093)) (node (lf 101717107957927) (lf 9150422815860589019164) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641470535) (lf 747674506507853836) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684415537855774774) (lf 9224470993237368012814) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119857371906203) (lf 878297595452440606) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094009373) (lf 9298239963929923944478) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 747687706754334756) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615709) (lf 9002902910864219226148) (lf 8389615709) (lf 8389615709))) (node (node (lf 96218610196615) (lf 981897974504865827) (lf 96218610196615) (lf 96218610196615)) (node (lf 47834058006599) (lf 8043618181331607306286) (lf 47834058006599) (lf 47834058006599)) (node (lf 876579) (lf 1157559258209747018) (lf 876579) (lf 876579)) (node (lf 3490065) (lf 7748542346939895201862) (lf 3490065) (lf 3490065)))) (node (node (node (lf 5033385995) (lf 3162451) (lf 5033385995) (lf 5033385995)) (node (lf 1466419) (lf 8043537104443686584344) (lf 1466419) (lf 1466419)) (node (lf 14966972559) (lf 9371909869724328706120) (lf 14966972559) (lf 14966972559)) (node (lf 7584161841) (lf 7453178238191565750286) (lf 7584161841) (lf 7584161841))) (node (node (lf 14295441541) (lf 3416479) (lf 14295441541) (lf 14295441541)) (node (lf 3825655849) (lf 7379454321087469649950) (lf 3825655849) (lf 3825655849)) (node (lf 14967038151) (lf 1157562552583929868) (lf 14967038151) (lf 14967038151)) (node (lf 66528440393817) (lf 9076545766473557393434) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 52228882915343) (lf 900814488306286627) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 7600896320263237877800) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 1157562554194542628) (lf 14832853149) (lf 14832853149)) (node (lf 14093889002893577273406) (lf 9224471005331995918372) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 97318121824421) (lf 1144046259834699888) (lf 97318121824421) (lf 97318121824421)) (node (lf 7047028807) (lf 9371864822732938641460) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 1157560360539963508) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 9002956974950468698186) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552868493) (lf 3539297) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412517) (lf 6862900449926877265948) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432081) (lf 9372062994310682837068) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 7453232281387094294542) (lf 2007157) (lf 2007157))) (node (node (lf 14429905049) (lf 684626310546522128) (lf 14429905049) (lf 14429905049)) (node (lf 12416524441) (lf 6863008537417445982238) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 1044923633766301710) (lf 14564368585) (lf 14564368585)) (node (lf 9445854497302006923448) (lf 8560199061995336056858) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319071) (lf 1135006070465789987) (lf 1319071) (lf 1319071)) (node (lf 17114325151) (lf 9150512894450206359592) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 1125991177113255974) (lf 6375989279) (lf 6375989279)) (node (lf 3162371) (lf 8560199068592405823526) (lf 3162371) (lf 3162371))) (node (node (lf 1523886) (lf 6198817656675055681552) (lf 1523886) (lf 1523886)) (node (lf 1663051) (lf 9371900852629469298742) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 7453178237092054122508) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440943) (lf 9224471042715391262824) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9961448981879765196810) (lf 3342701) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12416622757) (lf 6715398554930970476572) (lf 12416622757) (lf 12416622757)) (node (lf 1089988771796639938) (lf 9298276025712291807322) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139104664461493) (lf 9002902898769591320590) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 17044376608779) (lf 1116971880478433296) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819325107) (lf 9371783745845017919518) (lf 12819325107) (lf 12819325107)) (node (lf 138003542139091) (lf 909811792090505242) (lf 138003542139091) (lf 138003542139091)) (node (lf 13946306040904549089338) (lf 7453232293481722200100) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 125906229469349) (lf 954873085252239432) (lf 125906229469349) (lf 125906229469349)) (node (lf 1515681) (lf 8043618180232095678508) (lf 1515681) (lf 1515681)) (node (lf 106390194915959185433296928) (lf 1157540566243360838) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3547567) (lf 8560181060790966075442) (lf 3547567) (lf 3547567))) (node (node (lf 1360121175547961358) (lf 8043564121643404345360) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 119860459299010) (lf 9150503897146556252218) (lf 119860459299010) (lf 119860459299010)) (node (lf 1007723) (lf 7453232280287582666764) (lf 1007723) (lf 1007723)) (lf 3359035))))) (node (node (node (node (node (lf 17314365450) (lf 3408193) (lf 17314365450) (lf 17314365450)) (node (lf 12819226791) (lf 7379535378184181071888) (lf 12819226791) (lf 12819226791)) (node (lf 5167996941) (lf 8043735281518988918842) (lf 5167996941) (lf 5167996941)) (node (lf 7584178221) (lf 9224119711366920847372) (lf 7584178221) (lf 7584178221))) (node (node (lf 113811198713999) (lf 3506545) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443154597) (lf 8043591149838238384156) (lf 16443154597) (lf 16443154597)) (node (lf 6241820755) (lf 9372081028500401651824) (lf 6241820755) (lf 6241820755)) (node (lf 9150688575524852891828) (lf 9002920913168100835342) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 50031738724379) (lf 878288799225069596) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845856947) (lf 8043708244528061857822) (lf 16845856947) (lf 16845856947)) (node (lf 138003676356819) (lf 1157540563290570778) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578857147) (lf 9224119724561060380708) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 1026919682631073957) (lf 1135017065582231587) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 9445588753034933305504) (lf 9298077842039919706156) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826977) (lf 1157560357452955718) (lf 1826977) (lf 1826977)) (node (lf 3178765) (lf 8560199075189475590194) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4899282961) (lf 3293511) (lf 4899282961) (lf 4899282961)) (node (lf 7583703057) (lf 7526974227183351070744) (lf 7583703057) (lf 7583703057)) (node (lf 12322848423588720623686) (lf 9150503904843137646664) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 17114652879) (lf 9224281840953506480140) (lf 17114652879) (lf 17114652879))) (node (node (lf 82209907429036952849072140) (lf 3473785) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 105015642841255) (lf 9298077833243826683932) (lf 105015642841255) (lf 105015642841255)) (node (lf 119311441748167) (lf 891801246301208588) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805995245751) (lf 7748371185964799000602) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 51129237069837) (lf 954849988058570782) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107357) (lf 7527046293573482151976) (lf 12685107357) (lf 12685107357)) (node (lf 8389369947) (lf 1157533966891794468) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245757) (lf 9002920925262728740900) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1035923583082487942) (lf 1135023662652096547) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 118211393167559) (lf 8043708253324154880046) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990887) (lf 1157562556744679498) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 8560235114981610897478) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42333143965709) (lf 3342675) (lf 42333143965709) (lf 42333143965709)) (node (lf 1378133375436873762) (lf 7527172385566955733016) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436465169) (lf 9298276015816687157320) (lf 5436465169) (lf 5436465169)) (node (lf 16577896691) (lf 6125057700878335901710) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295670917) (lf 3383707) (lf 14295670917) (lf 14295670917)) (node (lf 8120639541) (lf 8043555122140730982430) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 747675612126429198) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445145505848) (lf 8560090975604278968346) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10671579279) (lf 1080958476085461027) (lf 10671579279) (lf 10671579279)) (node (lf 8523341871) (lf 9371783751342576058408) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 891803996489564198) (lf 14832738461) (lf 14832738461)) (node (lf 17114783935) (lf 8560090982201348735014) (lf 17114783935) (lf 17114783935))) (node (node (lf 828759099802173604) (lf 5829855753602429288464) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 663625) (lf 7379535399074901999670) (lf 663625) (lf 663625)) (node (lf 16577781927) (lf 6124958620587021942796) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 9224416983027188301898) (lf 3309861) (lf 3309861)))) (node (node (node (lf 774704907479523460) (lf 3309923) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363716797751741530148) (lf 8043492070646436053020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 50033618231379) (lf 8855401042256591503444) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407239156768852) (lf 9224119712466432475150) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 100066162573446) (lf 774698303698001936) (lf 100066162573446) (lf 100066162573446)) (node (lf 67624059232307) (lf 9297978755151535980574) (lf 67624059232307) (lf 67624059232307)) (node (lf 1794139) (lf 1157560353694859278) (lf 1794139) (lf 1794139)) (node (lf 69827377979451) (lf 9002956948562189631514) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 319523) (lf 981884780365135907) (lf 319523) (lf 319523)) (node (lf 96718788214909369626001440) (lf 8855419032465845207080) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 1157536166854606898) (lf 14967070879) (lf 14967070879)) (node (lf 3252619) (lf 9002956955159259398182) (lf 3252619) (lf 3252619))) (node (node (lf 11879686285) (lf 7600770206279531741200) (lf 11879686285) (lf 11879686285)) (node (lf 50032947060747) (lf 9150666024534118629430) (lf 50032947060747) (lf 50032947060747)) (node (lf 128108474212521) (lf 6125057699778824273932) (lf 128108474212521) (lf 128108474212521)) (lf 3227955)))) (node (node (node (node (lf 13020217476) (lf 3522881) (lf 13020217476) (lf 13020217476)) (node (lf 1564847) (lf 7822320286348798918672) (lf 1564847) (lf 1564847)) (node (lf 630797) (lf 9371909862027747311674) (lf 630797) (lf 630797)) (node (lf 8389533773) (lf 8560090967907697573900) (lf 8389533773) (lf 8389533773))) (node (node (lf 783713206245908614) (lf 3277173) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 65424767508519) (lf 9371765730346996776988) (lf 65424767508519) (lf 65424767508519)) (node (lf 134705007206611) (lf 137449759055994) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511255) (lf 9002956941965119864846) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10404369013426366930954) (lf 918820090991108124) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094124085) (lf 8043735266125826129950) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 1157559254988521498) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663513274) (lf 8560090981101837107236) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1368103) (lf 981896874993221667) (lf 1368103) (lf 1368103)) (node (lf 5704884297) (lf 9150548925446248644652) (lf 5704884297) (lf 5704884297)) (node (lf 1810593) (lf 1157562556476244038) (lf 1810593) (lf 1810593)) (node (lf 3326221) (lf 8560235103986494619698) (lf 3326221) (lf 3326221)))) (node (node (node (lf 145140367032336) (lf 3244363) (lf 145140367032336) (lf 145140367032336)) (node (lf 16174686383) (lf 6862900447727854010392) (lf 16174686383) (lf 16174686383)) (node (lf 14027448463) (lf 8855365006862502707272) (lf 14027448463) (lf 14027448463)) (node (lf 139654084739278) (lf 9076897039547911536652) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 7674638256168252850316) (lf 3187075) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388723) (lf 8855419025868775440412) (lf 16577388723) (lf 16577388723)) (node (lf 16577667287) (lf 945844441829752844) (lf 16577667287) (lf 16577667287)) (node (lf 9372063017957968363702) (lf 9224110711864247484442) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10537361549) (lf 1080971123556745246) (lf 10537361549) (lf 10537361549)) (node (lf 16980091061) (lf 9150395800859894513704) (lf 16980091061) (lf 16980091061)) (node (lf 6241820701) (lf 945846092506480676) (lf 6241820701) (lf 6241820701)) (node (lf 1153060609606779068) (lf 9002956954059747770404) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2751782949) (lf 1144031961552699427) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173319) (lf 9150666020136072118318) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443580645) (lf 1157560358258262098) (lf 16443580645) (lf 16443580645)) (node (lf 3375389) (lf 9003056051943247773766) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9887797112474236461066) (lf 3318163) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 102266796671155) (lf 9372026936926361485336) (lf 102266796671155) (lf 102266796671155)) (node (lf 7583965201) (lf 8855419052257054507084) (lf 7583965201) (lf 7583965201)) (node (lf 16846348531) (lf 7748371179367729233934) (lf 16846348531) (lf 16846348531))) (node (node (lf 116560313385092) (lf 3506559) (lf 116560313385092) (lf 116560313385092)) (node (lf 12416639157) (lf 8043564129339985739806) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 891801246435426318) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554745) (lf 7453376403172240179226) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12819095695) (lf 927837185984806947) (lf 12819095695) (lf 12819095695)) (node (lf 12819325087) (lf 8043681228427855724584) (lf 12819325087) (lf 12819325087)) (node (lf 6376087631) (lf 945847192018108454) (lf 6376087631) (lf 6376087631)) (node (lf 1056893) (lf 7453376409769309945894) (lf 1056893) (lf 1056893))) (node (node (lf 1044936280432255142) (lf 5829873768000938803216) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 128107668906183) (lf 7896107283534492270646) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 7748272099076415275020) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 9003056058540317540434) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 9371657643955939688476) (lf 134702591025331) (lf 134702591025331)) (node (lf 185823505596499) (lf 9298140915524447191126) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104664576213) (lf 8560090969007209201678) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117659959279750) (lf 837748699420712976) (lf 117659959279750) (lf 117659959279750)) (node (lf 67623924949019) (lf 7600896314765679738910) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195803) (lf 1157515274522755098) (lf 67626341195803) (lf 67626341195803)) (node (lf 69827243630683) (lf 9076843004048964386842) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 10773132750418941878306) (lf 981886979388424227) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564833) (lf 9150666016837537234984) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 1157559256599134258) (lf 17114587343) (lf 17114587343)) (node (lf 3318163) (lf 9076843010646034153510) (lf 3318163) (lf 3318163))) (node (node (lf 103915460010125) (lf 9150296708473952649232) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328519692063703115) (lf 9372080996614564446262) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136904835670185) (lf 7748371178268217606156) (lf 136904835670185) (lf 136904835670185)) (lf 3391797)))) (node (node (node (node (lf 1171591) (lf 3227973) (lf 1171591) (lf 1171591)) (node (lf 3288719405) (lf 9298077826646756917264) (lf 3288719405) (lf 3288719405)) (node (lf 990906280989769868) (lf 9371927876426256826426) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1639378441600843852) (lf 7748524300655548481548) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 927837191354310790) (lf 3252619) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11437260579666835947558) (lf 7896044218846057807900) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1098999269854716114) (lf 1157509776025010188) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684415537923154006) (lf 9076842997451894620174) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 120409073885339) (lf 1080949679992365084) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074925) (lf 9298140884738121613342) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 1157562553523453978) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 7453376408669798318116) (lf 2072701) (lf 2072701))) (node (node (lf 1324087979945549858) (lf 1135019264605519907) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 21743960136) (lf 9372080991117006307372) (lf 21743960136) (lf 21743960136)) (node (lf 2105553) (lf 1157540566511796298) (lf 2105553) (lf 2105553)) (node (lf 3293455) (lf 9224416969833048768562) (lf 3293455) (lf 3293455)))) (node (node (node (lf 5033271307) (lf 3359055) (lf 5033271307) (lf 5033271307)) (node (lf 11879653521) (lf 8855148807692109463576) (lf 11879653521) (lf 11879653521)) (node (lf 13893197967) (lf 8855401035659521736776) (lf 13893197967) (lf 13893197967)) (node (lf 139653413453998) (lf 6125012664882062114830) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 12147990681) (lf 3309947) (lf 12147990681) (lf 12147990681)) (node (lf 9076653869361651925158) (lf 9372026939125384740892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430134471) (lf 1157559254048997388) (lf 14430134471) (lf 14430134471)) (node (lf 9372058511608756486326) (lf 7748380193164053757978) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8117414157133615939724) (lf 954855485616750627) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 9150404808059149271080) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 1157559255659610148) (lf 14832853205) (lf 14832853205)) (node (lf 14093889002893577470046) (lf 9076843009546522525732) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 7046766631) (lf 1144034160575987747) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 8043618184630142189620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908967) (lf 1157560359734657128) (lf 1908967) (lf 1908967)) (node (lf 3490077) (lf 9224471024023693590598) (lf 3490077) (lf 3490077)))) (node (node (node (lf 95117487743109) (lf 3473761) (lf 95117487743109) (lf 95117487743109)) (node (lf 133053390700723) (lf 6420178592157042720796) (lf 133053390700723) (lf 133053390700723)) (node (lf 14027448465) (lf 9298239989218691383372) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 9224110705267177717774) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429708441) (lf 112163272884259) (lf 14429708441) (lf 14429708441)) (node (lf 12416622761) (lf 6862999530218191224862) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 945844441963970574) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812360920) (lf 9076689881661633511450) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270365) (lf 918841538447507508) (lf 270365) (lf 270365)) (node (lf 17114325175) (lf 9298077839840896450600) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1157559255793827878) (lf 8523604055) (lf 8523604055)) (node (lf 2105597) (lf 9076689888258703278118) (lf 2105597) (lf 2105597))) (node (node (lf 12483674284) (lf 7526974222785304559632) (lf 12483674284) (lf 12483674284)) (node (lf 127557845983430) (lf 9298077847537477845046) (lf 127557845983430) (lf 127557845983430)) (node (lf 1621361844068098088) (lf 6125012663782550487052) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3391789) (lf 9224471030620763357266) (lf 3391789) (lf 3391789)))) (node (node (node (lf 43432789811215) (lf 3244397) (lf 43432789811215) (lf 43432789811215)) (node (lf 12148170917) (lf 7379472334386467536924) (lf 12148170917) (lf 12148170917)) (node (lf 133605361377491) (lf 9298276023513268551766) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205941) (lf 7453376396575170412558) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1777817) (lf 963849490866135056) (lf 1777817) (lf 1777817)) (node (lf 12685107355) (lf 8855274911780210950174) (lf 12685107355) (lf 12685107355)) (node (lf 67626072629275) (lf 1157522971104264218) (lf 67626072629275) (lf 67626072629275)) (node (lf 13946306041455445885018) (lf 9224480007033692536858) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 99517413531813) (lf 918844280247222307) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 9372062974519473537064) (lf 1548449) (lf 1548449)) (node (lf 778321) (lf 1157562555134066738) (lf 778321) (lf 778321)) (node (lf 3449251) (lf 9224480013630762303526) (lf 3449251) (lf 3449251))) (node (node (lf 11142112670088899641358) (lf 9150341744470226436112) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12175328519692063694858) (lf 9150485882748046737466) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 9150634525732254580904) (lf 9224110704167666089996) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424567)))) (node (node (node (node (lf 1630343) (lf 3162439) (lf 1630343) (lf 1630343)) (node (lf 3288702993) (lf 5829873772398985314328) (lf 3288702993) (lf 3288702993)) (node (lf 120960239378572) (lf 9372062984415078187066) (lf 120960239378572) (lf 120960239378572)) (node (lf 17114734823) (lf 9224263826554996965388) (lf 17114734823) (lf 17114734823))) (node (node (lf 44531361898509) (lf 3375481) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639155) (lf 9297996768450533867548) (lf 12416639155) (lf 12416639155)) (node (lf 65426781003847) (lf 747686058225090572) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775538391) (lf 6125057707475405668378) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 981886983952629915) (lf 878304192522305566) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107757) (lf 9372026940224896368670) (lf 8389107757) (lf 8389107757)) (node (lf 9224362949183415074970) (lf 1157516374705487908) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8389615677) (lf 9076689887159191650340) (lf 8389615677) (lf 8389615677))) (node (node (lf 127005338443943) (lf 1080977167783411747) (lf 127005338443943) (lf 127005338443943)) (node (lf 1468220762757857351) (lf 9297996778346138517550) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 23757406242) (lf 1107996569813041226) (lf 23757406242) (lf 23757406242)) (node (lf 3522833) (lf 8560199086184591867974) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1155085) (lf 3195219) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 9371765728147973521432) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 8855419050058031251528) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161131920359472) (lf 7748326143371455447054) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14295670937) (lf 3473789) (lf 14295670937) (lf 14295670937)) (node (lf 3825655833) (lf 8043537107742221467678) (lf 3825655833) (lf 3825655833)) (node (lf 16577650887) (lf 725164211931660302) (lf 16577650887) (lf 16577650887)) (node (lf 66528440393785) (lf 9224119719063502241818) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 52231030431771) (lf 918828887084204067) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 8043618178033072422952) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 801731996492808225) (lf 14832804045) (lf 14832804045)) (node (lf 14093889002893308837950) (lf 9224480012531250675748) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 101716168335525) (lf 1135043453861691427) (lf 101716168335525) (lf 101716168335525)) (node (lf 598087) (lf 9298086853637220974644) (lf 598087) (lf 598087)) (node (lf 2023655) (lf 1157562559563251828) (lf 2023655) (lf 2023655)) (node (lf 3178789) (lf 9076743951245441122378) (lf 3178789) (lf 3178789)))) (node (node (node (lf 95118293049477) (lf 3162467) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325524299813) (lf 7379409283991684235292) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948553) (lf 9372081008709192351820) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867093) (lf 7748380186566983991310) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282224775) (lf 702640709056036880) (lf 12282224775) (lf 12282224775)) (node (lf 16711622825) (lf 7379517371482252951582) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 1157552657113350158) (lf 16711885013) (lf 16711885013)) (node (lf 9445854496202495295672) (lf 9002920919765170602010) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319069) (lf 918834384642424867) (lf 1319069) (lf 1319069)) (node (lf 9371806279240076607646) (lf 9298086847040151207976) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523603999) (lf 1157562554328760358) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 9002920926362240368678) (lf 3187075) (lf 3187075))) (node (node (lf 1417261) (lf 6346391609265000529936) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 9298122883533751631926) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608430249) (lf 7748326142271943819276) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457327) (lf 9224480049914646020200) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9961593105863934074890) (lf 3285391) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134702591025317) (lf 6862972507520915324956) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089990970819895490) (lf 9372063002007264231514) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 134705544077493) (lf 9076689875064563744782) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 32437673631771) (lf 1134986279256350736) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325083) (lf 8043681222930297585694) (lf 12819325083) (lf 12819325083)) (node (lf 121510733439131) (lf 909815645750247450) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204713140467) (lf 7748380198661611896868) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 125905424130181) (lf 963880284506996808) (lf 125905424130181) (lf 125905424130181)) (node (lf 2105529) (lf 7527172396562072010796) (lf 2105529) (lf 2105529)) (node (lf 1827037) (lf 1044943976006484038) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 9002902918560800620594) (lf 3178761) (lf 3178761))) (node (node (lf 1360121175480778766) (lf 7379508356586416799760) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 119860593516738) (lf 9298077849736501100602) (lf 119860593516738) (lf 119860593516738)) (node (lf 876619) (lf 7748380185467472363532) (lf 876619) (lf 876619)) (lf 3391803))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 11745419407) (lf 7527109330774125920272) (lf 11745419407) (lf 11745419407)) (node (lf 5167996941) (lf 8043744288718243676218) (lf 5167996941) (lf 5167996941)) (node (lf 8389484621) (lf 7305712370893166362636) (lf 8389484621) (lf 8389484621))) (node (node (lf 96217938911367) (lf 3539313) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 6863008536317934354460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433491) (lf 9372081032898448162936) (lf 7852433491) (lf 7852433491)) (node (lf 9298262528114529304756) (lf 9076707889463073259534) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 50029859659787) (lf 774704900767768604) (lf 50029859659787) (lf 50029859659787)) (node (lf 138001260109979) (lf 8855364983772758523934) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245066907) (lf 1044923634571608090) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578660539) (lf 7305712384087305895972) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1026915284316102788) (lf 1144024264971190307) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1630403) (lf 9371864818334892130348) (lf 1630403) (lf 1630403)) (node (lf 1810649) (lf 1126008766681628705) (lf 1810649) (lf 1810649)) (node (lf 3195149) (lf 9002920932959310135346) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4899282969) (lf 3342663) (lf 4899282969) (lf 4899282969)) (node (lf 11879702701) (lf 8043483061248158040088) (lf 11879702701) (lf 11879702701)) (node (lf 12322848423588720590862) (lf 9298077857433082495048) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17114652847) (lf 8560235083095773691916) (lf 17114652847) (lf 17114652847))) (node (node (lf 97316511015053) (lf 3506553) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292339) (lf 8043708243428550230044) (lf 12819292339) (lf 12819292339)) (node (lf 135804250415315) (lf 909815644810723340) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204310192311) (lf 8560027925209495666714) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10478164998020239958042) (lf 963857187447529502) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091067) (lf 7379481348182792060968) (lf 16980091067) (lf 16980091067)) (node (lf 6241869853) (lf 909817289648668705) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606975708) (lf 9076707901557701165092) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1035927981128999046) (lf 1144030862041055267) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 113812943986823) (lf 8855401021365870575662) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892547) (lf 1044950573076250706) (lf 1892547) (lf 1892547)) (node (lf 3244315) (lf 9002956972751445442630) (lf 3244315) (lf 3244315)))) (node (node (node (lf 42334217707533) (lf 3473751) (lf 42334217707533) (lf 42334217707533)) (node (lf 102816619602099) (lf 8043681219631762702360) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436448841) (lf 9372062992111659581512) (lf 5436448841) (lf 5436448841)) (node (lf 16846332147) (lf 6567779558648170446862) (lf 16846332147) (lf 16846332147))) (node (node (lf 98966516727940) (lf 3408255) (lf 98966516727940) (lf 98966516727940)) (node (lf 3825541145) (lf 6862972508620426952734) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 1157516373229092878) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955257345633878072) (lf 9002812833374113513498) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12819095707) (lf 1135001672419213347) (lf 12819095707) (lf 12819095707)) (node (lf 8523341855) (lf 7527172394363048755240) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 1157533967026012198) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099733975230) (lf 9002812839971183280166) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8560118009301034123428) (lf 6862873421732043227152) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 729161) (lf 8043618185729653817398) (lf 729161) (lf 729161)) (node (lf 15503777959) (lf 6567680478356856487948) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 9076897073632771997770) (lf 3326245) (lf 3326245)))) (node (node (node (lf 918820095555379332) (lf 3342691) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11363716799950966136868) (lf 8855148809891132719132) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522266157846528083) (lf 9298122900026426048596) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1675407239156768820) (lf 7305712371992677990414) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 117658348617862) (lf 783705503086960656) (lf 117658348617862) (lf 117658348617862)) (node (lf 67624059232283) (lf 9371765731446508404766) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978131) (lf 1125988427059118094) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732002907) (lf 9076743924857162055706) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 417827) (lf 1144021519950659638) (lf 417827) (lf 417827)) (node (lf 1564861) (lf 9150566937645734903848) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 945853789087875122) (lf 14967038159) (lf 14967038159)) (node (lf 3260675) (lf 9076743931454231822374) (lf 3260675) (lf 3260675))) (node (node (lf 12684992677) (lf 7895918111459421437968) (lf 12684992677) (lf 12684992677)) (node (lf 58829040082955) (lf 9372026953419035902006) (lf 58829040082955) (lf 58829040082955)) (node (lf 136905372803273) (lf 6567779557548658819084) (lf 136905372803273) (lf 136905372803273)) (lf 3277107)))) (node (node (node (node (lf 1155205) (lf 3547567) (lf 1155205) (lf 1155205)) (node (lf 1433743) (lf 7896107262643771342864) (lf 1433743) (lf 1433743)) (node (lf 114912724082829) (lf 8855419042361449857082) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533741) (lf 9002812825677532119052) (lf 8389533741) (lf 8389533741))) (node (node (lf 927828394321764486) (lf 3309941) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 34638307680295) (lf 7379535384781250838556) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832804051) (lf 725157614727577612) (lf 14832804051) (lf 14832804051)) (node (lf 69827109511223) (lf 9076743918260092289038) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10404369013426501148682) (lf 954848888546943004) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094124077) (lf 8043744273325080887326) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 1107974029354909722) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052860663316666) (lf 9002812838871671652388) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 30239724216359) (lf 981896882039767116) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521466952) (lf 8855419034664868462636) (lf 178126521466952) (lf 178126521466952)) (node (lf 1777873) (lf 945866977925742625) (lf 1777873) (lf 1777873)) (node (lf 3162383) (lf 9076743938051301589042) (lf 3162383) (lf 3162383)))) (node (node (node (lf 145140367032344) (lf 3260747) (lf 145140367032344) (lf 145140367032344)) (node (lf 11879686313) (lf 7379409281792660979736) (lf 11879686313) (lf 11879686313)) (node (lf 13893198023) (lf 9150512912042392404040) (lf 13893198023) (lf 13893198023)) (node (lf 139654084739246) (lf 9224470992137856385036) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 936845490254913678) (lf 3219847) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819292327) (lf 9150566931048665137180) (lf 12819292327) (lf 12819292327)) (node (lf 122609976631495) (lf 1157540562351046668) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372063017957968232630) (lf 6567788572444494970906) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12684861595) (lf 1135014319085289502) (lf 12684861595) (lf 12684861595)) (node (lf 12684992669) (lf 9297969753449839362088) (lf 12684992669) (lf 12684992669)) (node (lf 8389369933) (lf 1157540563961659428) (lf 8389369933) (lf 8389369933)) (node (lf 1153060609204125884) (lf 9076743930354720194596) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 57727112241189) (lf 1080983764853276707) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466157489772093634) (lf 9372026949020989390894) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638241445) (lf 1126015366369067090) (lf 15638241445) (lf 15638241445)) (node (lf 3391773) (lf 9076843028238220197958) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9887797121270329483274) (lf 3375457) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1089973376620331187) (lf 9372080980121890029592) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027448525) (lf 9298140910026889052236) (lf 14027448525) (lf 14027448525)) (node (lf 16577880275) (lf 8560027918612425900046) (lf 16577880275) (lf 16577880275))) (node (node (lf 116560313417860) (lf 3539327) (lf 116560313417860) (lf 116560313417860)) (node (lf 12416639145) (lf 8855220868584682405918) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 1157533965415399438) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456473) (lf 7748524308352129875994) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8191210140627843104910) (lf 981880382318559267) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 9150485872852442087464) (lf 17114325179) (lf 17114325179)) (node (lf 8523604059) (lf 1157540564095877158) (lf 8523604059) (lf 8523604059)) (node (lf 1056889) (lf 7748524314949199642662) (lf 1056889) (lf 1056889))) (node (node (lf 1044936280432255140) (lf 6198808649475800924176) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1044953874766045382) (lf 8855337975369133785142) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129453998121) (lf 8559928838321111941132) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 9076843034835289964626) (lf 3309863) (lf 3309863)))) (node (node (node (lf 17043571204107) (lf 3342697) (lf 17043571204107) (lf 17043571204107)) (node (lf 103915996995749) (lf 6862945485923151052828) (lf 103915996995749) (lf 103915996995749)) (node (lf 120410953392339) (lf 9371927891819419615318) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576181) (lf 9002812826777043746830) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 900799095143424016) (lf 1253401) (lf 1253401)) (node (lf 11584834534455804051482) (lf 7822257243650597011486) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 67626072694859) (lf 747686059164614682) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243630651) (lf 9224416956638909235226) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1315075283132653602) (lf 981891933633462330) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 2105535) (lf 9298239969427482083368) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 1107983375673507890) (lf 14966972575) (lf 14966972575)) (node (lf 3326211) (lf 9224416963235979001894) (lf 3326211) (lf 3326211))) (node (node (lf 846773498580074636) (lf 9297870661063897497616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12175256455500821782538) (lf 7896107285733515526202) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 9150666052579048063176) (lf 8560027917512914272268) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424565)))) (node (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 3288719401) (lf 8043708236831480463376) (lf 3288719401) (lf 3288719401)) (node (lf 114362968260748) (lf 9150666026733141884986) (lf 114362968260748) (lf 114362968260748)) (node (lf 1639378441600843820) (lf 8560181039900245147660) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 1187857) (lf 3277175) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 8043618171436002656284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 738678858970333196) (lf 1761367) (lf 1761367)) (node (lf 1684415537923153974) (lf 9224416950041839468558) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 120409073901723) (lf 1134992876326117404) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094074909) (lf 9371927861033094037534) (lf 4094074909) (lf 4094074909)) (node (lf 8191345281055680184474) (lf 747687700647411745) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615733) (lf 7748524313849688014884) (lf 8389615733) (lf 8389615733))) (node (node (lf 1324087980348203042) (lf 1144026463994478627) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 21743960140) (lf 7896026214343152943150) (lf 21743960140) (lf 21743960140)) (node (lf 1712289) (lf 1157552661139882058) (lf 1712289) (lf 1712289)) (node (lf 3440913) (lf 9224471013028577312818) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1812062219) (lf 3457359) (lf 1812062219) (lf 1812062219)) (node (lf 16174686377) (lf 9150296712871999160344) (lf 16174686377) (lf 16174686377)) (node (lf 14966972615) (lf 9150548940839411433544) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 6567734522651896659982) (lf 1974385) (lf 1974385))) (node (node (lf 14295474329) (lf 3342715) (lf 14295474329) (lf 14295474329)) (node (lf 1515577) (lf 9372062967922403770396) (lf 1515577) (lf 1515577)) (node (lf 16577650899) (lf 1107974028415385612) (lf 16577650899) (lf 16577650899)) (node (lf 2039929) (lf 8560036932408750424090) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 981877083783626787) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 9371765736944066543656) (lf 4228341807) (lf 4228341807)) (node (lf 14832853197) (lf 1157560355171254308) (lf 14832853197) (lf 14832853197)) (node (lf 14093889002893577470014) (lf 9224416962136467374116) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 7046766629) (lf 1117024657037197347) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 7822338320538517733428) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 1126027460996972648) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 9224480031222948347974) (lf 3359007) (lf 3359007)))) (node (node (node (lf 95118293082253) (lf 3490145) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 6641539521041959993372) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 9372026965513663807564) (lf 14027432137) (lf 14027432137)) (node (lf 16309182643) (lf 6567788565847425204238) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282175623) (lf 113262784528419) (lf 12282175623) (lf 12282175623)) (node (lf 12416622745) (lf 7822230222052832739358) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 945833995731091470) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302812360888) (lf 9224263834251578359834) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270361) (lf 963869282075574307) (lf 270361) (lf 270361)) (node (lf 12819226783) (lf 9371864816135868874792) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 1107976778603741222) (lf 6376054815) (lf 6376054815)) (node (lf 2105593) (lf 9224263840848648126502) (lf 2105593) (lf 2105593))) (node (node (lf 1425580) (lf 7600761199080276983824) (lf 1425580) (lf 1425580)) (node (lf 1044953874766045382) (lf 9371864823832450269238) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1621357445551554600) (lf 6567734521552385032204) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359023) (lf 9224480037820018114642) (lf 3359023) (lf 3359023)))) (node (node (node (lf 43433863553039) (lf 3260781) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322573477) (lf 7527046286976412385308) (lf 134702322573477) (lf 134702322573477)) (node (lf 8929206034056162730178) (lf 9150666044325327929434) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905641074869) (lf 7748524301755060109326) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14564139161) (lf 981863889644052496) (lf 14564139161) (lf 14564139161)) (node (lf 16845873339) (lf 9150422816960100646942) (lf 16845873339) (lf 16845873339)) (node (lf 104576584825608357357895706) (lf 891801247240732698) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13946306041455445884986) (lf 6567788577942053109796) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 95119098552453) (lf 918844288233209928) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105533) (lf 9372080988917983051816) (lf 2105533) (lf 2105533)) (node (lf 761945) (lf 1157536168196784198) (lf 761945) (lf 761945)) (node (lf 3482023) (lf 7453376416366379712562) (lf 3482023) (lf 3482023))) (node (node (lf 1360121175547961382) (lf 7379472327789397770256) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 120410416455883) (lf 9371846811632964010042) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579047833768) (lf 6567788564747913576460) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473719)))) (node (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 6198808653873847435288) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 9372080998813587701818) (lf 1695823) (lf 1695823)) (node (lf 17114734799) (lf 8560199054298754662412) (lf 17114734799) (lf 17114734799))) (node (node (lf 3288473615) (lf 3408249) (lf 3288473615) (lf 3288473615)) (node (lf 135802102669491) (lf 9371783744745506291740) (lf 135802102669491) (lf 135802102669491)) (node (lf 65427317907527) (lf 747674512614801420) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204444672215) (lf 6567779565245240213530) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 119859250954395) (lf 900827138461597726) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107741) (lf 9298275992726942973982) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956382669815962) (lf 801730904430362660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389566557) (lf 9224263839749136498724) (lf 8389566557) (lf 8389566557))) (node (node (lf 127004935774343) (lf 1135020364117164067) (lf 127004935774343) (lf 127004935774343)) (node (lf 179225630408775) (lf 9371783754641110941742) (lf 179225630408775) (lf 179225630408775)) (node (lf 1892581) (lf 1107996567665557578) (lf 1892581) (lf 1892581)) (node (lf 3408153) (lf 9002920943954426413126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 24740152582155) (lf 3227987) (lf 24740152582155) (lf 24740152582155)) (node (lf 11289668611578937106466) (lf 7527109335172172431384) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 5436465229) (lf 9150566955237920948296) (lf 5436465229) (lf 5436465229)) (node (lf 16175145169) (lf 8559982882616152113166) (lf 16175145169) (lf 16175145169))) (node (node (lf 12147990661) (lf 3506557) (lf 12147990661) (lf 12147990661)) (node (lf 8120639543) (lf 9150341752166807830558) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 1157509776159227918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295513) (lf 7305712378589747757082) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10551960982613844549658) (lf 927836086473162787) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 4228309023) (lf 8855274917277769089064) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 801732003941990438) (lf 16980353237) (lf 16980353237)) (node (lf 17114816759) (lf 7305712385186817523750) (lf 17114816759) (lf 17114816759))) (node (node (lf 128104447402149) (lf 1144052852273938467) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874311) (lf 8855419039062914973748) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892551) (lf 1157562559697469558) (lf 1892551) (lf 1892551)) (node (lf 3195173) (lf 9224317903835385970762) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112710479093893) (lf 3195235) (lf 112710479093893) (lf 112710479093893)) (node (lf 11363464596172608782372) (lf 7600770212876601507868) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027399313) (lf 9150666037728258162766) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867061) (lf 8560036925811680657422) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429708423) (lf 711647908310794256) (lf 14429708423) (lf 14429708423)) (node (lf 16711622809) (lf 8043600158137004769310) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 1098966829294845966) (lf 14564368537) (lf 14564368537)) (node (lf 2056315) (lf 9076707896060143026202) (lf 2056315) (lf 2056315))) (node (node (lf 1319065) (lf 918841538581725238) (lf 1319065) (lf 1319065)) (node (lf 516157) (lf 8043744278822639026216) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 891810593559330866) (lf 14967070935) (lf 14967070935)) (node (lf 3195139) (lf 9076707902657212792870) (lf 3195139) (lf 3195139))) (node (node (lf 3020201997) (lf 6420178585559972954128) (lf 3020201997) (lf 3020201997)) (node (lf 58829174317131) (lf 9150566945342316298294) (lf 58829174317131) (lf 58829174317131)) (node (lf 136905372803301) (lf 8559982881516640485388) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506479) (lf 9224480056511715786868) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9961593105864873598986) (lf 3441009) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443187381) (lf 7379481341585722294300) (lf 16443187381) (lf 16443187381)) (node (lf 1089990970954113218) (lf 9372081016405773746266) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040563618513108) (lf 9224263827654508593166) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 50029859676187) (lf 1143993478645309456) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845889723) (lf 9150485867354883948574) (lf 16845889723) (lf 16845889723)) (node (lf 138003542139083) (lf 909811795781828634) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204713140411) (lf 8560036937906308562980) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 125906229502117) (lf 981894683016511560) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 8043699245025388494892) (lf 1450145) (lf 1450145)) (node (lf 1827033) (lf 1157552660871446598) (lf 1827033) (lf 1827033)) (node (lf 3211529) (lf 9076689894855773044786) (lf 3211529) (lf 3211529))) (node (node (lf 11879702695) (lf 9297969740255699828752) (lf 11879702695) (lf 11879702695)) (node (lf 1679437) (lf 9371864826031473524794) (lf 1679437) (lf 1679437)) (node (lf 8255266891) (lf 8560036924712169029644) (lf 8255266891) (lf 8255266891)) (lf 3506491))))) (node (node (node (node (node (lf 1597573) (lf 3473729) (lf 1597573) (lf 1597573)) (node (lf 1433767) (lf 8043618164838932889616) (lf 1433767) (lf 1433767)) (node (lf 663629) (lf 9150548933142830039098) (lf 663629) (lf 663629)) (node (lf 8389484589) (lf 7453286323483111211020) (lf 8389484589) (lf 8389484589))) (node (node (lf 113811198697607) (lf 3178869) (lf 113811198697607) (lf 113811198697607)) (node (lf 1499191) (lf 8043600157037493141532) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 88521021857818) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298276040562678857908) (lf 9224281842053018107918) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 50031738740763) (lf 878304192388087836) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845856923) (lf 9150512888952648220702) (lf 16845856923) (lf 16845856923)) (node (lf 138003676356811) (lf 1157552657918656538) (lf 138003676356811) (lf 138003676356811)) (node (lf 138005018534075) (lf 7453286336677250744356) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1026919682362613892) (lf 927853678659469347) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1663171) (lf 9150512896649229615148) (lf 1663171) (lf 1663171)) (node (lf 1810641) (lf 1126008769299300422) (lf 1810641) (lf 1810641)) (node (lf 3244301) (lf 9076707909254282559538) (lf 3244301) (lf 3244301)))) (node (node (node (lf 145138219417616) (lf 3162443) (lf 145138219417616) (lf 145138219417616)) (node (lf 11879702697) (lf 6198817661073102192664) (lf 11879702697) (lf 11879702697)) (node (lf 14027448523) (lf 9371864833728054919240) (lf 14027448523) (lf 14027448523)) (node (lf 15503843503) (lf 9224317869750525509644) (lf 15503843503) (lf 15503843503))) (node (node (lf 114910844559501) (lf 3539321) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282388647) (lf 8043735265026314502172) (lf 12282388647) (lf 12282388647)) (node (lf 14564384979) (lf 909804099200434188) (lf 14564384979) (lf 14564384979)) (node (lf 135805189939383) (lf 9002749782979330211866) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 85837127663781805736280076) (lf 981871586225446942) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 8855220874082240544808) (lf 12685058221) (lf 12685058221)) (node (lf 6241820749) (lf 909817295487451172) (lf 6241820749) (lf 6241820749)) (node (lf 1153060609606975676) (lf 9224281854147646013476) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1035927981531652230) (lf 981902372551442467) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127008023109831) (lf 9150548926545760272430) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 1157552661676752978) (lf 1990851) (lf 1990851)) (node (lf 3277083) (lf 9076743949046417866822) (lf 3277083) (lf 3277083)))) (node (node (node (lf 42334217805837) (lf 3539287) (lf 42334217805837) (lf 42334217805837)) (node (lf 133603213615283) (lf 8043699234030272217112) (lf 133603213615283) (lf 133603213615283)) (node (lf 7583965261) (lf 9372081006510169096264) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 7305649321597894688782) (lf 16443662547) (lf 16443662547))) (node (node (lf 116558702772356) (lf 3441023) (lf 116558702772356) (lf 116558702772356)) (node (lf 8120639529) (lf 7379481342685233922078) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 801729253887852558) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 9076599809669085937690) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 122606218076303) (lf 1144008871808172067) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819325111) (lf 7600959370658021179432) (lf 12819325111) (lf 12819325111)) (node (lf 1826911) (lf 909818394999078950) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 9076599816266155704358) (lf 2105473) (lf 2105473))) (node (node (lf 1044931881915957412) (lf 7600743184681767469072) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 860233) (lf 9150422830154240180278) (lf 860233) (lf 860233)) (node (lf 1908841) (lf 7305550241306580729868) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 9224471026222716846154) (lf 3162407) (lf 3162407)))) (node (node (node (lf 918828891648401540) (lf 3178857) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740197) (lf 9150296715071022415900) (lf 101716973740197) (lf 101716973740197)) (node (lf 185823237144659) (lf 9372026969911710318676) (lf 185823237144659) (lf 185823237144659)) (node (lf 1675405039931916340) (lf 7453286324582622838798) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 117659959279768) (lf 810727101253836816) (lf 117659959279768) (lf 117659959279768)) (node (lf 67624193450035) (lf 7379535385880762466334) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626206978075) (lf 1157562552718147598) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732002875) (lf 9224317877447106904090) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1351717) (lf 918841538850160698) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 9298140890235679752232) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 1157540564901183538) (lf 17114587351) (lf 17114587351)) (node (lf 3285391) (lf 9224317884044176670758) (lf 3285391) (lf 3285391))) (node (node (lf 11611185293) (lf 8043492064049366286352) (lf 11611185293) (lf 11611185293)) (node (lf 58829174300683) (lf 9298276005921082507318) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803241) (lf 7305649320498383061004) (lf 136905372803241) (lf 136905372803241)) (lf 3309875)))) (node (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (node (lf 11745419407) (lf 9150485859658302554128) (lf 11745419407) (lf 11745419407)) (node (lf 121509793849485) (lf 9150566947541339553850) (lf 121509793849485) (lf 121509793849485)) (node (lf 7583932461) (lf 9076599801972504543244) (lf 7583932461) (lf 7583932461))) (node (node (lf 927837190414786694) (lf 3342709) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 65424633258023) (lf 7600896313666168111132) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443416787) (lf 1157503178955145228) (lf 16443416787) (lf 16443416787)) (node (lf 66528440148023) (lf 9224317870850037137422) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008792731) (lf 981870486713819164) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124061) (lf 8855419026968287068190) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 1157560354500165658) (lf 138003407855771) (lf 138003407855771)) (node (lf 1135045111048782010) (lf 9076599815166644076580) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 10846928735012546469922) (lf 1080976068271767587) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 178126521466952) (lf 9298140892434703007788) (lf 178126521466952) (lf 178126521466952)) (node (lf 2105561) (lf 945866983227408458) (lf 2105561) (lf 2105561)) (node (lf 3211535) (lf 9224317890641246437426) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006739467) (lf 3293515) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 7600770210677578252312) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 9298086864632337252424) (lf 113813078204559) (lf 113813078204559)) (node (lf 131956832059566) (lf 9224479999337111142412) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 936845490254913676) (lf 3244411) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16577454263) (lf 9298140883638609985564) (lf 16577454263) (lf 16577454263)) (node (lf 14967038163) (lf 1044923633632083980) (lf 14967038163) (lf 14967038163)) (node (lf 9150697582724241866934) (lf 7305658335394219212826) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14832345243) (lf 900827139132686376) (lf 14832345243) (lf 14832345243)) (node (lf 16980091053) (lf 7379517376979811090472) (lf 16980091053) (lf 16980091053)) (node (lf 6241755165) (lf 1157552658589745188) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 9224317882944665042980) (lf 2089087) (lf 2089087))) (node (node (lf 3288670247) (lf 1117012562409111587) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 9372062977818008420398) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547813) (lf 1157562557281550418) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 9224416980828165046342) (lf 3440925) (lf 3440925)))) (node (node (node (lf 81000834017453136398098442) (lf 3408225) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 133053122248883) (lf 6198817663272125448220) (lf 133053122248883) (lf 133053122248883)) (node (lf 14027448521) (lf 9371927886321861476428) (lf 14027448521) (lf 14027448521)) (node (lf 16577880243) (lf 9002749776382260445198) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671562887) (lf 107212047671312) (lf 10671562887) (lf 10671562887)) (node (lf 12416639129) (lf 9150368773764572102686) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 909815644944941070) (lf 8120901657) (lf 8120901657)) (node (lf 136905775456441) (lf 8560181047596826542106) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1318945) (lf 1135002771930857507) (lf 1318945) (lf 1318945)) (node (lf 12819292335) (lf 9298059825442386935848) (lf 12819292335) (lf 12819292335)) (node (lf 6376087583) (lf 1157552658723962918) (lf 6376087583) (lf 6376087583)) (node (lf 1056881) (lf 8560181054193896308774) (lf 1056881) (lf 1056881))) (node (node (lf 12550791341) (lf 6862891436130552741904) (lf 12550791341) (lf 12550791341)) (node (lf 118761216090310) (lf 9150485880549023481910) (lf 118761216090310) (lf 118761216090310)) (node (lf 66527500509225) (lf 9002650696090946486284) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 9224416987425234813010) (lf 3326247) (lf 3326247)))) (node (node (node (lf 25839664226315) (lf 3178861) (lf 25839664226315) (lf 25839664226315)) (node (lf 12685058227) (lf 7379454319987958022172) (lf 12685058227) (lf 12685058227)) (node (lf 133605092925651) (lf 9150666042126304673878) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 9076599803072016171022) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1261056277933719577) (lf 918813493921341456) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 11585104751533025091610) (lf 7896044219945569435678) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 50033349713947) (lf 1157516374034399258) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827243499579) (lf 9076897047244492931098) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1315079681179164706) (lf 1135009369000722467) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1548473) (lf 9372026945722454507560) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 1157560356110778418) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 9076897053841562697766) (lf 3350935) (lf 3350935))) (node (node (lf 1433647) (lf 7379454313390888255504) (lf 1433647) (lf 1433647)) (node (lf 12175328513094859710474) (lf 8043681238323460374586) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 9150666052579048063144) (lf 9002749775282748817420) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3506485)))) (node (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 3288719377) (lf 9372026932528314974224) (lf 3288719377) (lf 3288719377)) (node (lf 990906280989769868) (lf 9298239979323086733370) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1639371844128178220) (lf 9002902897670079692812) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 1140973581) (lf 3309943) (lf 1140973581) (lf 1140973581)) (node (lf 11437512784544570728498) (lf 8855274910680699322396) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 48934106587207) (lf 1157515273583230988) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684412239320891446) (lf 9076897040647423164430) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 102265185861787) (lf 783713199668355102) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107765) (lf 9150666011339979096094) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 747687708901818404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084797) (lf 8560181053094384680996) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100617059377319) (lf 1144026468625399884) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630279) (lf 9150404811357684154414) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 1098989370558283850) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457297) (lf 9224480020227832070194) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033287691) (lf 3490127) (lf 5033287691) (lf 5033287691)) (node (lf 16174686353) (lf 9297870665461944008728) (lf 16174686353) (lf 16174686353)) (node (lf 13893165199) (lf 9298122893429356281928) (lf 13893165199) (lf 13893165199)) (node (lf 7584161873) (lf 7305604285601620901902) (lf 7584161873) (lf 7584161873))) (node (node (lf 12147957893) (lf 3391869) (lf 12147957893) (lf 12147957893)) (node (lf 3825655861) (lf 6862945487022662680606) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 1157560353560641548) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440393833) (lf 9002758790178584969242) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 34636696870927) (lf 1116985074618007587) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 7379535391378320605224) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 1125990077601628196) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186634616894) (lf 9076897052742051069988) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 89464347826477860678582308) (lf 1135039055815114787) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1646665) (lf 9298077846437966217268) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1157562558757945448) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 8560235117180634153034) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112710479126669) (lf 3514795) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538661834789) (lf 6715326497336932417564) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948557) (lf 9298276018015710412876) (lf 16174948557) (lf 16174948557)) (node (lf 9224480056519836713138) (lf 7305658328797149446158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429659271) (lf 119859854393379) (lf 14429659271) (lf 14429659271)) (node (lf 16711622837) (lf 8043591150937750011934) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 1157540562485264398) (lf 14564384921) (lf 14564384921)) (node (lf 9445854497302812229816) (lf 7748542322750639390746) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 270353) (lf 981883680853491747) (lf 270353) (lf 270353)) (node (lf 17114325167) (lf 8855364989270316662824) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 1157560355305472038) (lf 8523604047) (lf 8523604047)) (node (lf 2105585) (lf 7748542329347709157414) (lf 2105585) (lf 2105585))) (node (node (lf 1523884) (lf 8043483056850111528976) (lf 1523884) (lf 1523884)) (node (lf 127557846040777) (lf 9150512902146787754038) (lf 127557846040777) (lf 127557846040777)) (node (lf 1621361843598065704) (lf 7305604284502109274124) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3408175) (lf 9076897090125446414440) (lf 3408175) (lf 3408175)))) (node (node (node (lf 43433863667727) (lf 3309933) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443154611) (lf 8043555121041219354652) (lf 16443154611) (lf 16443154611)) (node (lf 981902380739748034) (lf 9298239996915272777818) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139104664461525) (lf 8560181040999756775438) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 1080943082922598416) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 9297996769550045495326) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439179) (lf 1157533966220705818) (lf 121510733439179) (lf 121510733439179)) (node (lf 13946297033705294348346) (lf 7305658340891777351716) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 125905692598437) (lf 954873077803057187) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515697) (lf 9371765739143089799212) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 945864784204152902) (lf 1056857) (lf 1056857)) (node (lf 3514795) (lf 7748524321546269409330) (lf 3514795) (lf 3514795))) (node (node (lf 1360113478899384334) (lf 7527046280379342618640) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 113263389532354) (lf 8043699252721969889338) (lf 113263389532354) (lf 113263389532354)) (node (lf 9150666052578913616040) (lf 7305658327697637818380) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3522871)))) (node (node (node (node (lf 2751668241) (lf 3227975) (lf 2751668241) (lf 2751668241)) (node (lf 3288670225) (lf 6862891440528599253016) (lf 3288670225) (lf 3288670225)) (node (lf 43435743043599) (lf 7600977402648716738632) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114734767) (lf 9002920912068589207564) (lf 17114734767) (lf 17114734767))) (node (node (lf 5435957263) (lf 3424633) (lf 5435957263) (lf 5435957263)) (node (lf 12416639143) (lf 7527172387765978988572) (lf 12416639143) (lf 12416639143)) (node (lf 12617996333166656897094) (lf 801729253753634828) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204444672183) (lf 7305649328194964455450) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 119859250970779) (lf 927828389891694622) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107381) (lf 9372062969021915398174) (lf 12685107381) (lf 12685107381)) (node (lf 6241869909) (lf 1157522971775352868) (lf 6241869909) (lf 6241869909)) (node (lf 8389566525) (lf 7748542328248197529636) (lf 8389566525) (lf 8389566525))) (node (node (lf 819750800968704134) (lf 981901273039798307) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 179226167279687) (lf 8855337970971087274030) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990885) (lf 1157560357721391178) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 9076707920249398837318) (lf 3424537) (lf 3424537)))) (node (node (node (lf 42332338626571) (lf 3277139) (lf 42332338626571) (lf 42332338626571)) (node (lf 1378131176279400482) (lf 8043618169236979400728) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 5436465225) (lf 9298239987019668127816) (lf 5436465225) (lf 5436465225)) (node (lf 16175145137) (lf 9002704740385986658318) (lf 16175145137) (lf 16175145137))) (node (node (lf 14295474309) (lf 3539325) (lf 14295474309) (lf 14295474309)) (node (lf 3825639465) (lf 6862963501421172195358) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 738678859104550926) (lf 5973401685) (lf 5973401685)) (node (lf 66528440295481) (lf 7453286331179692605466) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86441664369572614550798350) (lf 954857684640038947) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 9150422822457658785832) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 801732001794506790) (lf 14832803997) (lf 14832803997)) (node (lf 17114816703) (lf 7453286337776762372134) (lf 17114816703) (lf 17114816703))) (node (node (lf 128104984289445) (lf 1144052856904466556) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745223) (lf 9298140896832749518900) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892519) (lf 5682236762817187397644) (lf 1892519) (lf 1892519)) (node (lf 3227941) (lf 9003056054142271029322) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 7822131141761518780444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948497) (lf 9372026966613175435342) (lf 16174948497) (lf 16174948497)) (node (lf 66528305913909) (lf 9002758783581515202574) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905055) (lf 878288798419763216) (lf 14429905055) (lf 14429905055)) (node (lf 9150418326558640242840) (lf 8855256897381701435422) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711885001) (lf 1157559254183215118) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979499) (lf 9224281848650087874586) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1319057) (lf 927841584031383587) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 8855401018067335692328) (lf 516153) (lf 516153)) (node (lf 14967070927) (lf 1157533967831318578) (lf 14967070927) (lf 14967070927)) (node (lf 3219847) (lf 9224281855247157641254) (lf 3219847) (lf 3219847))) (node (node (lf 11068316686594672459788) (lf 6862900443329807499280) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 43435877294091) (lf 9298140897932261146678) (lf 43435877294091) (lf 43435877294091)) (node (lf 132506789388489) (lf 9076491715581447454732) (lf 132506789388489) (lf 132506789388489)) (lf 3162419))) (node (node (node (lf 96216999387271) (lf 3457393) (lf 96216999387271) (lf 96216999387271)) (node (lf 12685058213) (lf 8043564128240474112028) (lf 12685058213) (lf 12685058213)) (node (lf 1744981) (lf 9298276037806919712880) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618513076) (lf 7748542316153569624078) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 32437539397643) (lf 918817891967852568) (lf 32437539397643) (lf 32437539397643)) (node (lf 138001528610971) (lf 8043699237328807100446) (lf 138001528610971) (lf 138001528610971)) (node (lf 121510733373595) (lf 1157536165243994138) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067032763) (lf 9002758795676143108132) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 125906229436549) (lf 1080973869248479267) (lf 125906229436549) (lf 125906229436549)) (node (lf 2105521) (lf 8855355984270085161004) (lf 2105521) (lf 2105521)) (node (lf 1827025) (lf 1157559257941311558) (lf 1827025) (lf 1827025)) (node (lf 3293449) (lf 9224263847445717893170) (lf 3293449) (lf 3293449))) (node (node (lf 11879702671) (lf 7379517363785671557136) (lf 11879702671) (lf 11879702671)) (node (lf 44535388921869) (lf 8043708259921224646714) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389533803) (lf 9002758782482003574796) (lf 8389533803) (lf 8389533803)) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p40640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172459e4c1d8c9a4112372c7530ea2422460986e51839422637586df18211d7e3a9875120d61d7a3f1c7e30739421642588228edf1f3c235876f1085420e81387c6983f1d5c3aa8c1ea09f000c3b4c76b0ed140ce3b787ce8ecf1f3c1d087638ede20923afc1630eae1d543a987510b1216043b1864b0b761c2438590450c561aa435584e305c2145420e8495050e10b43b38243209a1f846bc875f103a0e823b3cd6720fe357a3b1c18b0eae1d4c3a885890b020e041bd836d05661d8c2ce859f0c5618b4384870b03de0b84106814d0ece40cc84190430a291e3e456878e8ecf0db43a887570ec61674316820d03160dec1598d6f1a1e338c01a858106da0e040a687530ea2167c38582e10e12138c3ab859d0c56058c8218dab209e1d9c824c7650005410e2c985810a1610ec430c4b3003603aa3b1c1630eae1d4c3a888610ec618ac31885a30b6607bc38582e1041a20ac1478d0f19c636cc01a81b30322410c3e4503f88fe0332631c41f18c520ae0b1903f03291d8e430818b06da0dec15981630eae1d4c3a8841d0ec61c3438482e10b46194431681ef041a20ac8198dab1a1e360c671842d006a367c2778c628ec31d84001503382c60a3c819902c905740f4842828f205a412441550859a1e338c01a8db3210e058c831c81d20871d7c3aec75d000540f60b187570eaa17b42f783b703520e745f1c1910fc7208c42587cc8ec71074430818b06da0dec15987570eaa138c3b1850b085a1f8c5f18dab207a1d7c40e839d076e0f046d985b30bd940f63aa8753107611a423f84851b72191433e4be382c61d5c3aa87530ea20a3c415875f0fc2090c170870b0b4618b40f781950f9a1dac41183a1073a126c1db85ed0772369a415c1630eae1d543e4881d03260e841ce81a909360edc5c385f71b4d1f8e0b187570eaa35e46c1828f105640b43f187e11afa1d7c2d985ef0f9206a40c9482b82c61d4c3a882e10e1619140ec8d7f03de410c0ca87670f951f8e1478163205a1f843af87c920c51d8e271841d10c2062c1b6837b05661d4c3a885930b12160428a83890ca21c2c17085a90b7a16cc21d8be31b0633dc6ba8039205a1f8c3b1882b21092f8e5f18d0f1a0e0a3c8438163207a20725f1c4e317c6367c6d9803921112f8e0b1902d051e1f843f1875f0ec61f2440e87a503260e841ce8495170e365401c8013021a04d40754b878eae1d542e685cf17c521863a987510b1216046b78cf310c2191438484e3170e420c28a8d63071200e42d485bd0b66422c6b45083883a138c285842d2106359a5c3c7530ea22184322870909c61d546b781630eae163c2c0862b0c6216f42d981ef041a357c6b48cc9170e142c6b384bd093611ac41d875f0f9220740c8839f183f17342e78c6e970f35a46af85930b1e16246b1841f079a10441dc8401183d21866b78cf302c61d5c3aa87530ea235ac4308d6707121944384870b09c6142c6b180390b5216f42d98d5f1ad21adc8458631039e0834664841f203e2e1c3078c5ca117357c6b1841d21134214414875f103a421e1e0839ca10b17ec1f948619ad635bc3a98751210e421438485a710c1421623085890b02138c8428514a10f11846b787570eaa1d4c3a8858f0b0218ac31885a30b7a16cc3858d5f097a35a40e7849b0d6e31bc5c5860d18e5421620e842d2107357c840c49b20ff0e8483ec46b20f72074456883a90c3058c3ab87530ea21c3438485a30c5a073c4304c638bf63fc25c4c893105521866b587510eae18ac2308d6f0b1e16242c08493090a21842cd85fb1ac610b46af84bd0936318c3018b88a0f300c483bc39520eb203c3ad87598eb2000a430c85b10c21d6c3b3880f107e11a42339071092a126c1fc8d5f07fa006c1c683b7076541ce0f38188a05b058c81650719ac613bc679506f8c1a2dda836c76720551f163b787c4a0d7194c834c3030e15419e80188389fef000c7fb8170a0cb030c00550638366064a830c28f20bf126c826505d9096210282cd0590b35416e2cd846920b3218482bc87b107d41560088188a0a70f041cf50438eaa1d4c3f2883f047e410c23450518b361f24456885ca09f1d543a987e5107e0904234825508fe1a042428db8a09b11ac121904b9082212c3f35049915a1f82823c163051e406e2cd901b048541163aa8751096a1aa2821c65f208319845f3503f8f9240f63af87e1048540ee00880cca073035c00550378b3a1d5c3aa85930b1e16dc1e785f6a06b00440055033832a40c67f387e0a05f08fc3f0875f0f92064a816c28f048540ae430859aa0531f7c813c8ab0f75409603f800aa047408480d859aa0430964120478391561e0a80fc5fb201d3fa67f4882aa03b090480dc861203321ec3f25017802207b280ac0031056224c3b04baf8d222eba630c6910d1e3182809c7550ea609d433f4ff19fe20fca417c84b105d34a669481ad1b29404620083f0a01f3fc41f8500d802e002a7f8cff11055402e1f990098742401e7f98828a00b209c801c8ab101d40063aa875109621aa27ffc0b900153ff6009800a9ff709dc33f4ff980063fde3dd88ab0eb13fd642e8ff3915a20727f8c7631fdf217c2cd4fed896611f27f5c60f0c2231da7f4c89310bd3f9e45687c89fcb1d5c3a882070c593f8e0b181949fc3170c355423d82ca08f27efc165047d) (ReplayFast.packedGroup 6 0x34bc2ed837506fe07b44cb800d001600640d58d4e976308fc1bf837b03992e167fa859a96ef17b4545c5a30cfd08fe11f87550ea231643ab8c550b962d542e48c270b8e164c2c7837f06f60f540e585c51fc920fe2c9858f06fe0dec86d45db8ea21d5c62a87530fd6316a12fc5af0506415211fc7510ea6316c3ab8c5504be2ee4545823f0ea226543aa8c590ea6316c3ab8c550bee0edc41f865b0bfe176c2cd4b358ea61d441478dbd0e160c1c3af483f847e1d5c2d687550bde1d4459a825f177220fc1398d6a966b1d4412f828317712a2e0b987eb8c1a2e123f2c5ad0eae1d542dc81bd0bdd097e3aa87510ea6316c12a823f0b5a26543ab8c550bfe097c33f85a30bda166c1db82550ea61d54340847f0bb7216c265c75b101e0e3212fc7510eae31543a98c5b0bfe1d5462c82c3062e197412a823f0b5a059c4ca87471516097c3f58771113a1b142658c270022166c0c385db0fc92a2e11f87550ea231643a98c5b0cba1d5c62a85ff132a20fc3f2859a907f08e41bd836d0b7216d46a98db905660a3c3ca47e590b61d6c4078755047e16b43ab85ed04cb0edc1c8423f8eaa1d4462c875318b61d5c62a860d170a08fc2d7817d1b6219745dc423f8ea21d5c62a875318b617fc4ca875518b209946d8865d0e2a196c6db8a8b0ca2194c3258da71ad236cc83687e5107e08fc347846695171d4c3a8870b05c20c0c2cd901d1ad109963a9875504ca44ea38dc85b0b35099632c87510ea6316c0b3875518b219143238db705061c6c5dc868108fe0b0c6d38747072a099440787eb0eb61dc441c889d08ce130c3624a3b806628062cd8fe907dd21fe3ba887e8d0f2ff43748c4e8bef17dc2ce85f48d031a1c2cf868092cb003c005489f86fe0dec0e547958ea21d5c5f2875317d641bc3a8875717ca1d4c5f5860b17aa1d443ca8a3b22a22f44010914314011e5644f87510eae2f943aa8be922a22f442e484cb0ea62fac3a3837f06ea2cd44b280bb016a2ec4545831705861b143ca889d03da1dc40b3910892cb227c3a8875517d21d4c4b28bea966b1d443ab8be50ea641bc5f549658cba25923cac03b0ea21d5c5f2875517d245445e885c909961d4c5f587950c16280402c8bd492cb02ec5d8489f8ea61d445f5875517d22f643ab8be522a22f442e489650b2616241bd860b17aa106c01d860d16ee016402f806114022a2c44f82c705862cd45d8800b0032445a8aac7570eaa1d4c2d5867d0b4617b28a8c7510eae2f943a98beb22a2182c5ea5153801a453a8a8c7510eae2f943a98beb12ca164c2c785890c1a2ddc20d83cf00be453e00d800a95cb003400547958ea61d445f5831d0a621d5c5f2844b0446055c3aa8be90e8e0e043ca489f8ea61d445f5831d0a621d5c5f2844b0446055c3aa8be90e8e0e0432d84c70f2b1b1444e889f0ee21dcc3d6879510a2049c051857901ee04e4035910f15c9453600e85c52297081c0d351498032002a8a3d003103545162798d92916f22e445b51438b260e041bf9142a06f40dc2f7514380b202ba8a0c7c3227f212c40b47a38ef21e8a89ec173038944ee141867ea273166c40791379156216a89ac37506da1d7c184511f8ca2447a899c653060a094a898c59f04a544be01b83eea25b16bc809c64920251d96001883f10f61d92895c5bb0c5544a63ab87530ea218ac2d1870aa24f16f4888512582860462591c5cb1645448e01587c70ef722ac3bd5121a0a2065288fc7530ea21c24287875e8ec71f3c3b1839ea23b12cc888511b8036444288cc7510ad6165a88bc22d02e6070a88ac74d098615242bc5113a1da2012888c385076943ae8758128a1c7072c0e4822d21c5443e1b685810299443619681d6a21715e439b90df1099440e0ad8539220544263f58264a20f056c1918347070543e687c8514a20b16b40c351038abe165a320c75708b61902880c199038543fe3ab8640a1fb0fd421d50fb90060d8a87cc47708f2194428c50f787ea105a870d0e106c543d60b981cca1e70e141d2800a8d63089c0e846ad8d5a168c35850f18c9e0942877c77910b143b63b9889ea1d715e43d688b9109d1f4e45c87d2a1ab0ccc86a50e982b6150c030813290ab1ddc42a8578a1cf15f421d50e58b7618b2871c5af0311438640090df9186230286ecf2f09de3c9a86ac30b056e08ec1b190d504b9436e0e5801d07a9436613290d786c643563f588b9100542ce00e90b2a1a7043441e87a591261e92868c20303b1433e3298252a19b05cc0f650cb8bd61b6a864cc97192a0e0a863c34703b1431669b8d3907051fb645087eca187192c2d450c18c8a16a285fc173064e0a1285ec5b90b5142ee193822d070542e62a0872ca16f007400550b584f206ec0c350b38b8a069a858c27304a142be13980c4a15b194c2d450ab971220f2854c31d2131429e2dd85a88f23224c3c850a5870e0fea851c273049d428639e85bb0d651fe646187f8a13f0c0c0ec43ad870a0eb284ec7490aae1cea84dc7490e7542663a5853106c604a4401909791721eb284ac74f0c760d8c43f8881100d424e41e9091912622ba847c1e700c542362d785a89067230c419486f915621ba845d0510321422642e859aa08b16ec3574c7d89e2420259ec59307020dfc02c80aa8dcb1d4c3a886e50dce1bb43788c7c966f1d5c3aa8b3f166e)) (q (ReplayFast.packedGroup 6 0x2743b887ad0ea6320c18e85310b12027c021841b0fd5027e0a98128813b1d443ab81530eaa32043ce809d1496133c16480ee813b015c3a887570b260e041bf809d015e285a04ec7510eaa1d5c640880318e2130c42787b70ea6320c29881530e8e02741af82bd0f2a034458d85550af2027c0a0409d913a1d443ab809d17821d54640880318e2130c4dc87470fee02dc360868f0f2a214e06a800a90071d443ab809d17822274401875319060c740a980570eaa32043a3859307020dfc06980d916361e5415e833d06c61fdc05d80af18ce285c263821f04361b145b78b910b8e214a04ec7b70f3a1d443ab815300ae1d54640859307020dfc5458a4b175a15c42618c7101a6036458d8795067a050403580ab142e1d443ab875519022eb42618c710ae21e745458a4b0586200c3db875319060c740a9874701a6036458d8795067a0d8c04e8140975b1d443aa875719020b0c3a98c830cba1d1c44e86c50b8e1d443aa8757190226e41bf837b175a2d540e581cd003240d25d6c5930b1e0f5a545c2c302a6133c077483f82aa14c45f448059a0e1adc687479f801a079c0c2477791421e7a3b9c59307020dfc04180ac8eb720141b140578ea21d5c0068057189d178e3ab87510b7a18b2296c4370c610306889836281431d5c3aa875106fe0dec2d985ed0b5a440431640578ea21d5c0508a4b0ea6320c1bd8057063a0c5c18d8ab317822e4402a8a170042007c6208b6f107e445c0b985e3003a1d6a02bc7510eaa1d5c64080a114960b24267875319061d1c3b985310a5214b45598c67047e030402b8bc1142e19742ed86c50b8e008400f8c41107e2dba2edc155114a1ddc2ed47738ea21d543ab8c810142292c16484cf02aa00ec3a98c830e8e164c2c7838106fe0dec00c8013003603bc056879d0f3e285c3b887730f5a20144288be9156604ac8878b1b18aa15e42ac855518be31c40708795067a0d8c1e7821718822a2c5d68a190386189c2d685ec98ab1d443ab859306fe0e040568a170b1e11241e78c40814300ec3a987510eae320c3aa8c810e8e164c1c0837f18aa033c06a80d700262f9458d879518e202b45598151057a0cf42618555142e14c418e90a9014243aa62ac00d0eae1d44627c9b900151fde3a987510eae320c3aa8c810cb6197463380bb17811de63bc87f68fe3230c3f84be58ea61d443ab8c830eaa320405a8be518ce196c3a887550eae320406a80d70f2a1ab4638868f1b71309e45287a190ae1e825fec7570ea216fc107862c97d30c740944bd98eae1d540d485cb0bee36c25aac7570ea22f642e48b5497b31d5c3a88bfd1881214e1bf837b21e91dd62bc80a30eea214a5eac7b510991e5e3cf88a110a11dd63ba87968f6b230c3da4891915a22425dcc2eb20352dde0b081651a3d265e3aa8751132d2dd63aa875106f60db415986430b82265e25d86a892cb058c817476b847e1dac4cb8a190b1e164c1e7896494330f1c5ec49978b1e164c1e787570eaa1d4c2d585f70bda1d6c2d1913a92cb1d5c3a9875117d2311a3b5c7570eaa0e1450c85ab0b6e17bc2f681a9076e1dac4b2480f8eae1d4c3a8899716ee320a3b5c80f047e1dac1418ae506fe0dd40f6899717251dae0d4880f0eaa1d4c340847f02ca08fc3ab87530ea2102c3b58ae5206a325a4b2cbb9101e08fc2058b751942259468f4bb98eaa1d4c5dc4b7582c2203c11f87570ea61d445ba847f0ed70e4c40b876b0f8605b4307861119052dd63aa87530d0209dc2058ae5194128661c2880f047e28645ba80b700152dd63aa87531ffe1a025aac5cf16dd29362d7818694330e141bf837b143240d40e64a198b26163c1eb87530ea22a2c3058c47149a00945ba480f901e28645f28bd5047e0dfc1bd8b550032072a5aac5930b1e0f5c5aa4bfd8b962d425f2c7550ea602d40598680901f28642c9858f101e006c1e74bd580361d4c3a88755190a1d5c64185930b1e0f3c4078be5188d286650c80050eae1d543a985930b1e0dfc1bd8bd5050616bc33f8187003600642d181cb17d70f3c2f64bd5800a08fc5ea806517252f563a887570b260e041bf80ad00fe02043184b938ea61d443ab8c8306fe0dd40f68b778c1e2e4a50cc005047e1d5c3aa87510b26163c1c0837f06f6286406680190506070c00d8013079e02b48aa8beb0c16320250cc23f17aa28624cbc7570ea2265a50cc019000a1d5c3aa87530b26163c1c0837f0036004c1e780ad143216ac5bb4a198b1e164c1e787550ea20dec8718beb188a2dcc0118a1897d7163c2c983cf0eae1d445f58be516de008c50b4beb8eae1d445f4c60b18812f5611f82830cf602ec00c8bd497cb17245ecc3bb1af92f563ab87550b26163c1bf837b03862f5481b83d697ab0dec1bf81c316ab182c545c7570ea2292c5b780251881265e30586111721203e2d587570eaa1d4c8aa85ed01822a2a3adc7570eaa164c2c7837f06f6070c1e785b90bd9176e3d080ee847f176c3a8823f06f62d544cb837f2292070a2edc7510eaa1d4c62d87570bb617dc1db8c550722203c3ad885b0bfe26542cd4bd1872a45040b74bb98c923fea5d8c20503451e6e3bc879a8fd70dfc11f87510ea6316c3ab8c5506ea1faa5aac23f0ea21d4c62d875718aa0dfc1ba800d0fd707b43f545db847e1d543a88c590eae31545d88b550b96) (q (ReplayFast.packedGroup 6 0x31d6373859a98d317e42cd4b5d8b762d72605c05303d92ef63ab87550ea631dc5b18bbd18ea19746d847678ece3f8a604c7530ea230e461886e1186d1f8e3f18fe296e71d4c3a88b7318aa302c3708c0896bb083466681d9060216040ea858f097a1d5c3a885b30c62316420e843316ba362c6a28d7919ee35d40b184f1007217f47f84b5d913e16042c4851719ae2d746338db31b56367c2768d57196e079c69a83b918bf06b45a54b5d913e1d5462f8d4f1a9a33bc5af84f118d2172c5ae4c678eaa319c24d8da71a062d54279868b187b2d8c61e85cd16c932de6ab8d9f196e36ac0b185fd09da00cc7f8500b9a9a31f46774cd79b7a36bc6898da309de4202666c5a50b46333466b847c99c73f9c4084cd78eae1d442c48581041a18c40ec843306021462666c4950eae1d442d9820d190a18c40ec841d08660c046668d8b1a8a35d467b81630bfa00e42798ff0999b16242c08519113e333462f8cef1a9217f401c84f32015317e0b183a1103a22b4414885d19ae2d5462f86eb0b35317e66b8b5502c6166c3a985fd0dbe317c5b34cdb8bfa166a66bcd071b2a17f401c84f307e533366ad8d131b46058c635c0390dd9285e2dd8ccd142e335c671849b205e33125b9c7530ea231ac6024a17979a40dc6628163199a168c2ce87550ea60e042d98cdb16e60c04887905f050e09140d983c10cfe064c50b87cf0ffe21b42eb505f8b46169423c824f1feb02ec0734b738b66336c6718cc50eaa3fd45d48c8503660f045b990598d162d3281bcce3199a331424a902f82c61d542d98c8519b606cc1e0876317522d543468b4c9feb058c2d181d904a607bc1438ff503292ee66af8d8b177233da5e7cd791b1633dc2788bcea037059480d4c3b883a42925b1c7570eaa30ec63a85cf16c52c9e3ab8755164d40761758d069ff7172c5f94ca1802632823b4c59b00061da44314cc9851e32f6175882a979b0db465e8375041a076418485a50702164c1bf80130286002c5e6808a997b16ec6738cc9199a33140b187530b1e16041bd836d0566338c1478795197a3fec25e8cd709362f6c37186df20353fee2d981630eae1d442c985811ff610ec66886310bfa40060f791209ff7058c66d8ccd0b26163c68f84951fea064c0d483cd165d3fd63e6884b1046414c66d4cbd99ce33241ba836d061232f40ec82eb1fdb07bc4154b5f8eae2d7a622c2a701d530566b48d7d1b66027482f8da697e32d546404b6d96aa1d5c3aa8b6d0dc62cdc60a85cf17e12db63ab87550ea62db25afcb5f183e30ca5aac7550ea2015c5aa8b730b9a31127f4cd7f225a348a5d5c8ad107611aa5cfc5cb0b9a2e82593cbab164e173c5cf4d1f8b4a168c66fc50d08f932860a180ea992f168c12946eda0c60e82373c6e70dda02825e7d05908d52f3600680ae965f1d5c3aa8b2f170e2f342e58bce8edf1dbc0ca4b319a9e02744158d68965f1d5c3aa8b31166617245974c858b7a16cc62c4ba98b7e16cc44f4b97a0a2064a5abc6e317b52d1e5ab8b590b922d1a5b9c7550ea22d545b94b958eaa1d445cb8ba90d1a1a2c5ca4ba98ea21d545cb87950d1e2ea2641c0130286024a640c37b06da0acc04e879496c317245b04c6d851e359a635cc6b0dc631b263fc28f224131c6432859a98cf16942d18495093611f46c94c5f8366365262dc00b017a045a61fc49507412db663f8b6d0b9e30fa62cc5930b1e0f525e4c7530f2a2f143708bc898ab1bbc37480a0989f050c08f4c4b8ea608fc5fd86e117ed311e5bc86e3171d31060b1908a93f3309c4f3807713f1309e0398075159530966268c4b0c1a2df2609cff5073919de6128b7b0c1a3082335c66b0cee16a25d7c22f01552e5e5cb8baf174d0f4e22f823701590f461e8858d07a52fa6198872a97cb113487e4bd588aa14d42cb463b8e9e18ea22ec45d01552f063a982d70ce21b5a5d6c64f08f92e4e2bd857f082d2e462698565089e165a5b7c01301152d0e2bc8bd502812c6e0a9830f02060492559c4c501dd14be00891048253055c021852f02512ac63238389091e11ea3cbc2c9099e15e43cb80ee953b192c38547638ec6064a535c20503b10e962e083a4942f337c66d86b719c526fe32a85a8874b193480040a1874a028400885930ea61d442c4841b1726316a050c0a10ea61d444df8ae4874b285c050c01b14d60e940504a6b8ea21d4c1d28a19188d02863ab8755014217da1d2ca6b074a2a2e2c9858f079d29ae3a887570b26163c00d83d50b6618aa3ccc8570f31292e111844b0145285e3a98751137e002a4dcc6430b5622762da85a8901f12cc072480382aa0b2426780ef184e1b123d9c8570f651fde32185a8876b0e142c9858f076a0ebc3f5c5b707ad1dae3b58ab1153a041c535476b8ed62be407e8c128f6f0e1421783fa8f5b0e143238fec8ee3015c3aa87511836172c5a1476b820603ec58a40d1831a353a04ecd4f1b660a3c6b4405780ae162404e8593083502763a887570b260dfc1c08057015e285c04e8ab3137203445b7801f149602c45f2800a81a31d443ab859306fe0e0402b80af142e03443b5875319061d54640877117821974659809719be015c1ba87510eae26e41bf81ed0f3b00447fe477186fe0dd486642bd848a0c22068c80f047d02de298809e813b1d443ab859306fe0e0402b80af142e) (ReplayFast.packedGroup 6 0x11e2029c381142e01ac0ec8301221e07543aa859306fe014c6428b550d1602b450c8ba08173002c05c80e493cb1a445974053942e058c03585a50b4616743aa875313ca32144f98287048a038433f800b00a628645d086b71afe06cc3b140538702164c1bf8053015527ce5aa8a1700d61d541c0859306fe2cbc0c6868d157a01c405689f293cb32145b048c182ea002a39dc5110ebd02f62de85bf01790ef603a807713c902f62dd80bc85c71d5459240d58eae1d545a340bd8b6602f41b6837b0566168c3a987510e8e03545d28b9f077a07643858627174e316444f8bf1165e2db43488553067e32246c18d6f0e760a2446088c310022ce41cc8b5b05c61b8c1b18221169d2d6e3aa8ffb166d2ce65b687550ea62d6c3718b390b9630025d3cd8b183e36f21dec0d5173e02f41de830722692e7e5e58d56877b16cc06a8ba5077a02f41b6837b0566316444f8bf1165e1a446ab8b5f9b7a058c5abc1b316530644593c5f920a103562d9858f0b0212f406a8d4f18b22fb206ac58f0b0212f405e836d06f60acc1de80d50c4e16cc59491290ea6058c62c889f17e22d845938db7013a2d5a59acb351ae52ca62c78581097a02f42d187530ea20dfc1bd8b290e120c1c27191351a8a353c6a6846b107622b440e839f076e072c5af40d58b661d5c3a88b950c62360c6ab8db3083a03521dec5b3017a0db41bd82b30eae1d441ba81ef0c62076420e8b9f06122ca462c889f17e22e9459783bd0d22355a5d2cd7d1b66126c6d343bd8aa60d0c07b8747165e06343488c891b0636ac39d8dbd1182232c4618857109a1ee409e83bd16c604541e08ab896c71d545b143bd8eaa1d4c37084e5169e2dc41de9114973f02f42d187530ea21c2418384e3226a35145a48d5696530b842c78581097a02f462c889f16c22c9c0b28d68964f0db41bd82b30b1e160425e875317e22d846db809d182a1b845ed40bd8b7602f2592cb27173e2ca42e48b2481ab058c3ab8755174a2e9c1d085cb17c502f605e8a0d1b7a355c0b187550ea616cc6d98c85113e2d5460481ef01aa0a1c7f187cf0ffe21945de8b6d0b361b9c36f8b370b9630625decdb3141a36f46d585a30b3a1d543a985890b020c0412285171a1e06cc33f84f116ca2ef206aca0d1b7a36ac2d187550b12160406a82531a6a0c040d685171a1e13c45b1cb6516c530262d98db3141a36f46d58a1700d616943ab87550ea20e042c985890b0207540ec8631060210ec28b910f1a1e0fe42788b3d16c62d942e585cd17412d965b285c916952fb644f8b6097bf0c041294bcb9a8a126c6a64b618eaa2d7c81b4b49a102353206dc715014102f605e85a30b66036c06a90b10b3a0dfc1bd81cf048a072c0c14a0d8b461d4c3a8906881b702f450b806b0b4a1d5c3a885930b1216040ea81d9213e18c40f383010876145c20d83f881ab168c85140bd8b1e160425e85a30b3a1d543a9858906fe0dec06a81ef0b66189c0e280bd03ae0c0c1808517214a28341438245190a19fc06d8c671a8a35f46c58d231afe31dc0d686b716c9036e50b8b4916be35f46a780db1b292d262c085890a2e30246178c30941b285c2c085890a2e0dfc1bd85b3038a163c25e8c8514321dbc6338b491a8a362c67b8d7517be10040b18035203d1dbe3aa87511796418c61c40db883e1d9a05ec37f06f6285c03580d50b66071431381ef0b1e160425e85a50b461d543a98589039e44a464b8287190a094405e84e30a260fdc59e80db0ede28346a28d7d1b16348c5aa81ad0d162cdc5acc6e316e128361bf837b038a1d541cc849b1b5e369c6a68d2d16da06b42e48b588edf0dfc1bd81c516be353c6d381630edd036e1bf837b038a1d5406d8b49093635146be8a0d1a452d261bf837b038a1d546d38d4d1a5a28365aa81ad20b1036e3ab87550ea61d446148c39186630dc61a8b4917da283422085cb058e088419c831102ae425205ec5a5214a2d8408e811f01b602f40054b6186fe0dec0e2875516c2317c6338d451afa362c6918b5518ee06b43458b6498bf2dcc5af8db696c30dfc1bd81c5142e2d846338d451afa362c6918c7718bd319e6338c1f893636ba5b0cb731852362c20f8da281ab07540ec909f060241b41228a1700d616042c485170b4a1d5c3a8859306fe0dd4318843b07f243a483780d496bf1d545af8c1f16c103562d2800b01aa03125d0cafd174201c4507506da13e076418085b30b1e160425e8b950eae1d44318841d20d941be02f81eca0db31641bf837b038a03445978b519afa36dc6838c7d1b4d034650c87550ea2418c5aa80d116a1418e34686911869285e2df8a16a0bf0594121503796be30d42e58b48a05f05c43ddc59b226e1eea662c16117a1285e2de8a1698f735040b282e10b4a168c2ce87550ea6090412a867f1aa6408481a8d1a98ef2f7c8a28d0297bf13c42768cfe96d31d543a8805718f6172c5b44bc9979231543a9879517921b8c5ef4c6b8eae1d4c02b8c770dc63032617cd131b5e13bc6d14a178b461d4c3a88a170e160c1c3af8cc50b761d442d187530e160c0c183875f19de16cc6ab836d06f60acc6a081651a8a1d5c3a88d4f113e3164106863117e22cbc20e84330d2231ac6a44bcd96e62d76271846a96b72d6c2e68c2e942f2f345ae8a1699af1bdc848885e999b1ffc65bc5f918e1)))) (q (q (ReplayFast.packedGroup 6 0x10fc1cd8d7d1a4606b45e8443f8996206a0bcc37f06f605e40e240e180a61d543a880e10c9e0aac35540e18b26014c3ab8fe50eaa163c1bf837b01c20ed40e185ad17d50ed602987570eaa164c2c783cf0be903860298fe50ea21d5c315841d0c5a0fec2c085890a2e03846d58dbd1a1e13c46d98d570b26163c1bf837b03960f540d98b6281c3163c2c084bd087e03841da8d4481c30a1c2c085890a2e07bc1bf837b02c606545a887cd0f9e212c3ff8823108221940708ba703961d543a98c590b362d5436f86eb0d1631e221fc5930b1e0dfc1bd81cb07aa2d441d5c3ab16a90fee3a9875120d50ed68058d5a81c30e846bc8d8b19ee0356278846a80a72ea42df8052817b12540754053817a285c2d2837506da014c31385b30b7a03846a28d4f076a350464280d5083e35245b28bcb1ab60c246778b6d05d62cdc2e68b5a876b285c03580530b6603846a785bd1a8a189c05e85a50eaa1d4c1c08a0d190a356c5aa80d5083e35241fb8bcb221e10fc597849f03ae2db459e83b50b9a17241fd43b596da2d543aa87530769127e5068d5b190a16cc6a785bb1aae16f46a285a30b3a1d543a98245136910fe1c08a1700d6169405e80530c4e03842de8d450b66353c64280d5083e35245e5910f0b76355c143883481c3014c2dd80e10b6636cc0f7843e876b0ed45ad85cb0dc62d3a21fc0bd223e2d7a070c0bd223e285c1b680530b7a16ec2d9862703de16943aa837b01c20acc21f8d7d1b6e35a4640809d093e107c6ca8bcb10b74074598449f968e1d9a21fca1700d60db402985bb06f6038415980bd223e16f42d986270b4a1d543a9838106ea32145f880d5165e1a341478d731abe107c6b183f717960c2488781d716da2cf41da85cd07f72d6459f40e1817a447c0b180530b7a16cc31381ef0b4603846be8db707f6094c1438b2703290fee05e911f1b6e285c0b181ef0b4a16741708c690bf2217442f88ad112620743e488af032a064421f841f1b2a0fec27186f703561c5469790131b6110fe3aa875118c20e82070c0bd02c6014c2de85b30c4e07bc2d285a3087e0c045e5825304a20a1c0ca8c590f9e03543ff8865093e2d8406f80e118b5127e5aa80bd223e058c50b868b093e362c66d8d74893f1d543a9841f0732368c5f986e3188510fe21f8495142e01ac0298627017a321406a85bd0702443c0b185b303de16942d1859d0eaa1d4c24f83fb08da19f441a8287032a1f343e7884b0ffe208c44c90531afe211635b8696906b1d542c98a1700d60e041bf80ad16aa16f42d98b2f0d1a28641da449f817a447c50b8163093e0a1c0ca87cf0ffe219441a841f19b6362a41acc691b45127e05e85a50b46162488f85810a3211ec23f8b55142e1d541278b2f04aa1a3424f841f1b1633dc2798c3c893f02f488f81630b3a368c2fc859b10ba216c45688ab0f92221c0c886671a52404c6cc443f942e01ac0298627017a447c6428b5501aa155c2de8381221e058c0f784610b4a168c3aa85890b022d8423e84790d221a2c28c847f165e06541ec83f70f9e1ffc44789e503ae2cf41da8399087e1304211849f106a220442249e5942e01ac2d1859d0eaa1d4c1c0859306fe091433f80ad076a0e646c58d7f0e2a198a1dacafd00e6283a06ac75701aa0ed42e785cb18550ed63ab875518ba173461643ab93ca2d82029c5bd00a50e9e24a82870d59014e02983a70b76355a1d3c5b300a61d5c3a885bb0c6236cc6c1841d017a447c171cdbd02c602e61e08b250739014e02982e3074e1a241bd836d056602f4259801b03b2285c03583810602443c05c83b4874f02f42598b94817302f42d285a3074e0eac05c847885c716cc4f980530b26163c6a783d505c527ce029868906f60db44f982b3172a12542d98b70979714341fd4b718eae1d4462c863105c610746be809d0ecd27ce2d980bd223e058c02989f3050e065464287cf05c61ffc65b8db693e71d5c3a886310702285c03581d90602443c0b189f3190a0b8a029c5b300a52d1e3458bd681a3079c20d40538b7a076405e8a1700d61d5c3a885930b020dd41b68631083a10ec02980d11a8a2d941848b47187e347a5a3c5a50b26285c03585810eae1d443448631087602f40ec837506da2d94184850d07f2353c6a2837b0566075440e88ad0fc22d1c62c8bf1165e1a345b880dd18f52dc650b806b167a1d545b5c3b917412d9605e85a30ea61d442858708968f02f42d285a306ea0db423e8d1f0a160c22068c68906da0dec15982e1017a447c89a850d1a3e125462c8bf101a235f46b483a1103a22b43f0902c81a31d5c3aa8753165e0634147868d16e22dac5b286e11ae5014e3ab87510c6207642d1859d0eaa1d4c50680531a8a353c6ad80d1048a32144dac67f1aa61adc38a83b91885260634b8821112b21ec44a40d19a9e10744c08495190a03445974981941a356c6a287570eaa0e8440e88ad10ba32145aa8b2f0d1a17e42cd89b5126e17344c0417182c205c2029c381142e01ac0ec8301221e02f450687570ea218c417085a50b4616743aa875302c6014c6db89f3048a19fc6d88b47092a11f42718bbd98d217e438a8cd6916321ec4584b47941a36dc6be8b3982c610741d08b25903a2af6456885d18d127ce6be8a0d1b6e02f420e85a50b46093c634885d115a20741d084951fea) (q (ReplayFast.packedGroup 6 0x65602987510eae18b41068fe501b603842c9862b0b0210ec1c3841d07f60c046ad81950caa1434129847d01be047a0cacd450b1e160425e8d4d173e0e845b9881d09c62eaa06dc0e10b261d4402987570c561604316820d087607bc20e8fe502c60eac36f80db032a014c1da903c81b7164c3a880530eae18ac2c0862d041a10ec07086df0756058c0f780db032b360c6c58d5f051e06543e787c90ffe22b443287e105c510fe5e482e110550b8e0b18c752059036e2c9875100a61d5c31585810c5a083421d80e10dbe0eac1c380db0b3e10fc24a8cdf05c510fe02987510eae18b40f7862b083a1d9c1d0879316690b8e2c9875100a61d5c31585810c5a083421d80e10dbe107421f82e31b6510fe2c9875100a61d5c31585810c5a083421d80e10dbe0eac0f7841d087e2e9437383b90fc5036e2c9875100a61d5c31585810c5a083421d838701c21b7c2fa850d0b52191c7f2836d06f60eac15981ef083a036c6b98dbd1b6e36ec14786b70fc62e1c39d40db8eae014c0b187510c5a07bc7f286e501b62d5c6d940db86da0dec15987550ea6036c3ca868b17ba1b845f3473b8eaa0dfc1bd81cb1665036e147869101b635aa36fc7530ea20c1c39d870c8beb17d436f46e7893631b236fc3ab1b7a2e9c21f45f58eae014c3a8862d02c607bc3728b5717490eae02987510eae18b40b1862b03de10747f2875507f60eac1da85ef207a06a45948d8a8757164c3a880530eae18ac2c0862d041a10ec070830103ae0fec0b181ef083a3f943aa87530bea192432a876f1b0635f46c58d7f0d6e0eac14381950f9e1ffc43288990b361a5437386df18310eae6be8d830b1e160425e837f06f6092c62c913d07551dbe02987510eae18ac20e862d03de164c2c0820d087603841fd830103ae17d432a81630ede0a1c3b38fe3164e2e9a3b7c58f0b02014c3a887570c56107431681ef0b26083421d80e107f60c040eb85f50caa12f462c88171b7a36dc5d383b90edd205e3a880530eae18ac316820d0b26160421d80e10602075c20e81ef0bea195462c81630dca2e941dc839d103a208c456884b10ba1f340c881a916da31d45ad46e580a61d443ab8b390c5517d60ed8163070e014c2d4825304a20a1c12a817d0bea35f469181ad032a420c0b545f584a60a1c1c387670fc6125466f83c117490e06029838081c3038402987571fca1d541da8a8b0bd90e061da85a881c303843a880531fca1d543a98381183a17d46a08d4d02ca1b9432586ab0d521c243858287092a138c170904c8dcb014c60e8d411a9a33bc6a787550b26163c2c4858106ea0db41848d5b0a2e0bac2788c6b181e17241e68bee8beb03840298381183a1d543a885890b02058c3af91350a2e17d46c586e5179e0e9c5dc45f58ebe014c3a887570c5a03841c0862b03de10743aa85f5092a1ab414387e3078236dc6b48cbd1a0d17d63a880530eae18ac20e862d03de0e0460e875f02c60e8440e8823115a212c41d87cd032206cc6d38db701aa341a24fc0530eaa1d4435586a9050e12543b3438181c2164c3a880530eae18ac2c0862d041a10ec20e8fe50eaa1d4c2c7837b06da0acc1c08d451aae353c24f85f50ca2191425e8d4d173e354c84086b709c631bc639870d039e18345c545f599de35043aa87530ea20dd41b683091ab60bac63e8d4d0c8e354c35b8c1b178e306434886e1180e11cc607449f9a8a1d4c3a8849f0e12138c2858b48893f33bc6a08d4f1a8a1d543a885930b1e0dd41b683091ab60bac1e683b917862fd43468bf28703038402987510eae18b40f7875f0702360c6c58d5f199233da1c0c0531fca1d443ab862b083a18b40f780e10ebe127c17180531fca1d443ab862d03de03843af849f0b26083489a81d706da0dec1598381221e163c2c4837f06ea10fc24a88170266079c2fa4817a26a1d7c3aa8753102e1e543458bc715c22f9c54486e301f6344a40bd1350eaa1d4414786910d1e33cc55a8c1b01f62c7a3c9c163164917d60e283cd0755127e6db885b1ad110fe0b180530ea21d5c31681ef0c5610743b383a1051e207455e8d7282f3212c3c940e181c219542c9875100a61d5c31585810c5a083421d83870b5205e47f283b58b5a0dfc1bd81c3076905e602985930ea21d5c31585810c5a083421d838701c219542d483fb03de10747f2858f087e127c6a28d4f1ab60f341dc839d103a22b442e85f503b6073c128825502f205f45b68b5b1a361b9c33dc161205d17d63ab85f90b3624e44b9860f12fd127e2c9875100a61d5c31585810c5a083421d838701c219542d4849f0bea19ec13985b08beb014c3a887570c5a08342c9862b0b0210ec1c38fe503de038432a843f07f2138c1fd82510bea35f440b8d8a8beb058c02987510eae18b40f780e10caa093c14381950f9a212c411862b083a28641ce449f80a61d443ab862d041a164c315858108760e1c07086550b5211e424a85f5093d205e0b181ef05c217e42cd885d10be22b444987c9115e064437b81ad0e2a3fa22fac27304ee16c224fc0530ea21d5c31681630c560fec0f7841d049e0a1c0ca87670f9e33346c5443f8caa164c2c0843b070e10741fe8be508fa11ec24a847f093e35146a783a1077210fa24fc47f092a058c24f824f050e06543e684cb9096205c1ca449f82c611fc12a82731432) (ReplayFast.packedGroup 6 0x2b861db8ae097e713e4281859697e321bc38d4beda04e2f22598c65108f90296052806285ff04ac00688650232031c06682f705fe05645984beba0ea0e425f4c41f210a0e825f2c29f03492d6600e8b5897c709547ef4bdda10a0e7a5edd01920bd2f5e397869897a319142d585a8979f0fbc5e6d00507212f260d5816c978f1ee41b14bc3a00e0fca148c7b90ff90a2e148828b10152e165c2839e977310045004baf89aa1b5a5d6c2591fbd2eae59e870a975306ac6204ba78d2e173c0c94ba5850e094a5cfc5a115c92e5635b866695672acc2cd4b8b883e40241f74b87873e2dce83d846696e30a0c4bf80cb0d06138436c4b6d8fce3f7a5b2c14316dd2d8e13d81bb14992d8622c80ac96bf13840654b5b84fe06225acc38515c92d5e12a818096ab025c0264b519fbe11fc5a7c2550d052d361dd839e860b09dc1824b498e5e18ca570cae107612d1e0da816c967f125420e9110967b0cbc3964b3988ce412c7ef4b3783de18d43174b35812e1d843c3804c966740a40b84b3185aa0e0a597c81310c61862594c48508cd2c9e42a88ca964b1c4c31a8612963f04ac0344b1b8e5e2bf631a862a95c310741f743058ca60c141284ab3a0ba119a45ccff3073d22b685583f09157119c450d0670729224e322908c91170e148a748878c6a185a440c401072121ee277846a90e7107c1d047978d3211ac39784e30e2105560aa879682a7054c84c486982c64182401c74d1005215e0aa8ab290970b4c85d48378eaa432a362c74d0d891b0e3a686c2824f054c093412582a6049239bc7490e6d1ce63a487388e671d2439947358e921cd2360c74d0d8105b60b0816c82df05840b7416b82c205aa051c157014503be0aa80ee8e431d2c39047ff90ae20da3dcc8570f71000e3ff80028fd31ffc3f4478b8ffe1e2a3c0c7ff0f011ea642587a88f13212c3c4477f90961dfa3edc8810fb51fce45087f2909322e442447fb91721fea433c87b11151e9e43d87a690c7224c439478791261e1a42cc8ad10d11df6456877c90a322ac443484f9156219a2cdc8630b3515e642c8578909b21442bc4809909e15e2403c84d0af10d8e40483628edb201c1b140038eda000a55ec75700a61d44315413d82a204f209fc151027d2ad60b2902084830594120419382c6064a0c7c163031d06460b18190828305440a04a9d8abe2f92545c75317d12a260af8bae88bb057c22e4a4b87122eb250cc1571495285e2928b1a941f006c88e499780a6265a506c2d3222d27ce007908e93cb1d4c85c49b585a642fa4bfc011216902be0af80ae8153057c05440ad82be02b2055c15f015504ce0ad813287ef0e1c1fb4479871211e223bc38908ed11d61c4847487670e141d943af870a0eba1d8c385076111ee1c4847a87f30e1c1fc472d8ea61cb236dc7550db51b663aa86d88daf1d5436b46d58eaa1b52369c7550da505360ac814c8e8b1d443a2472b8ea61caa394c7530e511c9e3a987268e4b1d4c39243d382be0f4a2f1c5e3009d24e619690e8918716fc7f247d191421f42457c635083a18ba405c3630af243bc405486582560472400c80106c520361b1880d1015217e2de8437002e444242ec03910b7100480f4841806e318a41ac1ef03b1208e32385a88fab230c3ea481d9fe61ef23b1c1630ec5205e0f681d48487059414382428fc70b843e7c1db03ad1f26102801501251e4e18081d88edf0594826447d871211f239dc01918891b9e0f686e580be002a36fc205002a069a330c3870b5117d610280150b5209240d3458f860e07621dacfe71fc50eae0d98b4c87031d7c0cac3070ea61d4454e40e1871216a206dc1b31881013e0298fe50ea21d5c316820d0b2618ac2c0843b01b6038402787550b1e06542cf8bea832b0e1c1c040e180a6307205cc64d06020652027c5930ea2014c3ab862b0b0218b4106843b01c2036c1d58fe5009e353c05c8d5a87571d4c3a885110c961c2205cc75100a61d5c3158fe5083a0eac6a08d4502ca02e2027c0e100a6164c3a887570c561604316820d087607bc0b186df009e35f45ab8d8a8757036c07083a786020b8e32781958556094a027c5930ea2014c3ab862b0b0218b4106843b01c21b7c0b180db03de107424f859f0c86193c0ca88ad0f0a1f8441d82e319ce36bc6b98dbb074e075c02784e3090a11a2027c1db070e0fe408e83fd0242018465c802f012e013a1d3c37f06f60dd41b682e1039e0904810825520aa4312171c05301b61d443ab862b083a18b40f78195115a21740b18c68832b1d543a8881d0f920e841d38fe281b7164c3a880530eae18ac2c0862d041a10ec1c3841d1fca036c6a282e3075606546a08165076a16a43288d5b00a61d5c3aa85ed18d20edc60943ab80a63f9406d8d450ea21d5c070862b083a1d4c6a68b9f07422074456883b10ba0eac23584e30bea0c1c38645f59a8205946348d5a87571d4402987570c5610747f280db1a8a2e7c1d0881d115a20ec6a6858f0b0212f407083fb06022f346ad42e380a61d443ab862d041a3f9406d8d4501c2164c3158581087610743a98d4f032a35040b282e30a1a421c5928d5b0ca21c22171cd5702ca35143a987510b1e160425e8d4d173e0e8440e88ad0fc220ec235846709c60b8c12082e118aa1c346ad42e388fe1d543a982550d02354c35b866118e5))) (q (ReplayFast.packedGroup 6 0x58c261906d0b3e014c3aa8751209e411c3f38d9f20be0a1c35544c3a1c62e7c261489f9116013a43ed14518a11dc63a9823f189a1b8c62544c38ea2167c3a984c30e16065618385890ea21d4c2cf870920da160428a875700a618b4315837b06da230c10683fb032a05341599042898710042c4858120da130c28c8593082e17ec3b8889f10fa1cc244fc4010986227a43ed06d0b26162420b8401047e130c3a880530eae18ac20e875309e61b848ac8c928ee321f42d685af080216242c0906d098614642c984170eae1d44029862d02ee073c44f87711a0d227e461875100a61d5c315841d1a26356c01c915c90fb10042c4858120da130c28c83750266164c20b87570ea2014c316837f06f60db40f6873110fa43146898cb903ba083453a814d01fa2b0243ec37506fe07b411f875309e61b846758b8303ba324a398c7570ea63092261c40106ea0dfc44f81ed20da164c2c484170ea2014c3ab862b083a1d543a9837b06da28ec26190c5197217ec01981dd07de2e0c5c0910f104d130e32c8b230b8e1c5483685930b12105c11f837506fe07b43ab875100a618b43aa87530e8e0dec6298b8318ae087410680ab03ae284c180815708960a1431d8bb7110a21f41618313101a43b458087310d86130c6244b2386ea0dfc0f68b2321fa41b42c98589082e1c545a94b23a0da164c2c484170ea61c545c14a3b913e1d5c3a880530c5610745918dbb0bfa2ddc6978cb102c228ea5bbc37506fe07b483685930b12105c3a880530eae18ac20e87550b5634cc659803303ba0fbc5bf8b81104e409c801816d07220edc5ec4b2386ea0dfc44f81ed20da164c2c484170eae1d541bd836d0b8e2ddc8628cb903ba230c5bf8b81038a2c8a5a9c5c706fe0dec8548b5296ef17f41ba837f03da1d5c3a880530c5a456c1068b77006e323a8adc37506fe07b40198b778ea2014c3ab862b083a075c1808b771401227e3ab875100a618ac20e85af0802227c65985fb0066230c8ae8d52913f227c8ad502f90de209a44fc89f20da164c2c4841708022d4c3a880530eae18ac20e88c30e2a356c65c85fb205d45760b18a00a2b710042d6906d0b26162420b875100a61d5c315841d0ea632c46db85fb0e2a456601989931401227e46185ad113d36c60bd800a9a0f1d4c6d88d070e2a10042798c4ca2af0a9c0715155881632a28a8d02702dd453e32e865b198945163aa875318ae18345c0514389de11a289ed0ed109944ee2428392a26f00740d2512da05644a680c8fde9fd312cc23c4937926e3fa25a9c7570eaa1d4c6298b530b96315a836d06d009d447e2d0800aa23b11a441c9057200640ac88bc6090729445600691138b42453a887c65d2213409c0b84c0998120e4a882c3fd03ae0fe417084e30ded44060f781d4a1fb34bc0ee8cb0a1eb0034879c12b0199015e02b860b014136ee6db85ab1b7505e6180811e80fb05e403e50ef8a1a0fe2875c3a9001543a62478478a1c7006c02750e18bf6280286dc71f1015433624a839aa19700741d950bf80a642ee32885a8a173073c2f150b7892a11aa85ac01b07612fc65f88618a153230c0e250a3801a42da3b3c28f0ecd42660d68190832b013c1d285890b02144c0ca8514a01710743b34d0ba016090263cd03310d931b63f48ab496d30a1c12a824e968306a4636477196821dc25b3d0f315791dc63b88c5516d12d063ab87550ea62d9c62a86e1182e30642e58b4096cf1d4c6358c790b962d9c3718b3a98f31d543a98c790dc6303a402c8051a1541660b09058a11f400c1c9508d96e60e825aecb5d2149422e35b8692a10f0e44837d14102e141b602987570ea210b4315506b892a2ca2834c8b10df1418e01a904ea0c312142325059a2720e4a828c8b710111ec643f87b0a07b05942cd503789da11aa817c163147540a60b18feea04344fc1c8501d805e2d52351c6a30966195a59ac02f1669404e25d86aca017412c2345007883a0faa802c7bd1ff73f9c0c94fe9a1123f9642c85d69b7b0ee46094db3877236be1c88da7a28e0e725e9c2d10db12c061a2833f1602037c5e94d9582660ca40654d8b864604ca6c1c5330a3135fe0ec83f7011235ca6becffd029935e632990b09ae70d540a64d6f89b213441d64d698ca2143c23d4d5f802206126a6c093011a08a40574d458d6a1a5a6a0c49b074134d65c483ee9a531004691c39507e2347e23f84e308f5346e14381a49a070a3c0c94cf7892a33ce23f847899cf16b466fc5b30b51336e2878b3099af114487f4ccd8ada0532664c389001532f61938225070532de2de83b098531c443858537185132b66568cab0705325e6818d010705322635b85d6990b12143344c81851e3f7a63dc6b70cc931d60c281a9032131be22b90fe98db09540c34c69851e2f8e0c981a917c6061a631c5b918c5319e24d839e98c706f40d14c61a1c21ce262fc3c7110131765c483f098b70b4c0e54c5984ea093a622c47f187b138c2344c39892a119a61bc467186b0edc24a83b2986716dc1d84c31803a005c72d4bf38966283c1d9844f17e530be200839497e70ecc59883cb17e530b63b08beb17122b82615c7110e120c943964c2986561cb260fc2d10dad307621483c90761306e3288478982b0eec4404c13872230268a0816c980f12541cf4c018366064a5fac48d08f5) (q (ReplayFast.packedGroup 6 0x3fcc1cf868f03252e0e13a824c9703194c1274b7f815e08a40ea4b7d8d42307a5bbc4d50db12dd62d98bd096cf12d43268478906f0b6c41b4b53858619743604b2383b20754190822f03d92c06197872a94e729cc021804713e929ce539804513a12af611b80ae948306cc2eb8c790325176687f872b0bb228ee5e8872c9403003406249bf803612ec888409b8f72215404d813e932f138436d466d8cda16a2461c50b07f1227e32590a690fb07541a481d6909714d429d847a900b01a4032822f01591f9620783f6809f013c65e47cb809e2fca17fc04f05fd1e560278bd48ee7013c5c84771809e440a3afc04f10951d5e02791068b2f013c2cb4383809e0e0a3aac69108d51d4e2718c3a8e8f0ff4351c41d07ed164e17081d88b13185430981db22090fee1c3903486ff2b04589437b81fa2a6a1bac02f209d0db65cd8b9d0dc22e620cad13f111902c60078068813b19a4234905d1119016e1c9914102dd015e0d48186809f41b4027405383b60752027c89f009e02741bf837b06ea0db402980112189014e027809d001a32e43af816703ba014c02b8c1280a7013c04e819500a61d5c3aa83b7078e17b46db4057809e02740ca80530eae1d540d485ef0e8d013e02d804f070a1a8c02b405b8b2616242084057913e003444f837f06ea405c3af8057009e0e1402d819500a61d4c3b981dd0b52075c183870701621dc41fd8ceb09de34b23b8c7570eaa21f21fdc053032a013c1c285a90c8a0fec0eb8307226a192c02d877109de33bc3f288048ee7015c3aa8b810ee61dc602d85fb009e0e140ca805307f616a40eb8d670c960b843b88daa8ee71d545c0805700b617ec0278385032a014c1fd85a903ae192c17083070e0e02c427790711a1e1dc6346901a8ea70dfc1bd837506da32b4027838500b6065402985a903ae0c1c383875319251d7e200805a8ea713bc05847518ab60d1488547479b6e06d469c4731890a22aa1dac3b507291a8e0ca90be8bc7437c39c45818a1e0462296ca511586040c55f44c384b22efa223c30703ad08fe3d9812480af015c11f40b18eae1d4c0588b7d171e182c5c640b183b61d5c3a98feb0e61027604e87550eae014c0ca85ef06fe0dec05888c303850ed60b09138874b058c5cb40b1809e0e148719034813b013c05883a5032a0e14029809d076a208c6dc43b5813a02c402d85fd009e0e140ca80531186178c0f785a90caa191c6a98d6b02c631fa1c0c1ef014306cc0c8409d8e2a02c404e805b0bfa06541e3804f074a0e1402987570ea20dec1b688c30bc607bc2d4862b0caa0acc05080db1aad028605087550ea61adc5f38c430d220e8c639409d809e02c41d2805b0bfa0e140ca80531186178c6a781ef0b52058c32a9089013a0ed2058c0b1009e0e148718ae48163162436e85810a2602c42c98589082e016c200873121721dc2058c5890dba1604289805b0bfa0dfc1bd837506da13b462a8c77195a02c401984050602359c0b28a01083a2af2058c05b0b2616241bf837b06ea0db420b8cad080a312a02ed13f0725016e461805d041a016a02ec04f00b61d5c3a8852c80b735240ca80530eaa1d4c3a8837b06da013c1c2805d1ac6016c6d185a90ebe0e043228651060e163c6cf82b31b32364c38681ef051e138c7f187950f9a1f2c82e901908d611a47ef868b2081016e02e8d63009e352402d83a51b3e0a3c058405b80ba014c3ab875100b618b221fc4bb0565016e0ca804f070a014c2d48d630b121b742c08513003635240f7843f050e2dd435183b31056013c1708c5505d633fc08e805b16cd10fe2c486dd0b02144c2238d9f051e10fa223c7550ea2404a058c5f902c6014c3ab8751200218b202ec04f070a35240ca8053137e0fec6d1804f070a1d5c3aa87530e8e16242c085131b26006c4cb84c3023a002c058805d00b6139462a84e91896015c3708c1718322904223815480b701743a98c6b0ee2015c3078c4700b6455202ec5930b12017420b44c3932e013c00d858907f616042898da3070a1d4c1b6814d19fe31dc2618a3b15821c543b98d989583304407d8aae9477013c1c2858906ea2b94099499787f6368c2fc82e1060231dc3b98d990e2a1bdc84890288ee7013c1c2819500a6127a261c7570ea6164c2c48b0f1626182c3068aff15861b9420b449f8c9216a20cac59f20da130c0ca8d9f132e41b426181951b3e1d5c3a880530c5a07bc315841d0b3e164c2c0843b1aea2ff424f8d48832b230c83684c30ea2014c3ab87530b3e06543858da30bf218b40f78d4902c61dcc63f8d628ee741b42618d490ea2014c3ab81630c5a1d4c2cf81950e16368c2fc81ef22620a1c8904195832a41b426187570ea2014c3168773041a33423b9c4c320da164c2c484110eae1d44029862d1476102c65481cf15821d5c3a880530c5a1dcc3154ac1801a019a51dc5930ea2014c3ab862b20da1604035843b098616242088da30bf218b40f7859f0eaa230c0e78d4902c628ec56083011ac62c043548c7f1b3d2c063a880530eae18ac2d090ea9583130c8368da30ea2014c3ab862b0b42167c2c485810a321cc463b90eb08f928ee83684c311861d5c3a880530c5a073c2c9862b0b0201ac21d85890822368c170859f001a32a40178a3b060214643988c7714eb12cc23e4a3ba0da130c6a485f91ac6) (ReplayFast.packedGroup 6 0x58c31588750b6616f42dd804d1e863cf47a3878507821a4445c427b82ca058c69783bf040210240cc820b070619046fa82b5041a395400086290c4a187c43a827b03b6073c4a480a9012e23c447488eb11ee239c0268333061611043c3881312be06a416d81c1172223e42e48f4292bf05940b18d3b11c208844439094929305940b18d2f0c8205cc16b85ef1e8623560b281631bea3954054809719de23da13dc16502c634bc3208df51caa075c46a82d304f6061400385a901521c0c04b872711c52356697816502c6060c0d481c11e860f1c6dc4887878e0e4243ac16502c61272320c1e7001e1e7c1698188877f0664697840902ca058c0ea81d903b607840f38df512e619041a68383056a25244af894b06760efc24ec3fd080a0fdc79f43bf91aa05940b18df51a7634fc0008599130e221c85289991e7e2e4c1f788751052209c2d48ff30f0621bc2d985bd0b76013402886170c323d0c79e8f470446149431b831d073a0e8424e8363077e21524a4c16502c637d4205856b0c4621d42d48387082a234a43ac34d0e5e0b840b281630b321c0c7a487450c863d1438a86190dea22c443a464192e605940b18d2f03aa079c6fa81e103b600042cc86410c6618b420586350c2e21dc3c4882f131119060b281631bea168c2d985bd0b763d0c7a386410c62102c4a4816502c63d1c79e81db089a05940b18df5132a125424d8f4108fa212c87b4995800205940b185990742206c40f87831712262602683ef1e7e10cc4adc0971ca925260b281631292263c4ad8995067618e4346869103ea26444c487d916ee1fcc6594641881619024b9c16502c634bc0ea81e103b6076420e89731e7e0fdc85283fd110e18cc3208630910f138c170816502c61664397834d0ac21c147a487450df216ec454862f10de221a4b9c41d02ca058c69781d503ce37d40f081db03b225cc31785bd1e7a107c72a90419a5e16943ce497382ca058c202841d05c200042cc86350c2e21dc43a913f105e22c41f886410c661cbc60a8f3d070a16a43818f4909da1bd47a087150c8e3d12320c16502c616cc2de8f430c8243fc79e8457077225ca0cccd2f03ca066449e8b5a91c7238c47d860d11ed2f6600e8bd8a02f025c0155013802a16fc10781a69b73102c04b83911b63364c01541999a5e06646dc859d034a16846d8500187763de27f5c7151b77251448a804111f536e669781e50b5a0dbc1b881d7063e072c6dbc011030136ae4c183b91e79066669785ad06de0dc400281e51a9e075c18f81810332072a6d1c4bb01d1367e0f281d6936f26dc031499d864a075a4cdc6e1128124f60088d2e883324f44cd860d1339105620c858708292d864a1898f127618344c949b796c201a24a1c9430c1e182c4a24943928618444db4d998d561acc26a86da9b271e0440c4d758fe61d6a6b5c3bb072134be697816502c2058c1038ef49a5f05840b281631dea00640b0816502c63bd469785bf034d359e16c80e29ac71adc5f385d69ab70ee41c94ceb840a00542df8ceb14d534be0b2816102c63bd42048019055a0a7c1038d2e9aaf16e45e84d538a162cc26a7c1d9064207526a4c1fd0462075269cc20703a934ce179812d825a045a698c5bf0c6534be2df8c8f034534b626987949a27150c08c4d0fa15611aa683c2070b1d33fe17a81d699df23842e588f89973171400e8cb899d7068c668c1d5068e32f61668c7e9973068c16681d9068e323e64781d899670ad41494cb1840e16fc5ea834b03aa00640d381a3053e31fa654c20303a1324e0f481d6991f075463fc22d06420e0a63bc205002a31ce2df81a298ab0b341c14c53837a16e42f94913922601044a14c51837625fc2ce81a2989707840ea4c0b802a312a47fc15902ba455a204c15902ba05840b1840911fe302c68b8bfd000a455a482c15902b60c0408b48ff8812056c0ae88cf8022031a42bc15f02b2312a204c47f0b220de40af815b06e616542c5837d06d605740b085990812215c60590c9001a0194062806307fa09dc0ed8395092634c44f284111026195443186190e2a34dc28583030e1d215e0af815b02ca236c4f98c9e8813057c2ca858b0076241442b84090836102c46788ee91b700440ad815d215d234660c8394919f057447f801102b603140b9801f1261215e01d815f02b616542c58387119e2344209804311a5102662a890503b611fc6298c511816160c0af815902b6162c0ae816102ca23bc46e88db11b2100c2048d2707f241944738315058209743f787a10f66215c09288f301ee03ec23688eb18d70c0c28b4c5582c2058c68b859102be165400a801d197e34841e783bb012e23b2629c16102c6345c00083fd072a204c3c3804d18a2005404b8cbe98a305840b18d1702be056404b8cbf1897081404549058076310c4824c498b8226fa621c58b0b2a106a482c15f02b6310c49d88e300862412621c15f1886011c623c04111dd310e0af815b1216011446d4c3b88fe309600680c69833419c2344bed835606445f687c6982f06ac0c84c0b82ca058468e4bfd82b605740634bf38caa11e25f3d08510d52f662e283b097ab081c0ec4bbf89a22e762b28596973716ec39e86a8972f00147f9877d1fce0e7c0168193092a03b414380e897230134015877d0f092e3e3298250971b08bc605468f9fce))))) (q (q (q (ReplayFast.packedGroup 6 0x25de49181d692df34bc204864b0e121c442a0832505fa03440ea841b0e5a16bc24e45cf84f6058c0b2804d1e7e34bc852853512de075c2e780d092e70ee41c8496f82c605940268f3f214a14d413d8d2f0812173c06881d50692106c24e85ad08ba44aa491cd2f064a097c39448d582ca058c0268f3f1a5e14d406881d50692138c204850b08363d0424e85af1e8a1b4e24288d08b9f115c89543bf82c605947a48d2f08120c241c18113077e36ec2d787151e8909ee0b28163009a3cfc69785cf0da60da44a488d50692075413d83f50a6a18c422b80d084f7058c0b2804d1e7e42942268d2f04f616742d690ff0c592356369820b03b11b4e2e7816502c6013479f8d2f08121b4c0eb81d903ca07841c188d50c42115c852853501a123560b28163009a3cfc0ec820d1a5e075c0f381e11246257c1fa862b0b3a16cc13d8f4305a20b3446a495f82c605940268f3f03ae34bc852844d01a215043868f49126625bc370896a92671b8c37789b09247058c0b2804d1e7e075c697897112464294467844d1e9203442a0870c9247058c0b2804d1e7e34bc1fa85350c5603442de85b308aa3cf47a183b91309233e85289b3089a1ba4068854113791c0e1cc846a8da7173c369870308ae18c40e789730b3a18aa381c16302ca013479f90a50a6a34bc20480d103aa24cc0b28163009a3cfc69790a50a6a03440ea85cf0b3a16b422e862a8da705940b18f471a5e1c0c7a4892312be16142a1853b0a82233c2d785ad1e8a3d0c36987150d6e26ea467cd2f081225dc0ea8d4f03c20e0c13d82cf119d25de0e78973877e0acc13d495f889a34bc204859701a2097c0b28163009a3cfc69787031e923d1c7a2895f0b5a1e1c7a187150d6e26ec21684df1b5525861dc898292bf34bc22680d103aa1024499c49d0835248e0b28163009a10c479f490d87760e72381c44d0b9e34bc183890d03ce1c0c2bd841a921b05940b182f5089a013479f83f50b9e34bc20481d5121a106c24e859f0b5e2794384490d82ca058c7a385850a761504384859f0ca219141df8f411e8a1b5c15984851342258434689a48e07058c0b28ead089a013479f83f5070e34bc0f38939083614ec2a087090ca219147a08f45090a24344cf80fd124600446be45cf82ca058c7a3804d1e7e0e1c697895b0b9e1c04852844d0ad618a43a281d50b1e188c21684330e06079c4498f3d1caa2a240a685a908363d142d685851e861b4c1e686b716d51c062b087050e89173e0b28163009a3cfc4ad83871a5e075c0ec81e70c52429429a856108361d14312858d08aa142c38088931e82124c2d48f450b5a05dc2428f430da624cc4d085cf12ed256e1ab834d03b125261a790c691df1c343cac7110c8a1cb23c3cb01133a1caa309c62b097318cc22ec22b21fd0f6e1c3800a85bf0fdc85283b1222205fe2ae8d2c82f7100c1c8404d8f0e08340b281630c2637d472a809702ca058c0268e55083e3cf400d816302ca013472a841f1e7a16f41c2878704160804309841d1a5e102465b912709a6117424a84b907b6037c06989bf033209ec00583830b5e16b40bd817f0da60b7a25cc16302ca013420f84b91e790f6e3ca840912920f6c2cb479582ca058c3098df508aa100c47743db809a1e5447a83db1a2623ba3cac4090f2a1004477494982c60594026841f1e7a16f43098df5083a00042cc8ead141e3d0443d84ef107a2e24498c40307e1245e2b48d728f0f1e1c0ea48fd80ea01cc48b478782ca058c3098df5009a10740ed840511fa24c479e85bd002e18bc72a8635012e1e1a498c16502c623f4026841f0026395247ec16502c6184c6fa840503b6013420e88fd1e7a107c72a808f012a1e1c31a90410c5d23f62cc85bd196e18bc1db863511f3185c47bd02110ed184e69781e703aa34bc309840903ce23a6105849d03ad184e0b281631a5e079c2d681d51e86083462f8599000205940b18d2f0802204c5c483f103ce075c17085af1e8a1674026841d1caa107c79e86131e920c1c75684ef141e3d02309d09110c6166438a861316361bd2026c0010b3201346178813080234d224ec00f03ce1e7c320849d0311239e18388d38c521c32460d0510e4122e627684688f0b00140eb81d5030a0624220831f0f0901361ec88e702c605946fa8403117223a4000859907de209c42890030f0610544c3804d182a3cf2026c16502c60edc6fa8d2f11ee0134008816502c634bc2db8df5031223042288abd11de10dc4ad48c184aa24ec0b28163131e2d842f6860d0d6a19c43328f44809b05940b188d31a5e00040ed804d012e008c72a8931002e230247bc16502c60f1c7a148eb8b32196c2e4861291d3058c0b2847f1a5e167c2d785ad1e8a10547a1848507723d0479e8479094612c47a386d30d6e2642473c16302ca34bc47385ad1e8610041e388b891cf34bc00781e708121e7c320818903ae075443e849d863e127245cc0010b322f3a43ac5bd0c5d1e36183811c8f17075c0ea8785869212761138382877f1274697427b833234bc20483bf0402082c1c1827b093b0044220c18905a6061213dc16502c634bc0ed827b077e0804204819904160e0c3208df5041a39540f780a9012e23a447e8785088218d424e87878002166402686170f1621e23c2c001083a102c03d804d0f061e32220c00102ca) (q (ReplayFast.packedGroup 6 0x5640ae90472036282c6cd48b585c2057c0ad89f31a4e16541be836b09c616fc10386330c5e1cbc38090ff0bf21be44dc88b518da365a522c15f02b2056c2ca837d06d6138c0198039006e32ec6468cd30b0227cc1c48ce5197e045c48285fd05c2331c5108cc10b7e081c319862f0e5e1c0487f86f9137222d46368cdc944305640ae904720363384505c287096a039a501c15f02b208345b749ff802602324fdc3bb00d9203e0ac815d101d27d6363867e93c300242dd864d0b511dde38a8bf0827b049409e87b50f5501b6006806c8eb703bc3bb875a93a30c7439049bf8b561ebe36385f2813f076c0b8408b8c92093a036c15f02b201b44f089d116362b6c510801f1572065c563800501163234037837906e60df41b58011219210240ad815d0f5d01b651089bf13a22dac04f801f06d60df41bc837300224324204815b02ba01b43d7d04f00061f0c40c8a88813f26fc58d80111442001c002815f13fe280c4fa89fb20ca282c29584c9013e091464f409f86d60df41bc8373219208f43f087df0efa409c0158171058a0c6404f87af0eee03ba4fac9d1002200140ad815d04aa032423f89f51b620e4a4fac36b06fa0de41b990c902be06a40da8caf0b72068c0b481cf13e928b6847881a944305740ad8a2102b228b45b58b1b16b6327c52284e3000a039424a876f195612cc651839f17b620825b5c15902b60b8407d811719212d6e4e8800511fd2c6e002815902ba2d52036c06d191a001442b4a6f88fe03224e8c00506f2057c0ac837306fa0dac0ae8c9b13a2004486481ab13de2ae45378b1b031e2d5614380e29637056c0ae87cd0f8e44fc8138a89872605bc53ec47f04aa0322537c00502be05645374a4582ba0564516815b0232291407e8c9094df07bc038808b191927461bc837d151126fe1bc815f02b60df40ae89d11442007c53789bf14fa065c544c011038529f60ae8159000a038a4dfc15b02b2296c0af89d1000a022c53e80711919269616982cb034925861e386b7072625842eb49a384e614ba4d0c1e516b5267e20f86ec933b088c225863a9337169c2d0867d0d060cac1698382932b01c41a08140931f0e1c2a0841093130b3411381970395261e32a898704a626161a5814d095e26124c3c65506a2037c0a689858ac611f24c1c4f108d125de1c38ae489b3136426883b292e3119c4b7d0670725258689f886a92bf435c131494b885e0fda4a3c5c5003a2f6488884d307ad250e1128382927b10cc1fb492380320ab40d3491f88fe031a3c3c12b022d06662dc81a482eb06941a782cb009d01360268019009a34bc0ba84090f0e25fc0268d2f02ea066420487870b3a2f9247ec1e703ad23ae1eb83b283330134475820303fa34bc20481bb032e06641c148f180320692476c3590ade0532475c17503b123a623f80ca91cb0fbc817861691c314dc39548d988a602ba0bac04d1a5e10240ba81fd0406073c46c838303320c7c0cb8db691b334bc02681bb127a09e40c04175809a0064697804d18a205d20cec09711b223b401288e082eb07540268d2f081207940f08383068e05d400c819e82eb34bc026817511d216940ce800a91bb239448f88fd11b9239647588e500ee23c2475c07111fa252a474c04d081234bc0f281e107060d1c46ac019034d233e09980c88f0f075c0ec81e503c209ee1018382809b34bc204816502c6013479f827b07fa0fdc46787870b5a102c6fa877383ce1dca467c16302ca34bc0268f3f04f60ff41fc840b1bea079c00781d7128601a429b86ff15151e1e22888e884f705940b1804d1e7e09ec1fb841d085a3cf424ec3bb1b5d0efe168838284f7058c0b2804d1e7e34bc13d849d077e11342dd86290e7a10b40ea8f490f0e3cf406888cf0b0a16bc2d683cd1e8a25847a145cfa27e221a20cc5b521850efe24e827b0e7a05940b1804d1e7e23542068df508b212742e7895b0e5e09ec1c38d2f0b323d243c385bb0c5e08041068e55077e076c20c88770c321c547a287f78b5e1fda20cc0010f122d521dfc16302ca3d240268f3f214a138c000859903ae238c20c82e1077e01cc37c82f311663ab43d4810c91ab12740b18165009a3cfc852853509c61cbc13d8d2f0b3203440eb82e111aa3d2449186f90b76233c45988a90b5e16b489f886f1e8a3d0c1c8839511d61c541db83b913763cf434e83ac8b9f05940b1804d1e7e127469784570c3a429429a80d10c3e075224ec27b02ca058c0268f3f0b9e0fd4226896f093a05940b1844d0b763d246978787119e16b4474c621189643fa467c16502c6013479f83871a5e10242d489710a76034420d877391d2075224ec16302ca013479f83f5089a25bc7a483870f0e12742c2840f0a8614ec6fa8947119e073c3b989710b5217042da83cd12be3d0a4b8c16502c6190c3268f451e821c5424289a28ee71674316449d82c605940268f3f089a34bc20480d1083607540eb887d093a16742cf85ad1e8610b44af83cd0ee6137c35447878a821e1a4afc16302ca013479f83f5089a25bc7a48977081e150c2a08df5128e233c0e790e4919f058c0b2804d1e7e34bc4af88cf12e1251e0ea898311c636ec489860d1336251a4c1c229010602aa4bbc16302ca3d24226804d1e7e34bc20480d103aa075c1a48977083612742d7842d1e8a3cf44b0c71512c1) (ReplayFast.packedGroup 6 0x57c5038749029e16541be8c05101a2334453909b0d12419460690ff0b8e419c60785e517de1124266880aa0cf162c1b986dd0e5630440ae8a3f099e1c543625065829e2034442815d147e057c503859106f2112c4ce880b0b8e133c36c8c0e980b0564578855b068a057451f815f140e1d242c88379029e0b1415d82c905822cec5e28c0f17664184606844b20ca1b646d786890d42300c84d8c05097e2c9a832c5c70bd618ec5f78883099a2152830c59506fa179c87f4bc785762f1c0a0437f82b2056c37786e306fd41460ac815b0dc20dee1bd8af6a09b363c412839c8ea7204440a8ff320ae0e743a98468a08708940f6504185e2075a475c44f11d52e161dc8b84898f131c32d86c0a05f04447a4c539026536c65ba87449b5f0b5c33a86da9b5b08bc0574dab89ba124a6d4c0350005369610681d89b2f449c0bf8cb69b1f058c001444f8766113c88846078c0e19a2516ca2d073534fe06a84f121a534ee1fc8d35889a4292697c8590f793156180801104e6092c128859f0f26075c0c38225069e079462a4d2d8602075a689c56f0e892f2e1c38bca99df08240ff8382997b19f416b8684996b094416582528fd715f42bf91110fd60eba655c17118771f8c1204bd985c2075a5dfc347031232f45264b93889a1944425865116622efc23d4a8987220f741ce4a0b8c9a140425885971ade11e23b7c489094e11da148c46921261bda09fc33705de0a4409f45818ede162c2c1858108c21454289815b02b20c1c08b476f8b02057c0ac815b02ba138c5ec83f5141630ec23f8a89195600bc3b78b93184a241466380c504aa045c1708d0a8edf2f64271858102b6057c1fa8a89000a2e4c3b74cab88fe1074655815902ba125424d80e7196a0a1c15882ab1936327c234883b10863f9c4ffc7e917c91dbe0ac815b02ba3094482811713fe0b843b74cb383ba05b261dcc3b1727282c5ec841d0b0205640ae84e3194a00145c94c3b97b20fd40af815b151230ea657c15902ba00140724cab874241ec2324ca5870e3ff25c9cb9320fd30ee5ec8a0b083a1604271815902ba30ec14380e718db125483f4c3b984a056c0ac811705c224144ff815d0002413424a80e515b700140634a0b8b0230ec5058c51184a24144ff8adb003a05640ad815d09c6045c1708c6d019211fc23488430fd22d5482f4c6d984a056c0ac811705c224144ff815d04aa09043f3905d172611aa628c15f02b2302a505cbd907ea282a61dcc3b17b20fd44a58a0b184a241421f4c3b97b20fd45058d4317b2057c0ac815b15b6328c0188cf5120a357408b82e116de05640ae81ef010e2d54415443f86f205641b5815d0036038c21f80e4984b309401780351921309664680311975304e39e912a97cb3f8c82f8bdb83de164a5ecc3f70b16165420d83fd02b605745ec8c3b07292f6640a90570b02138c234847f02b605746124bcf85c209025d4c3c7036a304a4b7c48512de41825c9c49501c92e4607180e7003612f23b7c0e301ca0a1c24a876e96d70a140644b5b84b21c5404e4b1b82b2057400c82b101c52b6e651802f19952b1e14380e693ff327c0178cc68be3057c0ac89fe8b03160458d85810be200c40178ac68be317c42c08c8d006a2b6a5accb5b1aed2c6e0af8159041a10cc0484afd82be056400b842f01192b1e669850d197528860c88cec8dcb056c0ae8a208be32d642c0815f02b627cc2f886e519a600d468085111b5a17e4695842d0b7a31242c1836b0e8a18cc0f782071752352a372c5f116b216040af815b13e6160c1b5850b0dca00d465f8ce50bf210b42de83f707fa2b1c25887450c6607bc1038ba919812b1e2de815f02b6449c1d68005003a0edc0318cc103b62c6a372c5810a1a142c2f8815f02b61b9456383f515112b1e676815f02b627cc68885f919d20e1c2c8858306e616541b583f707fa16f456381db03ae018c18480050caa44441d885a909620f5c3a285df0c552b1e2de858306d62c6c5e483b70f7e0eb443184b10c2e1d1457e46e58b0217c45058d39003a0e1c37245f196b22dac2c8858102be056c2ca83cf13e600ec5638cd31a5600d41dd8d0100da144403280631b5a0ff40ed85f907222c6c60988131a9606a40da88631b4a185c30c85b90c6a1c542f885ab1b512b1e5ac8b6b0b2216040af815b0b2a0f3c4f9803b0a162b1c01a8cbf19ca0eec2fc806d00ca018c1fe81db07222c6c6098813198206a40da886319b2185c30c85b90c6a1c542f885ab19b92b1e286850b0b22057c0ad8595079e00ec6748d11158e17e4036806500c60ff40ed83911636304c4098ced035206d44318d050c2e18642dc86350e2a17c42d58d0896d716046658d77006a2d6e2868cf496b316040af815914160fd44ff4b33a10605b258dc1ab18252b6e1bc837306fa0dac656850d19212b1e522850d077635da522c3bb19e9288612a80c49417057c0ad8a88916b2ccc1204581940605640ad88b5141600cc01c803719763234669858119ca045c48285fd05c2331c5ac8a211981282e45a83851406363c667802f006a329467d8a0b2146351a505c15902b624146b0811705c229145054a89801a0192522c15902b616042fc8da0916b280c2c1815902b6165421d8a451b1e333c1c4802f006a329467d85811b42045c48282e11ac222d46a385f91417))) (q (ReplayFast.packedGroup 6 0x24a44f380ff0ae215dc2ba84c9098a13342678b0b161a2bec58882e906be1dac27585e9101a087c1118abb061a2c3a2f4c59102b20b141608abb15ae19d441b44eb8b220de40ac88cd117e1cdc34486d70cb219bc275435f8b22160c1bc836b0d3a1b646d886d685d30564494815b06660ce456e837f0ed503fe0ac819b01f6057c4f38a3101fe007c55d40ff82b2066c07d815f13ce24a45188297029e056c1b9858b05d203fc1af82bb05920b0456e8b1115ae4184587844b06fe1dac2f486890d422c342a9873711962154833869f8ce21cb22f4c15901f6057c4f3830f0b220de45e086d9183e419c58985c70cb21c8445d887f13390dfe2c8858306f20dac34f86d91b62307a07fc19b01f6056449480ff052e056c1bf833506660ce45658add0ed6065c30f8b0f0aae2c4c31485e90d87160c1bc836b0e8a0acc329870e8bd3102439e85ff0c1642948078da08aaf0dcc2c5872b0e5a131c38b437f833603ec174815f02b2279c14b814f02b60dcc2c5837f042e088c5658b0f061a188430f8afb16061dac47784490aae1cac39c9067164d13ae3908b1286ff066c07d81591462057c4f3814f05d20c3c1b180210f6603fc204812982522faa186c59506fa17a487f42e982b21d3c3a68b0f20c22c420fcc15b02ba29ba0cdc15b06e6162c0ae82e9155e1cb40cd86710cde03220cdc58b06e6056c1748aaf0e561cb4322815914c60cdc0af89d7122228c42ca837d155a13ac87f8aab0d8607e4186830b14ee2a0c33c85a906fe0de41be8173038a066c0ec41f982b6057c4eb8223099e0b243a6865902b2298c0a7880d1002229c3ea86c50b92172c5508a710e6a07e4038807314fe18a455241f982b2056c5318911029e2f1c0fc8a870e2e29fa39ac15b02b2298c2c885950ab215545528aa90e330e8c1ea471786f20df4312819711260712361c15b05d22abc2c583730f2a1caa294c6450e2113ae0ad858b06e61cac396864512221c44263c58306d626e46d842e982b2056c531833702be275c518871306220ba455682c9099e131c38684eb0b8e14a410b822314fe187c55545298e261c34164874b02b6057c4eb815914c6053c4068801110a1f5483690951556187430f8aa514fe01cc0fc44eb85921d2c0ad815f13ae053c2ca837d21fe2aac11183630f42133c16480ee89cf0f3421690a4898f1d2c0ad815f13ae056453182970b06053c2ca837d06d6131c3a2876b0ab6139c2e390ff1556088c63044e782b2056c531855b0e96057c4eb814f09ce2aac111844b101a202c453871d0d89139e0ac815b14c6156c3a5815f13ae053c39c88c711962334876880d0d8a085c38e8a7f10aa18842218aa4898f1d2c0ad815f13ae0a5c0ac814f0d12131c2e386c31136229c86f880d042e088c53f8aab0c3e1cd43b544c78d120a5c3a5815b02be275c2c88159029e16542c5837d21fe36d455582230b9618344068a7114ee233445387350d82131c5a9876b0cb22a9c54189b50926193c12986a514950ba6188874b02b2056c531833702be275c51882970b220de40a7859506fa0ba43b584e721fe1b6436d8aab0d1219641118735118a233445b880d0e420b042948a830cea2a9a273c15b02be275c010801f154217ac538437f803e29c2174c7130b22160c1bc836b05d21d1436b86450e1d0ba60ac815d05d10a5e2c1815906d6057436e837f0e8a0a5c174c69f0d3a039a14bc37f0b160dcc36e872b02b2056c14b82e9020e040c3748a6885d31b742c1836b0e8a1a240af815b143e0ba4273871901fa273c2258443152e187454744e786c2133c164858b06e61b74395837b0e9613ac273815f029e056c2ca837d20ca21542e388a521fe1b0438b880b114603f44e78223152d228e0af815913be088c57942e98b160dcc36e872b06f60d842c1836b0e8a1a2445182e8943f05640ad8af501fa2a621bdc15902b60dea451c15f02b61c6407e8341139e29ec225861f152d1c660af815913be112c2218af30c3a2baa1b0c15902b6057450f80fd14550ba61af836109d6139c0a784cf10aa229438c42978dba160c1b5837f0e8a1a242c583730e5616541be815d052e43fc51282e9182228fc60782c9099e228c3d180ee85d3057c0ac814f05ca0ba451880fb16222c4c4f38a79161d28960af814f02b6057454a8aaf155a275c5128aab05ca0ba453cc74b0592133c111880d1147229c38cc7150d810a5e36e858306d60dfc3a286890b160dcc395815902b6171c82882eb05ca0ba438c8297155a03ec588429794621a240af814f02b61d3416484cf0d86226c45188a70fe221fc406907120ca41ec07d85590aaa275c5528aa9052e085c31486a514f141ee0af815913ce267410b8b0f0c3e2b2a838c15f02b241b407d89e7133a110c587861d160541b60af815b13ae26742218aab0c3a2a9238cc58b06e61b74395815902b6419c38c8aaea0cf03ec2988b12946305640ad815d146203ec51250658e9a0b24267913d0d8541460af8159029e056c0ae8af1140e304454a8a3f181e1d2c29882c9099e1b0c45188a510fe2674606861d17fe1564221885486ff162c1b986dd0e56057c0ac815b0b2a0df40ae876b06fe41445038a3f180a088c10f8c0d167643fc2f4802117dd30160ad8a950b160dcc36e872b182214c418e815915e2156c1a2815d147e) (q (ReplayFast.packedGroup 6 0x19e43364129816e03fc083810302b2056c2a6876b0a9629743148a53066a057450d89030a9229841af8a670592057c4e5810514ca112c1118591029e165484a85c70b921c6452d410581fe02dc083810302b2056c0af89cb02ba286c082802114b504160ac815b02be272c0ae8a1b061a007c52740b781fe0a5c0af8159029e056c1b985950b160df41b08105123629644ef81530252287c16480b70ae6112c221844915e62bac573861d0c4217643b58ac506f60d0c10b831d18c102de07f836102b204140af89df016e0084573801f061a2ada05bc0ff06c204a450f84cf029e05640ad810514b214940a980b70ed6153442a8883117a232c0af89df052e0dcc2c58af3133a0cf439c87330e560d7435b872106f502de0a980ff06c204a450f84cf02b2056c0828a590a4a053c0c785790f36057c4ef82c115d602dc30f8ac5042e01d429580a2816f056408282c115d6054c07f83610252287c267815b14b214940a7818f100e20cc080815f13be10242c88595016e008457383d5072e108c2fd8768858303fc1b08159020a057c4ef85910b2a187405b802107ae2b9a0c7c0ff02b204142a58aeb027718a40ec40b78b8e04140ac8af301fe057c4ef891b058a26741bd88830f66182c05b8ae88253054c0ac8105123603fc0ad82e9027604a42a4854d15de0d7c3b5415382b2041448d815b06e616542c5837d0e9e1d243a58af30ed62bdc87f84c70e5904ee0ac810502b6296448d80ff06c216441bc84c9098a13345768aef15ce0d7c3b5818f114614ac09d86d90db636bc350866f15a62b641bd831705820cfc0a9413b82b2057c4ef85eb027514ae0ac815f13be056c52c85950b1600ec021841b15d1063e2ca837d031d0ba60ac815f13be16541be844b08922bcc573818f8bca43fa094c0ff02b2056c0828a590a4a057c4ef8361029e16541be8855101222f484b812915e643fc2f2802115cd04a607f815902b6041452c81010a4a0d8414b83730b2a162c09486590e5a0dec3058ae9107e00ec20d40b782b2056c52c831d188600ec05b413b803e2ada094c15902be277c0ad8a5908120dcc2c589d115ee1cb43388ad3062a0084094410582be056c07f80fd139e063c54b844b0446056409d876b0e9204142a78361052e16441bc814f06e6162c39c88c9119621fc31d85c7067a1cac1bd852310aa133c50f82e90db50cf61b9858b11dd0ba632c88c5116e232c0a7815b0a461c8442a831709922a0433a8a90831f05640ad813b0ed61d24082815f01fe03f44e789070a9e0d8414b859506fa43fc2e382c50e720dec46388cb119a148c876818f143e418400f8a6c831f057c0ad89cf029e0b2426786c510aa1c7c221880d151e085c3108a7a827704140af815b01fe03f44e789070a9e0a5c2c8837902b2053c2ca837d02762a5c87f861f0c3618741628a7b151e0244174837b042e01c42218ce50e961cf45ba8ce10dae337450f86b90d76436a09dc15b01fe03f4483815902ba063c09d833d143d04ee0af815b01fa273c53d807108961d3c2a78361029e133c09d852b100d04ee0ad89070b22057c0ac85950a462a6c16282e90b7a188c0488cd90b9204ea295c7b51329063e082818f01fd0cf61bf835f01cd063e0af815b01fa273c225874f120e153c1b0814f0c4a18a4547807305d2063c50f835f152613145a1418f899e063a174c15b120e0dcc2c585230a3e2a6c548819b8cd61cb20c7c15f02b6273c22582230e9e16440a7859510aa201c44188330c7610942e385c9072e04ee1ea8a8c820b057c0ad80ff01fa273c483810506c20a5c2048159068a0d0419e876b14f62a1400f904f14da1f342ab8197031e356439e86c281ff05640ad80ff15e204ec606819b068a0d043b5861f1731066e0ad80ff152a0564578896d0b2a0df409d8c0d21fe0b14560831d0a62057451f819b181e133c16482e902be281c14b814f0a561dac2ad87391196233442a880d0886085c5ff8621173114ae0af8a0702b22bc40a7861f0c3a2e645ff82170ab2110c40542c586e6162c3958b750e5904ee0ae80ff147e066c60784cf05920ba44b6815b152a057c503815915e20de40a783730b160df409d8ac10e561cb4322852b058a0c5418c8bb316f219e400f8b3b02e6283485e81cc8a5725b40ae8a3f02be281c0ac8af102b60d141a0833d0ed62e645e284c7003e262459d42c584461d6a09dc223099e0b2418e82c502761d6a275c7a101dd0b16298844b02a9066e17480ff12da057451f815b152a057c503815915e20a5c2c88379029e0dcc2c584eb03360b1415d82c116762f145d9906106fe30343b5844b0ab614ac39686d7106e2b043448bef0a6213343a8452b82ba28fc0ad8a9502b22bc40a786590cea19c46018ac10a56132446042e981fe25b40ac8af1052e056c1b985950b160df43a787490e96322c606876b158243fc30d8a3a833703fc0ae8a3f02be281c0cd801f1675066e07f857109d6066c14b82e88ae325b40ac8af102b60d1419e876b06fe2f12275c15b01fe2a540ac8af106e6162c18a831d17661a7c56042e982ba28fc0ad8a9502be281c0ac8af10b22053c1b190fb0f4222dc0108bef106e0ba460184c901dd0ba632c866f158214c4390419b82be281c10f82231676418460640ff852e057c0ac814f02b628c40cd80fb061e) (ReplayFast.packedGroup 6 0x56c08d80b7020603fc20481278f9e041a092c58306d61d1405b815902b6046c688858b06e61cac686810319f60de41be86470c92325c67884ed024a05640ad811b016e040c67d85fb01fe102409386e303ae076c5f8412782b2056c08d80b7020633ec2fd815f140e411c6028ced042e081c1b64125816e05640ad811b19e234341bc836b03b2081c67682b3051e2f82081c3f907fa075c0ed81d903de429420e838702b2056c08d80b7081218a4313842d040e0cf467a8ced1a22040c2d481071a1216bc2d58ce91a0a06b46de41078bf21dda081c5f90812040c3bb8d0882070de41b9837d06d6190c32386491a1a325c678849b0ecd0246093809102764292048c15902b6046c05b80ff0f9e024207fc40119f502460ac815b023602dc0488cfb0bf61c4c2048bf08123040c07f830f024e1cbc083809102b2056c08d80b7190e10242c88379029e057439e8d0d0e1e168c2cf86530ca2191436b8d09024a341435b86390c6e2c4451a8b1d0a4a17fc84488910d2a422c19982bb0a92131440541259a120c3c31a815f02b2171c2f7818f02a62c444f58525133a1ec4092418f8b8e33c4204837906e609544da8285037a33b40c7828f0c0644b20c7c15f02b22b0c0c789da82a7057c0ac8153162627b40c7c99d11061ecc50b41538b2205642c5865d0cb6124c56a40ff824e041c048863502b2056c08d80b70b220de439e8d0d02a62bdc387860d0b46167c3298645157e1b5c6848af50cba1adc07f8ad282a7054c08381270e7a056448d8091016e056c08d859106f20b1468286d915ea172457385910b2a139a0a9c15902b6046c05b8cfb08022ba4094c5950b161042093c33d020f05640ad811b016e344408380910c1616542c5883502522bc45748ac50dc2049c57c412982b216542c586e90dc62bfc5658b15024f18a48528410820f05640ad811b016e34442fc858b06e61cac0488103190e160c1bc837d06d62c4c57b85250dde0c3c5908745020e049c19a833305ce2b445718cf10c521a9452590a5192e13b467d412782b2057c4f682230812053c1b187b3024e01040218bf0820f05740ac8a37125a0aec1648ae306fe2c72082c1ef02be056420e8128812302dc0ac815b0236057c1b9858b01221cac6888105020e2c4c57b89ed0dde2c8430f861d02a604a4568410786fa16540ac858b06e6024439580b702b6046c688810521fe160c1b587151a12063c578891b0dc2041c57c418f8b0605641b586e90dc624a458a810793721d12082caf3161e1ba458c409182b2024419e81050c3e18a45824105867a02440ac8105159218745664105867a024408180b702b2056c1b9858b02ba041c0a9892b160a2c6431181050e59054e0ac859506fa43fc30e8921058a2c22083c73d02b2056c08d8c870b220de40af814f02ba1c4c298831d0e1e191436b81530c3a2bac51789e3020e2c1a0a9c31d0a62057c0ac814f02ba28cc57989e9162e041e19a8217059208fc1b14091816e05640ad811b06e6162c08388ef083a057c0ac859506fa054c87f861f012232ec0c789ed00ea2b420c7c15f02b20dcc2c5872d031e01d446f82c4831f24645ba4153883a057c0ac89e902a62b34094c0910251054e2c5837302b22c64396892b02ba056c3128104820f1c4c386841d0dba02dc0ac815b023616441bc815f0e7a343438786530c8a33c436b81071976024430f820f19da1b0c1478ade820f05640ad811b016e040c643815f02a6041c4ef8af300ea187c562415382be05644f38b0f0c3e309a083c31d0a6205640a7815d0a96041c0a984430336187c514818f159d066e18e853102b2053c0ae8a33162e063e2678809212e04920a9c15f02b2277430f89e8820f0c7419a8a170f561fe41774103816e05640ad811b02be16541be8a5914c6240c4e5810314ca43fc1628a690dd23444386861f0c3a054a081c15b02be05644e580b702360dcc2c5810314d21cac19e81070c4a188c0a9ca5301222974094c0751975041e2c583730e5a056c0ac890302ba04160a9818e820718d40ac815b14c6296408d80b70b220de438986e90c1a3444528870d0e7a1c3c68685a30b3e194c32286d71a12299c32e86b714aa03fe68289b50bdd02de2c8837902be05640a7815b06e6162c0ae829701fe02dc08381031436272c0828a650e9e088c225812903361dac19e83390e561ce453488c51192437c2918311116e21fc40387210c76133c32c85c70db6299a0cdc12902b603fc05b810702be056408189cb020a2994225874f120604240a783730b160b04174830d133a220c0cd8854861b03fc05b810702060b04094815b02be05644e5810514ca112c111874f02ba286c14b859106f2053c1b9858b06fa171c18686890e7a1cac534852306221834404884d10aa14b445b90ed0e42196436d8a670592172c5a98363149e29541998173136a295c15481c4861b171c0ad81590b220de436c8a670b920c3452d419b8a46147c534819b14bd0c362c8859507ad0ba60ad815f02b2272c204859106f216cc2de85bf0b76189431186d914a6024452e8a6700ea33846658cd9198217242e5868f0eb90b060ad81591206057450d84c5099e29841af8a66831f19ac064412982b603fc05b8103020e05642a58a5d0a9a1dac48183730b16188c0948311061629a452a872d02a7)))) (q (q (ReplayFast.packedGroup 6 0x1aa427b848922311cd62f582c10b3e390c72f8e5b0d3a1cd43a8c47f16cd1a7639e869c8e6b395412c8e630e2a17e4390c669111a2224447913f10c642443e283950b12183c0b845eb85821c843a8873d0c4617ac3438735090a39e42168c488e6b1a5427e86e105c2138c39a47518e420b042f586870ea211fc2428e79001a10b41fb80cd026204ac49c875b83ae1d4e43e83088ea31d4427183f9214a0ff421683951cf239f440a82590e2a219c642475188d220e4801839507fa0fdc2168e7916b639f22f5ce6d0bd63992390c2c10c461c8439e86c50d2a13f437082fd0e6e11fc2428cdd001a0e0c39cc0f101951cde39e869509fa1b8417e82e109c616c436286230e6e1ce439ac7351a16096466e4739998e0e0c367861b092a146a39bce45197e1cd6362859f0b3a16c434a84e309fa11a4370884305c20bf43f4905f07060a1c399c6cf0d551a562cf869507f11c86026859f0b3a1c0423f84851cda3a6400685f9019a40ac095901920ae22c471f80d505d613c424a905f0df21c7e143872f0d651c761dd87198356016a38bc5f91ce11c061dd86fb8ea60e4a370c59f1756075a362c1e919fd1b0e0f786328d77103c2cb46b98a2e024234fce47197e1764725469d8a16230c34ac40f18551a1e72385eb1c9d19d642189828bb3167421684b1075a0fdc3f290a508aa1762337d05b076a19b6271866b87fa0fe232dc4850c3518de311859f0c6e188c2cf81d903ae093410581e9053917b62cf873d06061c2c2f681d68c773a642f58e7c8c730db431bc24f05f20bc414ec29d0705188e0f1861f8402075230dc467107620e47f990030bff0e543a383a08bdb1c4429b8b3c8bd710b485283f709c60ff436945e98eca11a22ecc5bb141517260b2912c8af300dc4cf457782c2408a2bac3871af915ce2fd8bb8866716dc3e5423f866608fa2b8c1651b51156e2d78bbe8ab305848274557806e2e2a0aac74d02a9153e6d68b7e8a9732e4859453183fa312a111c5b50445063e2da818e8a5b00545d841c98caa11f20e3c1c906ee071a295c00d163d149667590128a470564658451f8b5a314a28ec64b2141146e3258b9a89cf19245c144cd840e34c2263c655216113162de8c1c8987136c6d7444b8036203a1acc3591a2511262e290ca88470b744cb441789aa2df21f7c45f15790f561a6870086ff1504580437b8caa094a1b6c65504a10d8e2a28a8a86c31a3c2eb435f890a0d76633849b16e50cf6271849508f90cde1e3839284f706940d381bb037209ea18ec45301550c36197853d0e550bbe1c285c50b510ba61788cee858b14742bd851a8583193c155824e852f14dc394423f86160adc3b6419b86e6162c396414f8e8a04fe32190a6827b40c40c9413b8e3621443344125883a3fc208dc15f02b22c0c50a80711745041632684b108f9040e21990a4816f192413b8250813716542c58387082102463e78125013605640ad811b016e040c67d85fb01fe02440af813b19d227cc6488033027a053c688870f0e26186443888771fce20bc1f883ef020a274c5028525066e04fa082c41d02b201cc0828cbb0f9228820a7c15902b6046c05b8125020603fc67d837906e60df41b5814f071226342768c96829f05640ad811b016e040c07f813b19d233ec2fd840917e21b74092809b02b2056c08d80b7020603fc2c1836b0e2a08fc68487450b5e429a09ec0b702b2056c08d810302be049407f8091029e007c4e98a051422149418783370a9e04f20a7c12502b2056c08d80b7020603fc048815d147a291c51183370a4a053c09fc30f027d053e1b9858b02ba1b74374872b149104ee092809b02b2056c08d80b7020633ec2fd80ff02be0dcc2c5815d02761cb4684870f1a221c5430c8a13149221e43e2801f02d904ee05b815902b6046c04d813b0e1e3444092810319f617ec07f814f0336186411fc6870dc21b8c5fb419b82b2056c08d80b7020633ec2fd80ff013604ec0a786170c6a1c3c204858306d61d143dd819a844716ac36385ec833716ec0b681a9031e2d1c682418f8b561b1c2f7414f90ee21e489f87c5185e0e440b8847f04aa1a142d583c71a0904ee0ac815b023602dc0818cfb0bf603fc0ae87130c3221dc43c913f0f8a30bc53e8170824b162c08185950821026e0ac815b023602dc08180ff19f60de40af83730b2a162c1be836b0136192c321864f0c9a1cac6888d0919e2325c38a84ed189a105c4f98ce9050a130a04dc15902b6046c05b810319f617ec07f80910b220de41b985950b160df41b58d0d024a1b7447786450ca6194437d8d090dae33c464b814f1922105c019818f013604ec62685251545026e684871d0135063e2a7855502a7343c1f8414f8812057c0ad89f319d2076412c820719da0a3c896409b9a121c7c678836b06e60de41be8c970bf616440af815b0b16053c04d8c9113e633a41428259092612145da414f82be056c4e98a05066e04fe177823f0ff9026e019840901362fe409f8073202a44ba04dccf11a12321c0a786b90136411c5ea8cec81370cdc04d413b9a1203fc643815f029e056c2ca858b0276324420b8bfb1546315c5098337061e1ae404dc09b0ffa0bba09dccf11a120de40af815b06e627cc674828503b2369412c862919762eec03989fc824b05640ad811b016e34440928d0902b2) (q (ReplayFast.packedGroup 6 0x2d32403c4890b2d1f2e3e587fd8f861f343fcc1ab179206443efc1db22011ece7308cc10c7239643d98e5b0f9e17e43dd8e628f9f05842cd87cba27e1f261dd83928f6718e472c849b0c351a1e0b0866e8bd7066c2cf8e431c9e17ac72384cb090a392c2598cf28997058c34384cb1c911a1e723842d07ee42941fe8687072a392c89f850b0b3617e472947ab87720d7a2f5ce431ca216842cf87ab1c9617ac23f8cf3001a17fe81c80ca8bd7058c2ff85eb1c9117fe0b187b30bfd1eee28588c3172642923d9c59f092a354c23e8e5309c617e438a902b10ce22c4331868b0de517fe2ff859b0bf2394c28588c3214a0ff420e8395228e0e822ffd085227e17fa3d5c4850936186c34f45058a66165a23ac6b50a350efe28e86c5077e146a1e4c6391d05066e0cd84750792058428287ab08fe1eca3dad1151ce91ece88a8b671ce91eae23f84851d0600342fd84010f2a43cc71f479589de00e480745058c7214123bbd0270ea306ac0b7423d83b62f6411e43e387c611a239ac30104a1141673985051cb118de7ef81ab22a21f7a282ce830c6e141473346378b3a096431b871989761c0e00d83b28c6f0edc38c4505999e18da1e4c5b10b3e390c7248e471c9e058c1e4847f090a392c258847887931c0c72584b1080217ec65f8c2f1026400c5c483c91c6200e43ac43c98b3e167423c847d0a66138c28283eb083a0eb46b783c90b2d1c0e20086d30b3e138c27684ef1ca638c439e869d860e1c4214ecce30725066e23a829d03363a0c7278e8b094b1d4431c419b88ea0a7434e819b08fe1c0c2fd816109491c0e5b38e7e8337066c31cc5fb08020ed20cdc6231cfe18e4362819b1cce19a612c86058dd21814303c60707291816304860502e21c0c33446e982c240ac63883b510ce1f14334861102e118e666781610b3e1874743902b0e2a219c33482590c72399a34ece431c92058c2f5c5fb094b10042cd913f1ad50f966c78c70853b188c252829d1cbe3a0c0b185fb0802132c3b485eb08fe00e427182ff1c7d0a7625286c50c46121434f8161090a1cf42cf85b10dd2066c14e87350d390f861f083e50bd11cd612c84850e6a1d96304860502e23214381c8670f811a762658e66853b0584242902b076a406434e82591fbe1d94143879483371cf42cf8303053a066c38546e9890a39646608c2f103220543f49057053a395412c8fdf08ce1b8614384950a390a7684f830304160a74126469f9c8639240b184cb8bf61004265859a894b129472f8e831d32058c27685fd080217ae2cd882f227e40ac82b83eb0e060e42252c4a502c212142f5861d205631c41da901920ae219c160869d04b211a46c78ab5190a0f8c3748e868d3b1004733461d8bf217ec74345eb9cb2398c2f0c4ed0bb3100436944a5890a390c7248e5302c613b42fe905a88eb11d416085eb0dc21a7c2ec82590c3a167c252873d0d8a1a7434a85b11cea13f4216872d07ee304c1fe85e10bba06ac595914f165912962f585d90d3e0b0425245d99cf233742ec8e8a894b1eac370861d04b212943bb47ab8f621dc42ec85f919c91dc62fc8e7c894b167c23f87b3094a42941fb87e5081a1dc428087b48ee3312473a44a5884e10b473a800d08f211ec06684a50ee11dde390876b885a0fdc1fe873583563312390ce7d0e2a1c82370ccc71cd21764732461d9982395c2ec8e5a88eb17ac160859f0b3a188c39a876b0c3a11d439e86c50d3a1a542d88e8b19a639a427e82590dc20b8417e83830d9e1aac45a828703b64404415447588fe1dac2d8847516ce3a2a3a0d033203616265ed8fe288eb162423f804d0b3e096423a90a507ee1f9420687ab0eee1d043d887b30f6b165c25284788f6705740ad80c88f6317e474747778b3e16743bb862b0aba177435447ab84b231c43d0c7c502e2076c0eb82e10aed1e562cf859d0c56177435544758b1211fc026876508ea18a40ec81d50ecf0b840ed88b488eb10c4213859f0b3a1ddc1fc840f0ece1aa423a86cd19a6165a3b3c41d092a0e8440d8821204e40646554765883a167c2ce8c710b361f14819908502e20e840ed849503aa07bc3148fe3050e1aca2c4c47f009a167c7368e691ce21c5c38a902b0b363fbc458908510c611e42c484950c6a0e8420e87668c3b1dac2cf861d0e7a1a7434a8e8b1cd213f412c86e105c215dc12087e7227e0e5430488b48c3b1dac026859f0b3a16c43b2861d19ba3a2c74c85f920560ed480c83fd07f20fdc87784f70a02109c71f859705d61294366905f050e1aba30ec2590c3a0fdc1fe8395076a181e40c88150f8a219c30381708c3b09642cf859d083a109c218861d0f2a18a40ec81d505c2076c0b887bd0f823fcc80c8867074208f433384950f370a1c35a86ae8f2b167c2ce877707f20ff41ca8811102a3fcc43383a10cce125435a86a88eef17e42cf859d1d1e339427b8597094a1b34354461d883a167c2ce902b18e2166c43387c5210a199c0b783a1073a1ad40d48495076e1aa430e85f68ecb01347368cc71cd239c438b87152056166c1da8867210a0ff4331876507ed1dae026859f1c9e392c34e8e530e2a17e4815859b1fde219c458908510c6162431a8767083a0e8424a8cf3197e198c3b2c6b50ec91d9e2ce90a50c56138c39786f28ecb167c2ce841d084e0e8424a847d08f2) (ReplayFast.packedGroup 6 0x1dfc3e141f985520682093c327063e075a04ec19b013a07e423f81270bee391c73c8e7302c2167c23d84e30bf6100439b8d6910ba38da39bcccb04aa39f438a83b503b61d922fbc1270b3e11fc12a87bf02c617dc66e8e4f1d0617ec38d859b204e400c4178d2902e200e40ed87771c7d17de3df81271016223c2fb86c504aa17ec66786230e6e0a1473382d7059618dc14786071d0917de23f880b111e058c2cf8479092a095438d859b204e42140b8816f073e06a41db81db0b3e11fc23d84f90b62075c3628303050a003416b85f70c7a10441e98066911f058c2cf847f08f6138c12a861d0e3640ac81388b102e2076c447491b88b21042447c61d03ae0b842f58ce50ec9202e0b1859f08fe11ec2718479092a39244058d6910ba38c2405ce49197e058c23f8e530bfa166c842839f07161d940ed81068f7f049c23f8e431cb20584660859f08f6138c12a85fb08021c6c80f9027007205c471981db0eef35a43b2c87d001a188c0eb831f07060b5413480c702560c221dac1710c32218c3df41278b3e11fc23c847b09c6125412a850b024e0ed473c8e7d02c21dc438a871b2056409c45881710fc61bda1dac59f08fe11e424a847b09c6142c093847f076a17e42cf847b0a1613dc23c855d19ca22342538596876b09542cf847908f6142c1da872182c2186a2f5c7150ded0ed60b084951cc617e444741279c86393c7238e5302c617e438a902b0b3622c484286f7073e0b841c5812683f3066c04e83b51c8e39e42f581f91c8d17ae66582550f761dc439043b5833617ac34f825507691cde1348303213e0e0c1a7837a8bd717ac04e466f84d20e0a2f5c19b04aa04ec2f5819b04aa1c722f5ccc11cbe1eec48d8e628277390c0b18cbf1c9e1eec72985f90e2a04ea04ec19b013a26343f282550bd6396c33789830f6a1ec4362828505ae0b2c3038e8d0dd30a3c31b466f99a6167c33789cb0f6119be0b082550c371ddc38d45eb8fca09542428e5f0bd6260c3da85f91d321b1414282d70596181c74b849b1902202c3f046078b3e167446345eb99ba167c4e58e990bf21ed204ec19b013a1a7c12a81f9076b1c741da409d833617ac04e8e5b0f9639d22f6c6e90eca181a04ec2550bda186c04e871d1cbd02760b0809d0cdd186e73c88391cc917b60b082550cde17b404e8e788bdb186c24d871d0bd9027604e86068bdb397c2f68e608bd7392c7238e4302c632fc12a859f0bd617e472989cb0e6e3914728849b1902273e8258466939709a4181909f03ae094c4dac34f009d267e1dd805a8bdb246c2f68e62933b41bc1ca4997904a0e7a098c00d026207a4031499587762faa4c6ce79090a39d24c1ce69090a39b24b7c58d12db1044402492d80d2116403146bb881a1aea251c59f0b3a128c26c8478925706d44b04929a14a34ec5ce429f80320a7c6b381a4924320641c9491b8bf21ba248cc15d02b603123cdc819102a1fa44338fdf0f36199a488c2290159112625183cb0891241e0b791290f81115631e84550bed240e103854a918b096446248df803a2e7a0cdc8bf0335232e60c83928cdb19b423448c78e7a1aaa462c8c502dd20e612c809d072a20643e287e90c2305c43f18ab4813b0ff41fc84e308d2027441c8611221123160d48d1b1fbd230e154824e91830ec424948bf801a16848a448bd809a22ee153824e914b19b41ca46958e7a1a5242ac2070345213623f859f1fd1201e24a8b4c8fcb393c2428e4a8f6b058463887c503562f243ef8c408f67126c55944a980360f2c25483b28bd7166c82d913f09c60fe41fe8d6a876314cc29d83f88337066c3d9911507610fae20083ea833717ac0cd87b3222a07e22efc03900050ed631c8e5883f318e4739419b8f66167c2ce888d033611fc1d8842d0fca42941fb85b103f20ed41d6855d0f6a177a1dac59d07691ed62cb84a308f1177e2ef8cdd10a9177e24287b4876311fc2d0859f1cf212144268e74833722343d985eb0336167c45183b1092a177c45b8e791996229423e880708f122de2ce842d223522960b0859f1cea19bc452846909c60fe485283fd081e1dc41ca8c2b103218a43f4909f1cca229e12c8c80914b20e48139003072a18245e445df911a16746708e7b085a1f9485283ad0b620ed61e585df0b2e158431543b191460ec42ce83b5114a10b450748a599961eec3b8480789ee140440343b5911a167c1da83fd07f20fdc27b8501085a332c2cb88a1894e122423c43b1876239d4669888287630ec44508e78876322941d881ab0ee2229c1fc90a50d2a0ff43148cc5213e096473248a782c2138c2328839204e44745e443b18b3a10b400d90a50762138c1db896e914b058481583b520ae0ff423284e307f1228621690a507ee138c1fe88a108c9228e6608e57110710b485283f710ab006c6cb472589c6397c66084651cb6140428585971cc61c942518d6f0e2a31923d9c5eb03361ecc441885491370034065488f8b3642145a648858a1611ea441c47f110a220c3be83bb03561ef440883910c1205b2446c427081a0fda444c81b073d22160b0859b0efe220e00683bb0356032c43fc0ed005921e6842905d10ef0e8420e8b5c90ab11fc2d0859f1cbe121472d884d801a17fc23c483f9b4e0e4a3d9c7cb0f6520de181836c90670eec415c393101f451c1cf480b9fe6))) (q (ReplayFast.packedGroup 6 0xcda595c42d196d2c9e1e381b5202d2c8e0d68acc88bb304c319845708b92c862ce820d0866075431783f7046231ba58fc42d224d215e00788569197005446544d388b6134c1e74b1d85c2074258cc747072105d62d681748a9700742a54b17870e355a58ac03516273fe45e44b118b5a16a241cc48510712c3e003800902e919b642188190cd92c361c289b89617005c57242df802e0b7a584c01d206927d632189f495f7319c1478afa960f42143514b0587de023a1aec3b906b92c0e8198c6895ef126c57b4aff890a2e1a084c10908d5281e1dc89eb210a44fc50349ff89360a3c4ff89da95f727fc4124af98b360f8c3b44af7939e119c41d88431fce1fa402b8c8095eb0ee40d68762833306f40cc405784aa08ec02b49cf8936273c8164af389a21aba578c40b1bf91bd63a4874b0de92bbe24d846680bb0ee402e89ea82eb16e40ba4aed8c861b1c33e45eb8bf217aa575c0390ed11f7e81987de95d313c47d0469d8d3a163a573c16302c23a6a571c2f303ad1ebe0d487ae95c3076c538ca7103ad259612a81a912c916262c4902c95bf12144b041258b36417443d84ef0072049256ecf1f0bfa3cba56cc039006a39fa25bc5c1096d2b5e76d80371c7d281612a8a050d05299e2428a66824b1254092911095ab121482d4ad389e2185a35cc36b0b160dcc18486b895a313bc7af4acfa27e0cda566d00502d92b2e5e98682818303043604a3f916e427c0ed81ef147d1f7e0d687de8487125412143b584aa0ed2561cd9b15852b2635a8b4e958b33043b98dc295871dcc7104ac1839e024255fc0370066370a55ec6430d8e1a0a55dc4371d092ade0f3825e95671b1c354474182c61d02557c49510bd2ab6363818915571a0c186c30d0cfd2aa61c18cef05f607420bacc63037a061c0ba818480af015c0c94aa79a8e1dcc6fc48578ee6079c3bb454b90ae08142a54a1182c62842552cd450d052a8e43585d0954310cc1068b23011d2a6e78a85ad1f45298e53185af0b5a3eaa54cc4bb10bd2a5e75485ad1dd52a560ae858b06e6056c1bc859109262daa2e6c40b03ba1732549c5ab1ec12a460f38a7111f92a3e1e38bea80fb07bc03e4a8d89624442545d13f105e2b841c843e3a27e41741f183948dfb1bf41ca4a8782c21da225bc4b7086a4442542c51107f11a7631485110d392a0e0188dc895030a641c14a7f8f9a064a53ec6790e1529ee205802f20ed29e6197870a94ef058c0b08ef693cf00d4732420f886e083c63b89e7011d2176277885c94e307541708fec94df417444b466d8cda0e5216fc42f15fa0b7a536c8431032299a534d13f20ba299e61b8392946300d45184a659f3a16ac7cd4a639e2e16ac78c4a618d6a1cbc35448ad8bf622b252fc03909de17ec80848ad880222b252ec2d10db5296e20f8bc310e529661188cd694af0bf40ec4a5594ae16b452a4a5794ae3a92528ca510b5a16bc7df4a578b563a9a52ac5af1dd122b601c84ef115a12148a147898f121f0a529c6b50c0d294679185ab1e4127fe81989fe949f00d46ed4a4b883a30fa524c73d0e21291e0178e30947f06b45999098947b102c83c4a3b8062000a426c5af0b3e1444223830707f207944264a3782ca13c41758bbc946b1f343f38be4946708c487f4a3182ca41dc00183fd108630f41fc4a2f8b5e16ac6f64a2b881625ca514c4851ab52896018904e94471f9c12042438486039a510c1cb03011d063a08c70943f0b8480d463784b218da366c6cd13a5286e28890a4942f44e44b94a13a00a05ba508c0350ed10ed638983b48d470ff4351839c94170ee44128819140f0e743a38972940b1ad42eb49fd8b3a27b62198da5041a4294382863293d706b43e187cd0fbf05b43ef909893d31fa40d48b570481279e11981a280ef01dc7f149df8e7a18b24eec25502dd276e412884310ed275e147876293a712ac28d46138b3a184a465c8570b3a081436f852d19a229aa2f6c48504b217b20e6c2e11b49068e0d181a7059a073230bc485119517362cd8fef0e3644fc43190270722185c2e6816c93a318042ea457785d617e42bb460f968e183c1c848df83b6204a45fc6030ba922de18181d68bd313bc01c85e8914b0eec41f484d93ca1c3a25cc5ab0b3a1cf425c8c12902708340ea47e5a0ea0cda3b5d13f11491c9685283f709c60ff446846fd98ba204a34fc3b9204e400c427816d12e6183e30785d48c7717e4731461b8dfa1aaa09dc1e303ad027604e88df0275066e2af8d828277027409d819a875312cc1d9413b8752213409d43c98256031a09dc25507920ea412a813b0c3609543b5461b8c0a397a1d4c255075218ec3f288bf13a205842fd861a8c770ea412a83c98792181434f44cb8bf644e21d4c25509960ea445f81ab02de1ef47f3819103de22fc26583970b3a1ed42fc842d214a076431987050c761ec21d4c8b7099609542d0859d092a003400583a9214a0fdc1fe840f081a0e54662881520ae06ac39244cb872e390c3f284ca93a33a0c4e5c4851cfd26362c3853b1009260e2cf82f904a60d3c0ec432785e20c9c0eb492da14a0fdc2ae85350a2d22fe72f84851cb5027645f809c911f0a1419480c690170b5c36d47bf878e06d402d477782b6057c03147658242042a1e4c3c91c9d1cde1948327125a0dc41948327015a018a2fbc16f005a) (q (ReplayFast.packedGroup 6 0x58c10681fb1299011600f833b041a253200fc04d013208fc00f826d043d007e04c804d04e608fc10e80450812013417c8383013208fc00f81cf04ce415412e804c84df060c12ec59f049d08fe022801f069e10240268099044208d614d838284430bc46cf421f85e2092a10ec24b009907d62a281328133007c0b081630132081c72141978b46093a0a0c16102ca0c5c32e895e81470c4c12e40998146026209bc26f070502ae134804c8147081c00f40998146007c022804d081204dc49380ab12c602641c181410602245c6b988ed134e15b44d98999067e1a4415f909d0ef223320a0c963009a05840b182530496193c32982d71e020d644d7868d1365026602682f10156075c02682f112d60dbc4b1816102c6346468a80a30132007c204804f21aa255a055c0a3008a0134204814107060bc488680ab03ad050614d804c815707a408e801f008a01346b982ab0afe15bc05588f4826f028c022804d081205840b1813502f22b9c09b814105360e0c178896b01f6243c1948331171e09444d88f030c921c5477f4141809a04d40bc8ae702c2058c68c8d150146026400f80450812258c0a082f10606073c1c18941056a07443f8880106260c6c18c89571362243c13585450e5105064b1816102c6346468a804d081205944b5824b219e03ec781890f05ca0ca41c182b51aea0a4a051c01f009a05840b182f906aa0d3c101835712d605e44938ae7136603ec48790cf06c624cc7814099803e082c0a088f5043e24d400f821b1282073c0fa80a3008a0134204816102c61d7c1c181e90496065c72180991bc5028e02682d3014507d600f814111ea086c4a081cf043e24d402681730146050447a821b1282079400f80450812082c1c14141808a0f4c4d6821d0442250449a814103ce02a20a0c01f039e01342048141032e080c3af824a8283007c0e78045009a070c50680a3859a092a00fc94d003e086410b89ad07a623d200fc94d03ea0114026840902c6028c47a8235124e01c40f987d90fe6050417882f9070607444b182cd059e24d400f890083a30ad40a8c16502c60a4a0a0c94d02c607d405188f5046a249c03881f30fae1fec3ea8157008a077c204816512d6054448781d106c626c43a5831110020ad40a0838283a30cb40e8414182ca25340fa8235124e058c05188f500e207cc3eb87fb12d6054448787db0faa055c0ef814112c625ac1b189b10e960c4411f880112ae0aec0598900828325ac4a680a311ea08d44938071009a05e40ef816306a60a8c4d98e331cc603ec0a08932846b253405188f5046a076215fc04d02ca058c15a829b119108d60fa8045009a10240b2816306020bc417c8383029a0ad414d856d12c6266414980750fea1f6c0f941f5809a0d0c19a8341136625ac493830111d9077e84f804c8147013484f804503aa028c056415181f60c3c17640a38b0e116422f898b135a182c58089b0808b013410883710402011447a8237045e08cc5e189350146249c5e388ed0ada18c2051c04d178625044a6816102c605441a081f50fae028c3e9803b03be22dc18d8319136205061b1890e814726b43a7894102c21f5c3ea87d30146243c18c880103be0afc16380470c1a255c4d7898b136219c44f240a38266150c2a28b60808b08044a68371042201340b18141126a08b411a8941178626b4051892700e20d040f987dd0f32286401d8041008a243c4c585430265151e15f8800828306a4100894d042201340b08163084a151c72181e112822f0c0518927198605022a3c201129a013403889270f26028a212c019054e067a0a0c141003e2f6448040a3840225341b4804d130e23b40a689b30a8e15b42b484251332269c051890e8283055c0b18071068207cc00f87dd0faa24043dc880102820ae42aa896301b2269a5ecc3130632255c059890e91930a4c4b147ff84e60602212c57b06e2188c09940a3888608440b0816300ea0d0c0fa87dd0fb61e643ff88c90146109484e8041093625040f08e4a97ab2ef477d4bc786d208a4117814d17870c040e84bc1815a188c2a7456f8afa058c2b785230ad226cc4d38bc117852f1632790a69787398404b8e009783235c02686890d161a444d78963183e2f4c5dfc5b3093d2a06026830306020b840b0800102c62a0409a898711da148c77d863315ce3c0c69f85bb0b7a3c045dec49b14ed2a060b08163150200645de4a8182c2058c5408bbd9c860f4c46e4a81809a0be417884091a922a045b54bbb83ce06025dcc55b04a12016323847a81030194229808110092ed62d18bb387f211ec23e853b176313444944b5f96be1a0a5d5c533091e145a498c0331261132e2658880893f16ac24f4ba384ee43d25cfc4850cd91a7634e8a1a973b1f341fe9020973717043fb4a4d850629325cccd3b0a86106a392c4330e492e4e09589b6971717e478e4b838b823cca5bfc3bb03561d8a52dc03714b5083e2de820e8667006c1994b7d870e42ea5bcc38721852c3e2d68b0e93eb16ac4fa4aed8b562bb24d0c01113412dce1c490ba96d716fc8a544a98b6e12a238cc5c10e311496628852491ff006447f4b5d8bf634a25adc30710c92d5e2fc8f34836317e475541af836206bc86c4b5381da23a25a7c00d1c512d0e1c2900c92cb06244b281849677081c6394b3384020e0a596cc0119c6) (ReplayFast.packedGroup 6 0x14620a8c0df01d60134042830305f20bc4180801f081207ec0fb838304ce02ac1668151009a021417c82f1081207dc1c1801f06020c0c07581fb01be099c05582cf03aa079c7a480c50022037a0fbc0df03c2187a0cec00f0ffd05fe13a85af0305037e026801f010a0c0418180eb048e07ec32a82f903ee05340e8816102c6390c17884090b32098c1ea826f04020e0c14d824f01be0b4c16a801b01ce29dc24a84a714b63be41fb817f0d76378c054819c84df2a04318426384da0132123c04d010a0c0407581f703a205840b183031e062b9c00f841d04c6091c2168f0114ee09bc24a84b520fe3bea137c1d102c2058c026801f010a0b84075830115ce0c0c78181f704c6091c78082c104aa0aac1c38bc50b76193c2cc86b30d5e1cbc35a86730df23bfc45488510e2a1992136cb67096a0aac7fa82c084c701346c182c50a322fcc2c384b30875091e20e840902c2058c216842714ee31f477d84f70b2e013432a84a708f211fc45241f7841a07da10ac5bb0c5d07ee13182c483ef07dc0e880eb009a02141818301003e004c049841d009a058400081630b3210dc2198a771b060b1477c865508f20fcc24a900883ef058c0b0804d010a07441808ae705f20bc417084090002166409a810d00261e9c41681f705360e0c17481d5045e023c20e843307e63be20fbc085009a0c0c180801f01d607dc05582c50a2e10cc0fd41f782c6058402680850606074478182e10b320c045738001026a04343d488b303ee1bda108c04d05f2102416982e9191d0746075804d010a0be4180840903a20534153820501321b7c2d181d50ebe22ea0e8c04d010a0be4178840903a2065e0fe83830532006414f80df032d0746026808505f20bc420482a70032038c21282d903a103ae10a8085009a0be4178840903aa2ccc075804d042208fe14d80aa842b021400f855f0ac215fc0e7863104620592108c085003e157c2b0804d05f20bc410881cf009a102431882310cdd08460268269010a013417c82f10812187c1c140eb803e15842af857f010a08441bb80eb039e0592075c0eb0422007c2af804d010a0c0c18082c507ee099c0a0824f01d61024026808506060c0400f82c5070e167c3c290348423021402683030602007c162855f07ee03ac0a082f905e210241c181e10f1609cc1374141809a0be41788409048a050416681d198fe1e2a0a0c57f0af6034420d800f0301011602682f905e2102429883830532013417c82f1081214c41c18267032e013417c82f1081209ec00280450b3e091c3c28187039e06ec64740458812013417882f9049e099c02240eb809a007c2b1855d0e7603aa096c2d7049d03ae0b181611df6013404283030602007c162801f0aba158c2af857f009a021417c82f1081205840b1888314ee04b412280eb01ce004c16a8bc11c860e0c10088dc825b01340b18161010a0c0c781830115ce346468a801f0aba158c2b0857f05f20bc417084090b320b04780849b18fa11ac49289ab12aa20ec41e83451122424437b812d01d60a1c14d869707060b0c1088140825b05840b180131c862f0403988f2810b007c026840902c2058c0ec8215056e0aec100820b047e0e0c14982ab1e0202142af855d04da0db41288efb03ae168c197911b177a0afa042c01f03b2021410a82b702c6058415d804d04160804204823f07060a4c1558f01025a074477d832706d9074657386dd009a1184162812703a210742168c7d14ed0afe2b0855d135226ac37189688577076410a816102c60adc02684091e06433c5c7834f05960ae602788b6856f013409bc1d9040604da151c32f20810a5602682670532087210ac04d052a092c1a781d703c2085214ac273009909b6193804c81bf0a6c16a80e2810b076400f808501bd06de06883f6810b0224042804d081209b467781430ac6074414d82d506f606dc867892d01d10a4e193824a84db0224026856302860c9c0e8c36d171e0744131c51703f714d41fb40df83b20d5400f8563009a10240b081631ae607ec10081d7042a08fc1c1804f065e0db41258735171e43c477d80df0c923c0c1ac8f011dfe1c544d489bd0d16126c4dd8ef70daa12a460f423f809a087e14d82690495085602684091b3e0e0c133829b049507ee026813788120a9c00c81fd04a6092c2d189a5026d0156117805503d907de38a82771dfd07461b68b8f058906de1bd82530ca60b120b2c6330c6216cc87f40458a620e0a00fc045003e235c3ce4151839e36da022c01f041a013402282ab129a013402281d1048a255c17c82f102a2007c035840902c2058c78081d502ca0e0c1178b6f01be07244d3885f17a905960b0816502c60ad416882cd135e24d410a81f70fb21f443f681b70d6e098a0e8cda5003d067e185854682a301341538045808a0542055c655049d01160558045003e0134204832719dd028e17c81d8808b011400f80a305a6013420481d905f2323a051c963129a0cec035804d02c205940b18935042a0ae40f987d90fa21fcc0db8295013209a402682770d12171c0b081630daa3bfc35b89ae813300540cf4045809a09cc4b1804501461f6404c40a392c601143f981d112c608740b28957056e1fb402682f9043e10240b0838303c2028a0a8c963008a255c15b81510fea1f6c04c40a38146250204cc01f00d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x93a12ec2db049b08b40e542478c923162115c0110b5a08aa11fc3c1046f175c5f3839e846b100c37e423389ba039a115c52f18fe06220fcc5c303f1088636c8b7709b611e210ec1a5044e069a0bcc72711c205e4395421989ae137423c421189aa202a102c64f118502be11980ae82ef05cc0bb868483fb0d4407441f7829a07ce00980e883bf41143a241d1833a3b2c5748f98833b06747d484f31d99067627784ed1da9065e404884909e9060e48e800a82ff192413a8bb882f3122c4024163800a31d20b0c2cb116e26d484f415191223f9c7f9849b051e2e9c63341418efe44fc0168b53072504de15888f081bf0314065853f026502c624d89d680d31924128404d8b6e16a2023c0ab06da061c0c4829b054a31fa022c20b1665000602380450002138c02683030ca61c442048069016209341a981d712860762058c04503be01a4022800109c6013418186530e2210241ab82b880e30c0c6bc4069808a013418186531969011e02680450ca60004271830305461c3a022c001009a10240b08045008e01a4038809901be02ac1bd82f9026e02c402680df02c20004022804700e202641bd82f905e202ac034840903fa19ba09bc5bf00d1037e02682a700d1026604c8eab1d4613b47504099a1ba13cc2788f1e80e301a42df8071009a01a404c800109c6429402380df199a1cea06fc38714d6232c2fa4071809a01a404c80710b46037c12488d50002138c8528565008e0134034809900e2168c06f82490dbe05341788409032d037e026813700d1026617c90d080e31024026800109c60fe403890a50aca01a402388bd02a20b5c16582d504a6050406f80991fc205345c8415180d201340a88409070607f4647842482a30bc409382508283135c026800109c642942b28069008e093c12982f9013205340514099840a084404c40df8e8a170c10380b183421d7c0ea40a38032038a038c65500e101a602380450002138c026840902c2058c5738f0309e613c477c80691df501c6042884b1761011e00084e3009a10240bc804700e2028c1a880b1009e34b2058c793009901c60268269008f0134180800109c604740bc840904960d443c981d7044a0cb411a4045809a102462a8047009a099c0588045059a36da022c047008a01c402682670002138c2048163015603ac1fc8d3b083609743b940b1808e0dbc022807103ce04cc02682670002138c0b180b107f203ac05582cf00220312058c1e701a234d420a4045808a0a52053c40b1bf101c6026804704ce0004271815107f20ec42a1903a808f01342048047014e01c417882f9070614c4395800109c601340b185410a7a0fe406f4071808e01c405840df810a03aa058cd9f0e4d029e026840918a9011e026840918aa011a051c04d0002138c0bc83010812092c3c981d706aa013a023c047009a10240eb81d91b3e07840518382808f029c023804d04e6013417c840905e20e0c0f080b10b3e1e2c0c140b1809a0be420482f1070614c400084e302c6093c05880eb02820fe2058c4af08f9029e026840900e20bc417c81f280e3076402682750c920944026807108120bc40e78383044e05fa038c2f9069e139a023c04d0812011c0f081e507060be403880a3869e09cc10e407181460132023c04d0442011c02684090a620e0c17c8ca8808f0004271804d0812058c03880df01d6195423e808502a213442cb804708b2029c4f98414814f01342048133033a09cc26380ab05f21d5c1138c8e808f037c0a88163000203ac02680470266003c13984c700ce02ac0538756808f00040b180b1008e3d7c7018b61080a117c1234151809a0004271816301d619545fa404782c6054427980471ba505460b18df9008f1c5402340eb81d63d9c75984f31ead03ae07584f109da3ac2075cad11d75037e00084e3009a10240b183f91a76075c3c581d505f20e0c114822b033a106c2a183b1010a037c0758e0311c636ec24289130c1a24fa075c16309e23fac6e940df82c63d9c7f58dfa810b195423d40718002138c026840902c63dc475b84f109e63d8c7ad80698caa2eca00fc3b117610006026840902c6007c042830105e20be418180eb01be05440fb80691e92074400080710706078410c823f1bfe102c5b08237048d08fe06f804d010a0be4178840900e207ce1c181e103e5086606f804d010a0be4178840900e20e0c0f08303003e0a5c0f9c78b02fd01c602680df003e0214180830301d60bc40348f49009a099c11f85170a6640ea000c04d010a0c0c178801f0cb20a5c18080691e9203ac0a881f7000201c45b0840b07de091a023c9151326011c4a24071809a037c04282f905e210240f083830002007c180830301d605440fb8659052e01a47a481f300e2114c6d641f3809a099c20589510cba264400882dd018901c648a8993008623ea000c0df003e01340428301060605441788659052e01a47a482f905c2102400081630b32326464e8dd31c0617ac38a88b3115224543d4886f021a09bc0ed81cf03c218544a783830682086415a826712b20c543b687db03e601ac038831d11f509be00f804d010a0c0418180eb02a207dc5b0862103a901a600f804d010a0c0418180eb02a207dc06f840903ce003c03485390a2e1954139877304c707540c0824f0b5a2622123c93b188e242a0fbc53507ea) (ReplayFast.packedGroup 6 0x5742e5849501ce0acc5b3847f000624822edc6e51fbd172e061844b079a0a5415f85810d15133e06184cf057e05640ad815d0bbd133e06184cf057d01060af815b14e62a7c504804116f50f3606182bf079a133e0ac815d000a038c657846d050e16040ad80c904aa12e60948b6c879b0afc061815902b605742ef82bf018605640ad815d079a0064061823906f20dac1598b670b6a19341c4823906f20dcc247891916220a121e6c5cd01cd0afe061838904720dcc1b580910c160c2432883cd09720b242d9837906e616a45e882be8973030c328838906e60df400c85b90b5216b457281ed1a710f36061844b052a0dac1b982390122182c184865108f611fc5988495073e206c801829507250afe2d682be8593030c11c837902b20dac0ae8005195e0ad607184b505650a5e0d582438b3205ba0d1c485133d060e36f8ab48187030c37140ff899e0b242ed86c08187030c1cb82390b22160c0ac815d034603fc0ac815b022e0c1c0ac815b01fe060c08c84e3022e0b840098009000a2c6c06183970b0616542c5837d0a2626e414b859d0b5e0a5487f8243056a18bc1fb81cf0eee106a15ac15f02b60dcc1be8a9d0c52019440b424386fa165487f859d0186184c316841d03de0e744108825203240cc1218d4b182e34aa121c15902ba090c83f4297801204fa0c1c0ff1636190c061839702b2057407180e50d4e1a840c186610b35060e32c859106f216541be85a10b5e16ac1e68182838b3fec18e40ff8472030c1cb85910b0605640ae80ff0347068c5c840ff84721ae4061829701fe00140048013113e08e435c83970b2a0df487f81c506fa165487f85af0b3a0e5c14a8591079a057c0ad837309721cf4316841d03de0e7440f88250f220ad403283f903da30940eb86ff0cde01ec04b857119210ad60ad85950b160df420d8a9d158226da0e2c6b90b06165421d8c1281ff16542c880c3072e0a5c1e6865906f205641be815d01c6039415886a101fe16842d78183838a43fc14a800b02be05740ad83730b2a162c1be806d0076106c0f68a731846290c6108b450b96200a07fc15902ba08e435c80e301ca1a9c5bc815902ba08e435c80e301ca1a9435385950b22030c1cb8297079a19142c1815b0b1614548608709000e263c14a818312ea24244be80fd01fd0a5e11c815902ba0a5c07182b10d8e16d42d580c3072e16441bc859506fa0f3c2f982b503850a5e2da85ab0d72002486041a38b22160c1bc815906d6057425e82b300320392061c6e30d2208e42c8815902b616540ae80c3003610fc07180e5050e12540d1847f08ce210c3f4905f05c2045c33886b9162e0f5c14b41a38b8a0e1415a823902b2056c2ca837d02ba032412a8fdf0fce417423584e302321ae486086450b5619e44a381a30c521c22061c6e3056a16442c1815902b6057469080c3018e03240028caf04aa038c25e82870562241c0d58d4281871b8c15a8d210d2211fc0618919001a32bc6518495081622aa061c47f02be056c12a80c30dda00640098d43199606ac662816f07fa1f0c032800119451bb60ac815d01c60394143849516711b9e00188428d2335dc348801b070a002c37182b506f2057c0ac837306fa0dac0068cad1816334c04b836b06f20dcc1be8cad1a56057c2ca858b03da106c20581dd13ed1b8e11c85910b16124c0ad815d018e004454a46df82521f9a35cc5830d711a4611c843e8d17000c4cb4677889612d46c046718b0605640ad858b0122045c28a465d82b2057432e466f82be056c6468a730ced197615580e28c430f0430fc6b7148118560f7900a8c1b05640ae8ff31fce0e847f18495158d182e0ac815b023117d61ce80031049046e0af815913f2046a2f4c41f0739177e07285cd88da031a2cdc58302b2056c2c58119022e0c1c2894375813600641ba459982521f0a1bac37306fa1b9a000c00106e9161e000885a89970004265457980021eca2b9c00115f115be0008a3a8aab000451243e580020f92092c0010249151e0008aea8a8b0004547453d8002217227ac0011479139e0008ad4895f000453d448b8002173222fc001142d10960008ff68813000483143f5800236a21f7c0010fc90f86000879487a700042f443638002177a1acc0011709041e000810686a300041f0434580022fc21a1c0010ed10d060008578867f000482d433b80023fc219ac00121c10cc6000900e865300046164327800215ca18ec0010eb90c6e0008758863300043b043178002412218ac00118e10c46000902a861f000438d42ed80023fba174c0010b350b1e00090888007000400142c380021bb215cc0011081017e2ca858b01a20dcc1be805f03d904a6000904e80bf04a415c83870b2a162c06883fd00be002c00d82c3000216040ed82c705cb000458942c7932a3482161c3870016160400c8d4305770eec15141fb8b0605641b9859506fa0dac0ec81650e0a0f540fd826d06110ae62ca858b01a2076c15c805f07fa05640ad8119070e002c00990a50036107415d841d093a00646a142bf850a246215dc001093a348467a8b1519950ae62ca858b01a20dcc1be81ec856f000459a42b580220a0c48c42a380022faa14cc00120ed0a5e00e8b2a852b0f1c1dd8d7a852703cc24880c684f7006c6d14195866e06545ca426f802203d406542678c9e)) (q (ReplayFast.packedGroup 6 0xa1c3bf8a7e8083017c021890502aa33d40208cba82ab010c47f805f02be05640ae815500262dbc07181ef050e01046518d431fc615543e6404180260e1402041558086236c02f88ff120a05640ae8ccb184a330465f801b0356038c094828714fd0236181809080830104005406d806a13c415a404182b2057400d80e50896057c2ca858b0be22dbc1d1806d15fa19c40e78413008101ee46d804280bf01ec046815902ba017c14380e7092a0e7c1fa8824811b05640ae805f050e038c0098005008623fc660815517f9017e02188ff00be02345018cc0811b01ec01a808d02171254345408d80be010c47f810b1a96236c68b8caf17e6246423f848f04aa18146a8405f8216010c0ac815d011a125465780e50026017c6698bf302ab11fc021891904aa177a02fc08d092a0554412839d083e05740ac80e7195e0e5c2c88595079e017a039c47f17e5017e20e804311fe0de41be88db1232070c122807303ae06ac693805f07ed05560ae81590086039c657903302a9023604680430c1a0e7c41283f500f505567f181ef0cde076203dc043021624146808655071205640ae807b092a039c0728bf3050e004c23f8cbb02aa1f34842913f073a107420f8cfb07ee0ff41c74155808623fc4828ced180205540c9407b80f6010c48288ff19da0e7c41290330216340432a83890ec630040aac1ab1a0a339c674407b8086241447f8ced011a32ec1cf8155104a40cc40f87911036409c3bd810b1a0205640ae82870156038c1bd8255000a0a546488097005606cc0d5818d1a0a33a403d85ad083a107c0b18cfb039e07ea046c15902ba02320aac04311fe2414676815902ba055465d808d80262d540464155904a40cc40d9027008623fc4828ced02be056c0358c2513e61fe4674410b82160e5c02188ff120a16442c1815f02b2056c0ae8461097a2e440728287002605546768cbb1a1a126c6338763104a06ac8198ce91fc627cc1de8c25209905560ae8159008616441cb85830216118425e80e500262e4414388ff120a055424d85db1aaa00d418e904d1fce107420f8fe31b3607bc0fdc1fb214905560ae8159008616441cb85830216118425e80e500262e4414388ff073e20844129057112a40cc0aa86530606427c3cb81ef1fc63552085c159008609b408588250cba004c482837906e60df41b582bf192e0fd466942bf82b2010c136815d0556039c24a864f04a60c0c085882120ae046c40d90271fe6209432e8013000a0b0412a890502aa0a54612831c852b010c482815f02b627cc3bb8ce903b617320aac0d507ea339208dc04311fe24146768d4b01aa3562085c04302b20aac0ae8c0701cd030e20e90cc8087030c0858d5d0086046c09cd0a507f2048e20e83fd0939046e2c084e30186046c6b2810b1aba056c0ae83bb0006210c40c846b092a0e4c657891e8237030c021837306d604e42c0850d0a16046c18e8309050e3f9c0ec81ef1fc6048a09cc0c3021635741dd804306e60dac048860b214a0c2420e8d530ca2125423d847f1459048e1038d3c823705640ad815d01ce038c2368ada8217010c21680c30896359402190a50b02138c00d815902ba039424a82b4814718540c840438186010c64f815f02b6028c6ae829500ca0ff46b08a03198e107c3bb85fb225e209c81389f31a3a076c5e483751a79028e0618d611406331c01b815902ba112c00d8d6501ca166c24a867719e1010e06180431406331a021c04309c6030c6b080330b06057c0ac815b0b2a057403580a319e2045c2cd8307089635c46ae843b0bfa107c15f83f301ce0394414828700323fcc7f38d3d0326025c267839c814701ac02180c31ac2160c2ca858b01ee145428c844b0876030c2258d5d09c60de40ac836b02ba17ec15f80e701ca006469e82b3099a1cf42dd86c28087030c6b0803302be05640ae80910c160b84678843f1a7a006405182b1181603941438d6d198e1254348844b1aca13bc43d883b107a22443d28b89021604340918139040e046c20e83ed07fe010c34b815513911a460ac80c3087e34f40af8c0b198e182c6788d610b0616543488d5c887f030c3058cf11ac2160c2ca818b087e35745018cc70d2310ec20f809702be05640ad89d513c603f450a467789de0ad2337c245123118567f3831c8c1b236c5bf8cbe8bbf236c38e8cbe8bb7338424d8cca8b9b06ac0b545cba0ae0c42267c025138d0236009815f02b22dbc30a808c899b1604271841f07e6183441442c99fe60b1a15fc4950186112c52d8d5c852b16442ca839705290ad6373846a852b0f3c4fd40c3852a030c225815902ba0ad400c80a30562039415f8287092a0b2467a806b08c2160c2ca836b0c162d64287843b0e8a1332164cd81006a0f3403585830b2a0b8417580911b0e142c21d8571099a22645eb42bf82be05646058cca856b030c2258295071208e41bc836b1a860afc15a82b30c9a0b243f08fe7180235ec0c981ab214e16b469042c98186112c14a8d43057e0b242ed42b5852a030c22582b50026332c6a182bf059205640ad815d01ce17340ac815b012204641708cf5006a0f3636f905e856b030c11c837902b20dac0ae82b501c90afe14a80c302b20574143828f0cee039a039c15f02b227bc0398ab8852b0de4061844b079a133c00c8295057e160411c815906d6) (q (ReplayFast.packedGroup 6 0x163487347d58ca61f5205ec13501791fee2e084b10feb11f43f9c4790fe34444227855f0a6613641b5432396ea43fa0fac323022607d23f6c1e112b60ca23f5c4df0dad1f96113837706d20df23eec5ad089642f2026c38500991f6e26d8af28fb316d455947d78b76277a2f5c5f9062222c42f547d586060d3e128834f04a51f4e2b68bca8fa3102c6b54083810624423ddc6b71fca0b1a1a7c2cb069e07623dcc2cb05660d9414242a58bfa13cc198424b854a0be412547b3802226840c38189045a0ca203ac07503211ea62e291368f330044526445d8e7a11723cac0450b1d1e46220878d808a07523c5c0f30dc91e2600d870301ca1e1607983d68ee706cc60087730bad1de60d4816e815f2dbc05780928eef0eec1e38ece8ee70a1c35a87568edb1f0c0b74769911e032a3b0c3c70eb11d7e35b875d878e06d40b78d2f0bad1d66147861e8eaf167c2ce84b50d5d1d3e24a8cf3072503e623c84e301f11d2e06e811e8e7735a42878307017e047239ac37106ee0a12397c3071b491cae2fd840108bd1ca620581dd210d1c9e0d6816e8e37421489f8b1907391c3e288878c8e133c5412c8fa48d4f001435346c38b3e1434361847c8d4b12cc3524335883e0cd2382c4fb17e91bf63338851061d0afe15f847c8df317e41ac46ed896a12cc7cf46e59b2a031a371c5fd06b11b0e2cf850d0d83007c23d46bb8772203c51544d789ae031a35cc3c7036a1a7c444407580ea00aa353c12b01011a962cf847d00360afa348c89b119d09162cf824514f919c60188316810b072400f8084817302e44c3826c863f194c89981610e690af618f8347057919be16c81c286af0d5c3a24663868e0dd20bfc17f048d197617e83288c2b191c874460d80262b922b1c5630299016622c80588c17138416e86d6898b0c7c1a48328895b13b41984449803a1314224836b095a17c621a87ea8bbf00140b7839304aa23a22edc1e106f206022e6ca1b0b1e1444473459b8592319a057c453015d165e0188a468113052c0a1808903b2353c1844595a0d20c422c8c5bd141d162e0a180e28b070f1c800458185920e722b4c2c71fe60f941ef839c885310a41b541fd83fa0532134cbdf0e6a0c043c98269069f075c1a7804e8ab7004c0a180e48753006c1d444a98b6e006c5078a7509660ccc254855f0336113c27d836a8aaf158c2b481c88a33192c524419b88f2066c23e451786de0b4c06f451589da0cea282c3b9071913f600385a8899f223427e836a808f06cc4b040218042011a0bfc02102fd01160108044803f008400f44cd804224a225ec02117690586010816089470084441422b804208aa225c021161d05d60108174887f0084481442d80422aa2209c0210f750ffe01086ba877f00841df43bd804231521d1c02113350e3e0108cee870700842ad437d8042323a1bcc0210f150dd60108c7e86e700843c2404f8042013a199c02106650dae0108596865300841c142bf80421674888855f089e11e42518504852b16742fc87150622219c458866314c21bca0a9c5fd09da054a02cc0591b59051e0a38d4c8493126c2ab41fb872a0636801830e82d71e2480e415f8e7a16ec319415d883e44ba0adc4ed07e105661dc82a28237195424782770d0904062fc82e881fb1f144ee409f84aa027a07cc47f0df9028e0ed8d38813706cc051409184ee20da046c7c5062901ee017840b0545019609489ea80bf0964483404388020ca2020c03302510096329830304a5008e181837a8043008402188ff0046352c020890519da05640ae83bb1a860e1400d80e515ca125464d80310ade0ad4421808c8047010402188ff08960eec6a14021808624140108025004606ac46d8ce8804b0104021890508962912011c0210082010c4828a45008624146808041076e05640ae801b01ca038c24a828703261f3482e802309c602441818d1109da2cac67d4023808624142358d00804301040ac815d00be112c00d80e3050e008c03d809b00ca00840128a268137057c0ad815d139a008450e407b82b20574021801b01c6112c1c288ff120a160c1bc858b06fa070c0e585b70b5a42b428b8091049216a2032c05f0896008c0ac815d0086006c071828711fe0de40af837d004a01944ec402581f20712011c041008624142c1815f02b2056c2c5815d004600944e089c301fa03ec4e48c6b1389019646d81c280bf017c020807b0776348202fc041008623fc1bc815b06fa05740b381ab0386017c2c08065004228740808a3880cb16040af815b139a04044f8405f835604a402185910b0605640ae87c30f9a064c0c8828703de07540ed816b04aa0b040558b908083010c482815f02b6017c46d8041001a2464032877704aa076c04d8ae50036004c67a8d21199600d42124041808623fc46d805f120a01040358c250236328c6a18d21012e06ac0b1411b80862414020806b184a236c47f815902ba006c07182870236326c64a81ab0389058e01581558ef60c6a08dc041012e05640ae80430036038c14380e5092a112c0aa890500d6309446d88ff031a058c6a58317056a415c046c4e3011a046a0b1c1ab02c506360ae81590086006c0728495089634ac15a84e309e202441818d3682c7448c0c941558082010c46d805f11fe24140ac815d19da33d46488ce90036025c0d580e30056) (ReplayFast.packedGroup 6 0x3063a6825904ae03024cfc64d08f6007c44440f98c9a03e237ec4850df9155e2ab8d828d531aa452e86b29337409c81987f8865f0cbc47083f8933324f473a408381060fda4cbc1fd01c9086e213821a932b0bac12049938d4a16a24c8c6a516e50eb62bf83ac931f0fdc1fc842710e524562d1862e8a6b14d429d8476875f005c1d749118caa0d3a1bcc4591221053e4ad814e86eb19541a7891505e20be41ba837885af0b5c5d747658eca03324c5c00d168525f620d83f692d706a43cc49698b6e2f4227cc65109f22fd21dac5fb068503e625880f902090ece2db844f076a0eca4b1c4ff2149257e3e680a092b309cc13348f58b5a215a1ebc0a1166e105a1d6c57d0aba0f5c1d648738a0223d23f5c18d0721105e0d985d4879712146f743b587960daa1bdc1b903760ca2168c41705a21fac1d942458e920ed4576423389a208ca104c65306f6091461441ff893621ca027c1ff0412013c26281d692af00d46e14955807200dc6df456b8b3a18b4317856b0e8908862478220907b244c06f47ef88fe0cda275d13f20ba20f41c94313892a1c0a130c3c718022b3450987cd06261dfc130802d09d61fba07ec59f1482175c143886d01fa093a4a8c30f062a409c819816f0326095414380aa929f17f418a46738ce6253640e90528e9f167c842913f0e9e0e7a039c49500e508fe0da823e928f17f45434945965229bc4224943806e04a24a0cae1164524fe01b841f0be9184681390190c2124ee23c849520a50d4e1a986a88e330edc38c42218b3e11ec2d582510cfa088249ac5fb185e10045974933871226e2169c3011b4907e615481f9178a094e0048b6a83f3081c2cf82a903f2099c12982d305f20df2496c49b13b524a622e83f6924f223c17446a3896208721f6c46307d9030e1fe847f07ee030c23c422983aa018c11486a1801a2e4a110c65508f202ac34082d10d4208821c6d085227e1a8c1c649258bf61004174913f0719248e2cf89218632000c5c4881916b9024e0098092923f0b4c262491d865e410a48cc2d5009d085610a83d4922b0b3416980aa82d7102c0ee816b1965149678a8a9b078e16bc7d285ad12320b842928f4d03661d642658fa71f32247473a89151c26003c31181e7111a075405681ef00ce2e740c8491d820624f421984e308ba17ac7d449199e2a2a6c1e385af1f4a16b426589190a4a3e6473a8f4d0eb23e9c49e843307fa11741c88fa9227e040248ccf151536245447e8e128a4b3c5454d85251cea2454709891783ce34e248ac3c700f5244e2cf82cf05aa093a411c5af1045243e1e390169217123c2d842118e7a147444f82110d55242620e83ac920b0a3c51a4589851e162210dc43106d505560aa802c807b00f410d8774920738cc01c8e5892033f9c8809098827b0a3c09e47df8f8a1f7a09ec13d175923fe2fd831491f713b42e548f589ee0daa111c401185e0e4423f83b7044523ce12c867291d319fc34284db17a508161e38140834f081415481a704a5239e1e081b310b20d82471c1d90d8a0e3a46ec1bd226d202e00885ad04e6202c4d182670cc606220c7c6c70b5616d40c783cf8be6116c1e748db8066235e20185448a0b0ee42828cf7073d19ce0da816e842319cc10840af802602ba0a7c387029d14de29b872c91ab12445af48cb919602aa22ec5bb08b90a9601c82a4919f00dc19a47ed83ca1fb22edc3770bb512b62fe84ac828f15fc0a343bf8c460efa1f5c5fb07d5133e28384ce84df0e1c09f420f84f209ba00ac015041d018e00680628fb3190c3ec48858ca22212466c38717891d262d58abc8cc70b343314683886e1d2233ec3250d0506be0d581ae86571b1c32185ab0cfa0cac55e48cb80262fcc4c38ff49193448c0c845678b7a1c0a2b2c5650ace18ca2e5c5cb08d5230e22886328e471cf46cc44d789a2135a17bc72305ed22f6094903c916f0d24027422395da2c9411148b397ba0ba2011c02309f7058441b42718036113a135c4fb091a11da089c26b04e20ca2034c27700d218542478ab10192226c08985391b1522a600b85c11519223e89f905d14cd2226326847c91070ee422f8b0705d121760198342903f0a0c81d4059841a075402c808e8e93005c65b470d90321f144088fe70e0f064c0b78287103d018e09580628bbf1dec8139003005a03b42ef454183ae1c342a08b3c8dff040c3838da4857313b415c40518f06400c0288395024240fa2f1c1dd080a407217bc2f70e150b7627082dd0db10ce677e83b91ded067e3a483390bc6067a341c6ff11c10a9e00c8655054e1a0c127433180660cc2372c1ad14250b0e01782c287e712ec2e0864d07e62d9a341c1a706f50afe07686e484bb0a0c12f879904ba1a0a10ec59f057d069e10e81a7134a1312236c12b1401044e23681130191216e2ce85a30d052146271833e9093167c353c3b90e9e414a1f9c01b09b223ac58f84a887370eec544839b07e61254271839308fe11da28ac6a707ed10d62fe8514885310d421448418a760daa41ec3b718721c0a416c01b206920a60de87988107114c041482784ee0b023d7c5b50b561eba40fc2550115205e29f8492901f09dc045480b84e643c239bc737050913ce27985868b030ee42c04809870a2c22101c5bf0406248a19ac4010669200e1dc8c66900319441c48cde8fff)))) (q (q (ReplayFast.packedGroup 6 0x3ac413684d28043036476b8ebf0392069476e826d1db2091c76d80bb1d6209d42ce802084eb0a9c76b40bb802a3b2c1e080bb0c3d091e32a85af04ea091c1b6867d11d109b676b8ebf034a16b4010c0110041069676b81a50c9a036423c847f055a3b641368ea101b23b5c30a8edb04b21efa156c1a51dae193406c847908fe06942da826d1dae193475080d9002a3b2c30a8edb04b21e6c3e4426d834a3afc1368edb055a095487882e10aae14b476f455781b23b5c0e484e30bd514b641b8ed6855b3b5c06c8ebf1d422fcc1368edb08fe181211fc1c9047e2fca136ced7034a3afc06c8bf303f23ac423f8ea1002a3b2c49985d0847f09b428e8556834b18dc76e8ea105ae3b6c12c81a50ebe3b620d2c0d91dae3a8431b82d71db60964334847f18363b7c0d281a902de409c2fc830e834b036476b8ea1002a3b2c31b823f05ae3b6c2dc83bb04b20694334847f08f2167c23b82ad0a5a182c07983cf879e17ba296c01901ca14b42b141a58032069407481a901da17da31bc23f1dba0b5c76d8ed701b23afc5f9847f0caa005476586371db20ee41c9881510ce2e5412a88ba8c6f3b5c75f85b9054d08fe76e8ea1047e3ac22e8ced9035a0ee4386839285af3b5c06c8614847f06ac05d81930f9a44fc16b823f1d7d134e5968ed885af036476b86150c6e3b6a11fc0d9002a3b2c76b8bf308fe1f2205dc0d91dae0a1c1478ebf11962fcc05580bb01d1036676b84b5047e3b6c76e80d90ba21fc424a80151d960eec5a6882b104211fc44a884500220b5c76c85ad09a508fe06c85af1dae191c00a8ecb1dba17443f88495169a206c41090032032225411f86970d6a134c76c8b51066d134e2dc81bd0bde134c28f423f81b2017c75f421d847e2b2433940d9892a3a8406c89bd1db103664dd8ea1043a3b6c3bc8edd104603644d88edb002a3b2c2e88495077625e45a6882b0cbe26024d8ced700d23afa411c21d1db626d475f877984b226c22e8c779050e1fc424a80151d963b5c1c488231db6271476c90530782206c7f99003109e0b1c4e38edd0c9a170c2d486f91ad63b7c3008a530ba1271e1438c89035200642df81a4938b0a1c0ccc0190331270632687dc90471de43f88ed7071216fc41147799d421de44e049c3991234bc0b749c19db212544dec0150d723b2a3bccea1050e26d475f87f1092a005476585b9043a3b6c12c8778937712d476b4779850e2d3440d8019204e1de40d2421d8fe216e410e49b59dae02ac1398ea11dae02ac12a89b1892a25e600a8ecb07762d3440d8ff3204e400c1638171103b18241c847f1903a1fc476c8eb1092a005476583c703661d8a40ec0151d96125475887f11db20a1c76b881d1d7e02ac12a90531036409c39382731d411fc63f88ed70b5a125400a8ecb10023b7c1dd85f911652076147881c8fe33b5c3f8881d896a3b723f8cea11d6220743f8897885af182c16b80ca92f33b6c7508ebf12530a3c31b481d9d620054765849516fe125400a8ecb1dae0a1c05582550fe72d3440e87508fe316cc10e47ad85061d22379c2c9169903862d580e0843b16ac76b80e18c8e03820bfcb7f050e203a0b5c5f91dbd00560b58809002905ae10e8ed91dae3ac40b5817f0b823b7430a8edb0de61d8475f46f39db62fcc23f8046804309cc010417f9db2185476d817f00361c0c1db86f31dba2d9c3f881048de71d6475f44298c8e006c3f987ac82ff2fcc0e4847f0a660f1c19b881109123f9c42c842907ad05ae2598ed680bf00440bf4015843a3b6476b8ea10de63afc00a85c50b823ac42598edd035a0a3c30a805f1db500563798ebf043a3b5c76c8ea1125200741c4800b1d423b640da800d002a37640b58e3892533ac425981ad0712185476d825902de1ef4352870310b20edc2eb85a90d6e193476e47f5866e338c05046f38b7a3b5c332c655089312cc00d87f4843b3b5c10e8ebf0caa12a20bac01d002205d210eced7043a112475044718b5a0132224c01b07e70e2481a421d9dae12cc76b821d07e63b7210eced70cca09643748eb10892007410e804d091a11c44d246659dae185476d447189c6167c32a86470ca211c475f8edb1dbe17ac33282e104aa096475088fd13423d2481d46658bf23b6c38a8ebf09c60bb4188909110ce1bcc332868d0b911b062d5804c8d4717ec1ac44df95fe125426d851b0d52137c4bc466b87b2121c7538eab0bfa19ac751809909cd19ae2fe858105d244fc1638ff30b3e14141ef850b8bfa0d0a243c65914aa26c475086a31d3e16ac2438ea30a16102c35d849d08be126c20e85f91d5224a4755450b93623a843518e9f0cb229541dc85a10b3a374438d87cd05d217e44468eab0c460c8c285862f03b21f5c316841d07aa19ac24e450b83de081c0508e9a890f26c475086a31d3e16ac2438b211c61121e360850b1d5617e427b85010cb229541dc859f13663744446836b090e11e424a88b293670ee403d46c18b3e1b0423e46a38d4626c62fd865914aa26be17489ada27e317a4d5c3c709951a8e2518ea0852b1a8c00b8e31052a3a842fd8037080203e214aca550b3e12c423c847f020a138c6a982951d5526a620e83d6934f17ec18844db8b761cf428d84db0d51210659f82b4853b064c1dc829c889b113442049a5896611da4d1c5fd09da0cc23a6c10f018d) (q (ReplayFast.packedGroup 6 0x5ac0ccc5fb0f6905ae1998eb2826f09643a840a386663a8a046c38517a101360d583a4802b01342df804d026e02341588edd02d6028c76d8137009a00541438ed9128a126c21f8eca81473b740b580a3009a00542d7864511260bbc27e80091d961ddc1e88b630936092c4bd882b03722ddc23f8203074505ae051804d002a112c5e88edb090a05ac7658175893620ca0b5c04d02ea028a09bc0a3009a05ac046864b0fba066409b81bb0e450666051804d02d6094c3fb416b811a005476e80a3009a05ac76c81991d960d7423f84851db616bc322801116e106660b58ed90146013400a83850f52224c0d48adf1db505ae0518199009902360b5808c8147028c02682b1009a00645b5804c81473b74051828704ce3b2c00a849b011a33e467e83bb01b225c440d88210902120c8019057112a0e4423586990dd61534203819681473a840d381a9002a028c765849b077603644b8881b0d1611fc3bd9027200600ac016816f072200fc0768255113637620d3c015009a1ea4765849b034e1ae476c41a7809a16e4478408d811a091c0d38ecb037a3b6402685c307760d6418a84950f0204dc00c82b101d206a443f41bd809a170c0de8136848f005476e82471db61214188905704b62bbc765425b802a091c76d830f20061214046804d04b60cdc76c425b803a171446e82d122760edc28f4247802a3b7404681a71d96126c12383591db1091e414804c834f0234404804c81474534026408d9d42005404682471db6121405187cf1d95028e05181a9034d091e12382671d96096c76c82758d3e0c3a12dc24704b509b63a186aa84cf10fc0264247809a170c0d48136834f01342e18015003a091c75f864f034d098618a830f20b21f14427847f140a05ba12dc3bb062a41643e2847f02de09543a440a3802a01342e1801d0f52223c15487c30fce231475f408d9d423b7412d808d009a028c0b6425b8352013400a81b51db216e4125801d01fa3b2a125c8550099091e242825914d21db207ec2e9210a036624d8b4c80bf126c1e08d6320a5016e139824b0f650136758801500be036402d804d1db612141238ed9165a0a1c07e80c11d95091e00a84850b5a16d41238ecb07762e1c89d84951022206440a877d1fce1fa4433826109fa096c1438be284c344fc32581011dbd096e2da80bb0d5e002435a80e90cce03b412a852f035200b2123c5ad002a121442b8dd9048e005c2578e38848f0e1481a40c1870a20b2026c05b01b2017c7588643009a3b640608ecb048e2cb414380fc848f16bc12340fd83660f1c00a8337170e20fc40884950efa3f9c016807501da07cc71c40c1870a2e6a026c5af0c8600542da86c70182013476583bb170e125435782870726204440c8fe70fd23f7c82f84fd00ad01362d786430099030623f87ac80b7005406c805f1d623a840d580c11db6121412c81a300b61c6476540c19d423ac40d580d900be03f476c81c7078e03046008b23074a1f3489f881c818303f476c83c70c8606ac00a868908c233e4143828d051208fc76583d101821ae424a84631696147416240c1878e06ac38e83370fea25c46048811092e084c42c80c10bad08fe2e084bb003609ec47584e10d5d03f60d580fd120e09543a4847f161a3b2c0c981af99c61f2207ec6c70b6a190c00a82870d5e125425d8ecb07761fcc4b8825508fe1d2206cc05f1d62005475f80d91db6121407e8ea1035e0a1c596880b1db106be07e89591d4103f600a8485035e0a1c0d580fc835f06ac00a84850c9e099c12a875103461f0c3e08ecb20ba219c2e086670d6a41ac35740d980be209c75f405f9d62005476e80d91d42017c75f81af1db61d8424281f91db23b2c2d688571bb2102c2578731155e38e20d7ceb1051e036475085af035e08fc76c8b2d048f11fc12e41af8cb233e467e86451dbe17e414785c920360b1c18582e71fce06bc681423f847e1b04765423f81b23a8400a83bb12d602c202fc0d91d42005402f8edb090a011c76c81f91d9616dc00d84710ca63b7c2fc89270029017e06c805f1d41069620581fa81b306ac06c828f02ff2b8456640d99d7e06ac00a80d91db605fc3298edf03f23b2c0d2823f032507e61dd835e834b05fc3298edf0b46005467c8cfd0bf212140d582e9061e310482c905d204e0edc1e283c317921d44381821304b6125423284e509d20a2a0bfc1ab002a12143028255049e0a1c07ecacd03261f347f3913f222e0b1a06ccebf03561964324802101b23b2c1c286c11db20f1c2de85a901fa17e435f86bd1dbe09841818ba481b3005424d817e804306ac163830f1fce409c3834015834a008400a85c31dae193406c861508f2122444486a90ac2136c6c141a5804200540d289c11dad005600a8eb08393193405d40159dae00845b3847f002a3b2c1dd864d034a0e241c988111fce216405d8ed90ee6429a05dc5ad1139008601080191dae0fcc0d240219dba008406c8ed71d620a3c0e48ed901762cb476d847f0c8e11e20e4c2d700423b7475880151d960eec0d28ed7039211fc244839310223f9c68181a90b6607e20e4c1a505ae3b5c758801500423b7406c838908f211dc60d85a31dbe07240fc81a91a0608fe7f385f9058d07e62d6852f04f21b5c1e741c98b0a15f487c40219dae036475f8bf308fe008411f81f9050e) (ReplayFast.packedGroup 6 0x542fd84010746008c39e8923006e0f141a283c31c690f1600a840115ae0f0e1068633083a12721d1c5fb1da2008c75e839984b21c821b2c4b50a3906ee1dd81bb0ea10d1612c87a106290a562e385fb16e60a540b0c30f20060582185c4010bf603e216bc0210c96005436382d71d4609140ed81d503de0c2c7f38fe3050e231a185c5fb102221c41114245880217ec122847f126a2674389825513e90b5e158802085a3218c89f8222856316ac154c38908310a9e40d899b10490a2e3bf802c8333066400a40eb862a1f140d5804d16d205ba046c1b30749022647382c68043023400a8089004203ac7698ef3048f17f4174882f0622415c187900309da10041f58391073240da075cef309da17f4174882f1262377c006894316863902010c08d0112118400a80211d7603ac0b58eaf1d7617f4174882f1262374c0068b431c6600dc2c3416b8bfa091a010c16b011a0084044427b880600cc54540218042092613a8014804300542fd82c70c723f9c2428ef1004206ac6818ec882d702340448461002a3aac04c85fd02d63a7c123c49b11f505ae75585fd0802161c19880371ba2262c7184137883a0edc85a4089811a00540448ef31d523b9409b816b1da508f61dc856908bd05ae20085fd05ad04de00a8ef30bfa3ae409b8eeb035a08f418a87c50e4e096425986151ddd04de7798eb9002a17f409b8401061e0ba431c9003105e11fc5ae847b006e138c0b58e40826f191c32a83151dde3b1c3e28136847b25447634089811a00541238ebb01123ad40bcc5fd135d02261238eb3011a3aec00a85fd011205e41738eae82f33a6c1438ebb002a17f418782e9200620bc200823d07223ab41db865502f102261238eb3011a3aec00a85fd0802022416b8eae81130234044423d802a10042fe894f061e0ba43f49003105e0e441db81790c8e3adc12c823d020d05e600a824916b9022674d801508023aec13d8ead0952283c43084b30036191c2b68089029a3adc1d9836506ce1c5412c853502f20a145db427b8caa005420085fd061e0ba4801882f07222d741db8249806e1a0c4814247811a0054123828704923a8c77385fd0099092600a85fb002a02341248287009905ae803816a84cf0a1c60042499d5617f4187900304920582123c08d002a091c1338ee704eb253c81983a284cf00542fd824704ce005413a82c71fce06ac68182ef1d7909d618a87c5078602aa133c015049312cc38183b70995091e00a8ea31d5617f4187900302c2005475585fd05d2091c4a18e30848f3aac2fe8389002e2b941e2416b802e09946194161982a3a7a051c4b308510236051808d002a05847548eb91dd606b4143828a82c30584051808d002a09240b58247033209220b5c287089605ac75a85fb0e56122c7578dd304a70e148a9416b8c8a099c0b585fb05623b3a124ce9b1d4a0b441c282ad1d4e06e6242804682c3028c046828702c23aa475c8ee51dd619440d68b7303261f34842913f10921124769416181460234129816103723acc75b8eb50d6e13ec75682590eb906e604680a304a605842d88b731dc6112c0dc82a882c300540b08eb31d6a2dcc352872b1d5d05861248161054e09ea0b0c64502c109265b990c11dc20e140e6c1ad0bf609d47664169880600cc0ac40a3811a028c1438015039a3aa40b48eef090a30bc40c87e908962eb47634169880217ec75c82870c8a16ac2258ec70b920e9431c825502d211fc1a28684839b0a1c00a830b039a066475b8485185e20643f4844b175a3ab20e6c4010bf60a1c32285ab08961b042328eaf1d5a092480d81cd1c65119632284010bf603f431c8ebd08fe411c2e482e104aa075c34281db068b1c4c1a2444b8ca60582203c48506250c2e00a85fb061e400c1858ea7090a30ba185c2c71fe6191436080d91d3d028e00a80a3061602340518287002a0f3c2fd804c82c30c0c0b08250879f0bbc74f43c590ba37421e1c2550ea1023600a808d1d72066475443a38f8a1fe2189c57306a20a641f488d0834f16ac5b9408d811a00540d3830b9d5e0bbe2fd82e788020b5e18790031ad50ac624d82c706220d64448905705623b0a168cea51d3e126c35142b1851e287c3cb427b84f60ac43958ee0856317ec17487770e9d09ee767827b1d790aa67668ee11dc63b040d683b904b2270a0ddc74f0f85069e00a80250bf60b1c1878fe7200606ec14781a68377305475e41a79fc607bc2c99046811b005404681a7037626ac77541bb802a0aa400a82b1004a05ac13d81ba858b08144f541bb870a17ec245801b15ca37520b5cec3051e06ec32285fb08020b1c188830f208e224482b900305c20e440b5879683773ba4162848503750b1676188a71dd10ac61c28ea5004a3a743b08ea7055b121c86041a7834e264477241a7811a005412981a7055326ac75a41a7804a0e1400a81b9034e4304153c6a51dc209ec760428b8bf60e9213dc28f04cf17ec12dc1ad0749094e751824b96e6121c2d841b99252264476041a7870a3b8c3288992811b005404680a3034e3aa40de8eee834f005404680a30372069c123c1bd1d6d069e01281a7037b121431c41bb89d61f9a0d3cec50bf6069a0dccea70bf6121418882e9124a415c1f183b708ce0c9c24a8908834f0ba482382e11b4a250c71f416b876e0c4a051c0150146))) (q (ReplayFast.packedGroup 6 0x227c28e860709aa133c1fc840f099910660818387021210642838e511c9a0ee438d886b146a06cc14385d714a6227a20cc10302120e1c2e484191ca117260818109006a04a42b884fb93b6125427d85c3850e28d2274c10309d20e042698d8f0252042451a89db050e125427d851d1e660ee40ac85b98e8e17d227dc51d070e2dd45cf8f368703040c2dc84d30b8a00d409487cd0ae2040c1c38471173e454c27d859d070e3c6c78c8a63111a188c39e8323070218b22dcc10309d2134c2e181030b7117162518e468b730c6c001844f0ef613ec5cf85b88b87128c6f345b98946391c53185738366243a27dc3870946227c78d44e9806200d46e044e597063c5a269c4fb09ca0856269821489cb040c3ea8f0909d2040c6f281030062139478585638772136c0ac456185d2155e82e9085093621da2a6c02d092a0a1c07681f28a5b0eec38d45238062151228fc5b705bd13ee08184fb09d2141e01a84e089f71f5472244eb8366025c46444e5870e15bc4968f0f1372139478644e982061f542518f0489cb15bc5cf44e187760aec26dc7472099106620c89b9013912e625c83f888c711fc23187648213113c496849b051e24143f4905f20ba0422269c5b313d912e6271841d2101117614784b8886724f4219845c842316ec108447588ea175a195c1290fce09641958ab48977363c25bca350dc2276a081c10309630eec38d87fc894b06ac48683bb00e911ee2dd826c87d7095423d43d5870e454a081c4a302050b1601a819982521ff2081c10313da0b141f581990faa0f5424bc1ad13d61f7c89f886d110e0f1c4e887b487ab0e1c73b8f79006a11c42b882e5052e3eb433681db04aa11fc43e889b15ca035c1df4199858a125c03281991c290b1608183eb058a27b43ea83d51072279c25243d58faa0e1c5e88e79006a0f5486186950d9a133a252c003173d0b161c3810317a20fac3ea89ed058a125c0cc8e16858b0b1441c8485095e39921eacfb1089e3dea162ce1710723812081c2c50b6612942dd8da5041a10cc08182f507aa07540f682310c61129624b85bb00ca39dc7d684710faa3de224bc031006a371a162c7d5058911ee1438b80842b223431184330206369410690ff042a18c2162c42b0b6611ec21481ad1cca16ec73d828f120e095400682c488f73de42dd8fad08e239dc02cc013127a10cc02c417f851e06ac0bf4471806a113a215c3870c190fae1f585bd08551196018844e8857104c21587d51eed10ae20983eb08561c242d98fa3035a241c14785bb1f4d10ae1f58413085616cc7d18429133110ae2158e1300620662227c129120910ae21585070b4616741ff85b31f4606b42dd8fa7051e241c12a800d11a910ae2d98fa30852040c73a43eb87d6104c251838708560e1c5e88fa5006a1f547bb844b84b20a5a1f5c4a307d6104c1c38429085739d44fe86ff0b5110a601a806487d7128c7d18b7d121622121e7c1ad078219cc5b48762878b16f476a43c38b7616fc75c43ad8b7616f476943a38b7e3ad20bcc015135600540cd83450b7a17ec0bc43998b7e16f4757437d88fe24ea1a2c5b303350c9608d8ab1016e0c94470433d85922432198c33d067504b636b8c1f02590cae3f1842486172fa417442e78d6e06d42eb42d1929a2d1a14fc03707690a562018330849707744ce42479032299a110c00d0281069e01b83428337008400cc0190a4621541018207053e0df20bcc2e71d9d041613b822081f3107c4864021802a04140d38ebb02f2041400a81a7004203e40cd8eaf048e3aea0cdcebb09da3ad41c28b0d1d6e1b4c0cd8403006e38cc5858dd28337121412540f9820a069c0108eb301f23abc177801481f30054200864d1d7617f4258819b01f222a401b8e32834f069c4d58014844729a417441a7820a3ad40108e9b0faa3ab400a81a7052a00542fd830f200621bc11141a79d6617ec0d38eb704b2269c308830e852b101c75b426d9fce3fcc39e819303220a1c0f7851d149618ca0fec4db08f106660ee82e482c304a45114105804204140cc8161002a09b414a89ab048e3b3a0e6c01b09762a640e6844f096e03cc0fe8788852b17f4174882f09da312420e83ea84db00544d58eec8493125414a416183320414010801502c20c2c136824905a109b63638643062611fc195874904fa01140ec82bd04da0c22185c16106160052168c4071de1092e37388b882c3005475585fd05da0ba4431913f0495041600a85fb02c204144d78ee0820b058400a81990bf60084168810505ce0d1476742d18c9a0e2400a81050746429a0b0c0150042058475185fb06163b0416883991dc50b4681482d105d10c2e2fd864f01d505860cc802102c2129400a4161802a17ec0b0864d002a0c2c2588037033622a471843a39d3e19ac752410589621934082819b08f20eb46c14265800620620e6c4bb003623aa0ccc1cd03320992156c27d0e910a5615586ae84cb005413283ce849717ec203824a84cb0e1415684071d4d092e1118ea6839b005414a824b1d463b840e68ee1002a17ec2008343006e1f7c71d881904ca1a0a16bc1ef0fad092e00a8021052a092c5b982d7068b26b44f542d78e7a248c01b80331c7a377410686230c661f5c21590fe852b005416b82951d463b8c2fd87d5068a3b0214ac2d70042005414a833316e6) (q (ReplayFast.packedGroup 6 0x5e40128445041a36940ea82e103b6066401888b50442068a222c5b30c8a16ac27e820d1b4a075417081db116a095422241a39c3e09640d581a284430954110444583560eec0a087fc844306ac1dd82210ff9040e04a807902f2040c01242e5870a005c21b820d201a07546a78b8d011d040e1728103085316cc2e38e11041a36940d5862303aa0b8421481db116a2f2412a82590f7a1f045328f9d1fce406432286d11a06417c33f8f9f050e186a172c03100a7083402982e48207262c2e381031c21091e0018a6c812b01e40bc80250b2e004c3ea82471eea02547c284850f95025600982471eea19142d584451f0e16d427e81990062381c36281ab07761ff4842877f02820e74015827d083a02541c7808e888b004c1238f7509360a9e1538b4c848f0e142db896915ca3e1470386710ade415c12344298d8a197447143e9805e38421f3c3e907ce42021f6c0f106510df63e1905d06ab003443287870592138c1aa8469123211fc1e44197a27e41741ca839308ce065c23442c9a1ea311443241978a9214842608445032d05be20f80370626000c49f834110620e2c1f641038b6e05bc08142b18c4a1c42154c64b0e7a29e40e64297859207fa07bc3890a1e336c39d83070e96002a012c079004a05e4032c58f088e07bc0ed8bec804b01e4032829701ee00941548e810ca21f7c02e882506f9009607b8065004a0aa601c86510776000c34588190377125467987c8804b06ac07b829700ca01e40128e6705623a0c12c813d03760aa474242b187122dd207bc29700ca01e41588651071203dc00d8a750966140c23c8fff132d0ac62838e72804b06ac41b84c500490a5e1628297006a01941588429006a0ed2214c31d1fce1944224838900f210a45b3890b113d0ac614b803500ca0ac41b6c65112410ac601a831d1fce01e40d58d0302521f0c32884a91f3e0ac43a882591f390a5e16280650ca201e42e6829706da11262de84488b9b00d432889210ca20a5c2548f74852f00d414b8255106d172639e85bb11861f5a29bc8ff09c340cc3f4858888533e7c2708f9a82170edc085436d88523de2104c20906d9031e49c80c68897114421d43eb808a09b652b8328839b1cf432585190a6e1c2a032c1cd00f201941368ad90b9109b656c826d1f6e06b41f58fbb08f60c721f5c26d1f6e2b640d6831d07d63f9c6818f8084db2b643ea8f81062e0c7480c8fe70b123eec2da832b1f72112c3d7826c89f716d44df4065839a01e427d80648b9317ec1f2406580ca141e01c83b480cb141c74081ad0b923a143258a3f1cce019410a86c50fbe170443683150b761cf413686ab0f7a1ad40b686030ba5172624d87d51cce0a3c57a45078a0e3a1432585b50faa399c2f68e830d8e066410a86c5118e170614382a1055e29c40f183288a0f1f540bf8e6689f70b140e6444b876e17d4345841d092a304c2f2851a858b00d418e877d07ea209420487cd0949073603c82c515b2073473a844b00ca3a221f5c12907d5112e1c28ad912d21f54745844b1cd1073603c82c515b2141c03c87d509f603dc4a184290f9a1f9c7d18f8b0b123f342e081cc8a0f2b643ea850712861ff2283cf991f020e144b4832b1f7113ee0328fb687d71f341f542c580f20b1427d85070b2f00e40cc4507892e3a0227dc2c500f214f473983850b6e1f544b48e671d0605be12c81ab02de1f0c274c01b111d0fae0d683ea89cb0edc2b343eb83260fac12144e1835a340a202c40507a9134e1c28968898b0a1c12a8a12897717ec02144b7964e10666c9888687ab17ec1f043238bf624c210ac039006a2a0a081c3851c3a25a470f407988260f5410a80790206128c78a83d506463a8c2838e4a82c7025c1e081b302c50f5603c810307023a8c6f580310816128c15d8f1482070164209807902060f5419184a309623b321eac381020601e41ea84131bb638ec01783870656113c0328ee31dca26e477043d5820601e43ea84131d8101e620c807906472a143878061088d01e603c832307aa3a7c20c83bb0faa3a744ff871b1d5228d414384d487ab0f5420c432380f21064258832288672524150832886471f5420b83871072454c1c38ed1001a1914446862316ea0c8c3bb843303561ff444f84d50e7a1f5c0a086790596131438544198832004c5504419883201e425b83811ba112de1c0807908321f5474e859700f2106425d89ff0252000c25b8ea889770e0403c841909463a7a232c7c51415106602c8418886710cc7678ed3051e250220cc4b1083110ce3ea8ebc883310641c0807909460e1c6eb8e37005e20e40328ed116ea3b3a20cc07908320e062c78381088d10663ea841789463af21c0c91d0b990b7e017800280f301e4230842b07010426147874080f30b7c23084d30212040c20c843300f237b41dc871b0f9a21ac050841703de18d43eb407988c2134c018807888670b7c0818387137210cc01883cb0e0110ce23084d30212040c6c7812909f510666f8803109c10b7e230838109a6040c1c382df0832379c2b78b9f1e3226e421942df8206119416f894b0a3e0ff425d8df10a46139225dc94b07fa147c081844f006237b42e7890488cb379c2328f1a8833170416f40fb86de037a03cc1290975012617081d903ae07bc0ed807901f601221c0c38109a6106427444d5870e) (ReplayFast.packedGroup 6 0x3c42044c079011217e479a81050c92203c05b834704d20bc475581531be6188c14d8328820b01e47978f351e720ee457f849509363cec17182c10556193c2dd86af0d66130c21180e901ce0014009874d11d902260448085122219f408d40898bf201e479a837507723ce432a85b1119a3cec35b88a1025a0f441d5406981123c4c77b8f0500d23c5478b830f062a400c8198337090a3c64133880e80d301a446685b1020a2332034c65504ae123c243821900d1095e78d8f171e321adc32a88a1025a3c5c77b81c703660f1c49b408981123c1c79082571e3e0ee42cd8f250c9e16ec1ac849505820aac12a86af0d6a1bf413b8f2284af3c841748359227e12543f78bf28113095c7858ef5062a40cc1749085061e213c0448f0f0b7609ee1e0827a81133c2c0448ef484af095c1749085054e036414642a7919a209c2d8428d91063cca12bc25711063c2a12bc8831e523bf403c8f35062222c4488808505c2138c37b87130236095a144c2e9210a44fc282427b93520e7212bc5eb1e61084e1dd84fc82a700c42b14073916601cc27e4125877603be38d82e8809b0f043454027803604940128043070a0e5c0bf802715ca119c7174027862612040d585fd09da0c3c02682e9062231043bd9027051a0a2482e88b10ea22f2481b82570476084c2ca86f50aa6128442387a3101a03bc0ab8026824b006c21f82a7097617ec2db804307b208e41c282e9024a41741a2894315ca054c13d84b71c05054e55f8e6302a6370a25dc43f054e17ec26985b700860e14174888f15ca21746ff44b78b9640da19dc84106750a9e21f801b0b7a068c4d58e5d006e12ea13ac0390251010e021801d054d010e2a584b70346009400e8275006e006c2fd85b70085152e25b801d034610fc72d80370a96251c7b3454b8346007472d8037070a2dd4195c32b1ec512de00e84b703463a2401b854b004a142c7e744b78a96068c012801d096e09d613a8e8e896f009400e8385006e0d0c2fe84b700362b94713454b803a0e141da8037006630c42a58ae51bf5152e00e83850a962b942cb44b7880612da2e9c7e7179d17460a18116884b15643f38c3b0849173e18d87830bc5173601b80331b89066e1cc819a8b9712541594567871e07621d4c5670195054e2768403075230d40a94597806e00cc6e545918bf23e222b3c8170189156e188905720361d542ca45498bf23f0a123c485048d14be2fc8fbc837706ec0128f2889b30ba42018a8a89671fa458142b38ab6328416789490565007600e84b310bd119e01983b4879b1f7c4a743b3987619ea007c00f20e50ea62018bcd12610a2e20182a484e30adc6e9426b8bf21d02101c2790651060e0008904829b17e4711401d81820072072c47f1835028e2868084803b080c1d4801d087e12cc00d85f101ca028c4cb40e589463cfc2598567076e3c1c0128f8901da04040d5828a803b05341d484a3003a05e421f850f1cb23a1c175801b0b22119c55d861d208d007600e80e5029b10fc05140e58752128c00d84671e4a16f44c88f2702f200d417580e500a63be2072c4a3075216f44c88f2702f20bac01a8591029a218414383cc814712cc00d85f101450076259801b0be2007421f80a3814609ac1d940a3803616f423380a3096609c42b3878511d6039407484d90f72269408880c8803b128c2de83a902f200d400e82eb087e006c05184670a5e060c7e2452f80a6060c7ad40538dbe40b200ec4a302f200d41d4801d0946014c2978f5f00360964233845d1f9100761d4801d16d62cec14381a9120e0964029852f894616f40518fc68a4306d41e385de8a2f0fd418a450f9cb20094724432584e620da048c0910649141e14789648a0713844a7424d830e09340c444fd831a0e4a264c2790a5d0ea602983a8898b100415244c1806637021d4c5bd075112a656782e887530f6414f861d07520edc174913f1101125e2fd840103f5121e32a8105101e09dc56542038b7a19920a6c56d040605320fec64d03f9110e20182b686ff190c2214163805e058a192c10506490cbe1bf832e8423192c108447985b2145a234c3710bb50206002808088cf19343fd44498b5e121a222c03312a9046e082811a80ab0cb402a4227844e247a012c1670049110e2d68aac84bb16bc12e44378caa09a2214c0370a150cce2bf896c85cb00e4277833a837700940dd82a783460a7c72541bb804a1f5478481bb0a6e3cb20ddc0251e2a17ec16381b308f5014e2de8990804b014c01280790ffa04a410680390441068e00b898b041a10dc582887480a706ec02981ad0345014e0dd8397004a014c0c582a70c1a071c1e881ab077624ba153c07900a60a9c70e41bb892e014c01280791f3606ec153c079004a1ff42aa872f02f108862c781788377262c70e41a387721f7c40c886d12e6175430083148333126c2e54065860e05e2029c06500a502fe7fe80bf224902560a1878680a7025402986510ffa0a9c89f81ba812b0094029809500f205e42cb806b1b2236340d583bb0ffa0a9c842877f227e04a42aa890d005a00ac3e48391088615442648527007a1dd410b8bec80a701e40bc859700a5040e0018831080624c468f829880a7040c03c8179004a0b9402980310851040e04a80790faa3e041998f74812b025403c859702f10256081809500f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1384538908520ba22646a0854b0d3210740e78b4880df0a3c0a888030fc220ec4108611205901b603c873d00da37a4017831d08f602b40d48f2109f6042c3ec406d8e7a16ec32286230d8a0fac36582a10d5500860cf801900de0e5c0e380690b6604147938f251e0e126c324826900da0082082c5b3070e127c08241c7838e3c9c792849b051e1384421889908d61a6437586ef2035071e4ff821e80df16ec0cf8643072e008c00c806f00d216ac363826f1e0e09a40108099006a16ec12482b480df067c1c086c700de082408d82e9210a16ec0cf8643142205e41f685c1038d0e060378f210b76046c09642098b76190c6f4802f0002000c41280ad1e421b1c51a8287038f201c35740ad82c637a2037c5bb033e0e5c00c838704de26e41c08623111a082401a844907da10845ab83b90a5a06cc0e383d1015a1f340c8806f13dd108632182e90e8221e414384950d661abc4ad84b687db0bcc6494381841200bc5178df30bf2220a104c003117a20645ab89730772136a082cf0f020a15820cfc023003208240cf8efb04d701e430c419f841200640cf816f1df23bfc1c085ed1d35067e467819e80cb138c27780650a31067e1048079033e07c63ea8f06833f01e479184851a4a1b741358f2509360a3c4e78aef211a2ce441d84211fce22446818fe30d3207c40cf426b80f23c8c242826b113e16c42578de90c461b141f586cf0b82181a135c73d0b76192c03c8f23090a09ac2578de90c461b141f585c10e6509ae39e85bb0c9601e479184851e420ee426f420984d6008c10483c18bc63cba104c26b05ae082409242d7890a1c02164c485095d09ae01188cf1e3e3c8c793826b0c46046c174831109ce1c5482e88670132321412a82c908da0bcc17d83ec84d71214243421f8bc63cea104c5f91e7106c610f8044825b0c5416390331fe6216413d40e187821d6205cc11b0211008e00e801900463bdc070812d1e3602e400e839d1d3e01e478e864d0b76267c27184b50bf2141205cc01d0046038400c812d1e3602e4782412d803a3bdc096828f003a01e41358f1c825b007477b80791e3a0f6478280690caa021448884e305c2171c00e83890b6616a42f58a6281c300740118f1301c2194409640e18046007478980e10c9a04b601b892081c3008c00e8f131e3a006477b8f1b01c2140c78240e1803a008c78e8f130caa100415282691d3d008e070841301c2008c00c82d7041206c477c859908aa00d41c4889f063a3f9c25a812c88ab194431442098e7a0e2444f85fb04110b5e07082678ca2095a104cf0706060822096c51d0a360a1c2ee82d71fc5008e011812d003203842fd8f251df203dc2388178804703840d880231e0d06c60708599006a0cd2096c01901c204b432882c706220c2c7f390191df21624792412d81c2194418582671e0d0386070812d02360e740d88375806a1502096c0e10c9a095a070c12d01c218e41ba85f91e750dd6082811b08e206c4091c123179504b631c80e1025a0dd40928f2486eb04b408481251e0d04b620f833c81c3006400e823904ce17ec03485b301c2046c0428375025a1954450412d8caa04b44c7845510e518e600c8f030bf218e2327c5710c3d18e600c88cf024a3be231bc121068518a601a85710c3e2484790461f90322094353461b86ba3c9230cc8cf1e3d046e2fd811a899f133c1fc90a508620ffa308c89505c2152a072c49501c9183e20581068beb00d42fa460b9f0a17f47ca460591ee1862198c5f91f2d0c2e20f803706620c2a301c5f91f9117de82b83548247048c877438187022a142078a1b0a221b142c783070e5a234a2fac02f1ba917c60808f8885cf0f04173426584ca44ea2f6c3f5173d17961c48ae48bc717e409245df9c7600c46e540898f4e406404443e98252250c1f4401f8c8e007c40245db806a10922eac2071a722dac59d866303b1118e01a83190f4a13c425d84630569172e12a81408113415c04440d58bf214ea044c2eb09e2035482f8089021914ee0da83c705d20c54187913f0f8a213c30742f78c8a0bda208c53b082116e629d8492871714445428b990239091e01a8246824300bc01a8dd6803316fc00c404b805e293a014c47f019a032c09080ed00960e2c014459981ee104c0bc458583ba102c15b4563880601422a9c18d110d153e2cc8b4688cb11945a3454b89361e5a2a0c3bb0a5316e415d404380863c220a3c55f028d023e20e808e8a0b0c4480c82eb20be1c7c2ca44d392c625f2260cf8b1456382225dc3f50ce912de36583288087010c78f44a193723c5a111c5b70445022e1b3808a890f12bc6f4447780fe018a229c14b0611108e229854e875700dc260439d8a1a267a1cdc0ed02ab0eec0aa434787ea24b2153c629054d022e1bb829b01150d161748485066f1dac27342e3890a069216ac40109390b062c286908557192413442a78a521502146c825106220641cd42678caa095e1dd82c71fe60e7c67b84fc82a70e24306401f803e11f2089c50d02561dbc08c87d307fe43ba05fc3890a1a02fc892876f08ee04bc266408b8226022a05ed0f507920b5439b4089850e02f2034c06901123c4c77b80791715046e2fc8f2681130224783811b0faa3c9a08dc5f900d1017e0d9805e811301a40448ef50faa17e4781408980d201e404481058bf2) (q (ReplayFast.packedGroup 6 0x14f41718eeb060e0252035c30301f60044035806f01420fc465283811d2d0fc67e28e85090a004c88f8ac309ea0b96397801481430044035806f01360fc40f381d503de0b9405043f1877201ec1c08e2a856301ec710409b839a079c22381d5002a07bc04d41cd877209240d980b080d70044035835f056216840e6435f994a27fc74942c99f820eec1af8fbe80d7059c035885703ce2a44223828f152e3f5c2f68fc080d701ac1e589ff1fae0b2471440fb860603ea1f6c4850fe90d4600a809b806a026a07dc0fb0c9609960d9823681f70bbc07d421185b20a8410840fb80220d442d08ffd01f61b140f385c1088e0eec26a8fbf1d02005401a826487973efc70e82c91d0103ee00885a11ffa0eec1e483db109a1c6c07d8a3486a3004442b83d106a232947fe8e1d082a0eec205897486a30eec1a883c99c3a01ec74043498bf6036a108c58b08f103ee14382110a3a0d2406b80fa878303c412643ab8b1e037a1c0c48506db0ee437d42b19f7e0ac47e043559a0631e464443498c960d221a8c387113d038e0a1801301c502567148e93012a3baa1a4c5bb0e4508de1dc85bb0e7a0d24143851d0d56125435a82368693064c3b187c7092a213c23a42278b5e089a037c80300de20942cf84b2867f298c1718e1486773e741718e10867320d46204337973e00042aa8e3e855305ec154832886673ec470c82e31f4d0c0e02185ad134205ec1f542e58a5a1f32113c28f15ee126c259847f11322a9205cc0430b5a00441a480b9044e22dc0c242b59cfe3a1474189cb15ed0ac62428af685573a141a1802f1c410aa617e85b30e7e082c31682350c7a10ec2bd855f11dd0a663eb85c9146509b64d0804302f60e3c136426b828a1e1a124cfc102c63882123cf831c0e058c733423f892a039a11ac0450c6508ae6e38e37051639f210fc0151eea15c473941c18bf607020dfc5bb0aca1ab20bdc1e1037e357a0a4c14902f5012e02585de841310c4226404f809e07520f8c7df0bf20c520e6cffd1d01071e2cb83b483631e4c18083ed036107062fc8fa0834f233473d419f9cf2399451b8e36833726840ab405f9efe0cc47c98f9500be3e3a0c1cf751f0e239c7c1417b8a120bec08f4157808a1e44086c1d903c2041617d832881df00cc11a40cd80321ee205cc0430455009e0b38026816f00341e4407780323bea021c1c1099100f60ab803c8043055c3ba40078032001c721804300f2143c0108e4b01ee38c401c836c8087001c0218e4900ee394a056c56f0c3d01de08080070042392c00e852d1c8d010e00380211c9600741778e468043001c00c8e43004201e428785fb008602b4722853d05d238c482e8307088e163c1aa83ab1179010e00380191c86393c01080790a1e17ec45685d905c638c42718b5b1b8100860038e530042010c00380770bc6392203bc0070032390c27685fd0a8e05ac17483151c62394441787e9055624c47228dc1067e003431183ed025611fc066825504fa090419480450b820b840a2874306b5010e0038e470086001c72985fd09da001c174882f1262094c6e04021800e394c2fc800700ee00840928e4880ef001c01080438b8a3922011c3fd10a20fe2010c0071ca617f4276800709ce393a003c0230042001c78a80191df601dc03c87d5008502362bd833280ef008c00380211e2a01dc2518f1e80ef008c00380370a163cba003c0210032001c77b808d07b2001c00c802100ee066c05b84051bc502de01080070032094c77b40778032001c0108ef700ee111c12981db0886378a03bc019000e008477b8077011b128c77c40778032001c2148f02800f0084046801901de001c03c8f13006e02b478280791e260c645c485fb080204241f880651e35001e78e80071e0a01dc78980b71bce0e1c017831d089e1df478d8573094102de4bb83870cb217e408482e914223c6c89f8e9f027e145453183fd110d01de01b84ed0b0d001e78e82390c9202dc13b82e104d23a7c2318077000e041203bc5fd09e2203c14380b705c200dc4a1831905ca1f343d28076811b0e1407784a3011a2dd414f8f2103660f1c6dc82531bd10236077810d09460e1432c817b1e0e02e47928643027e26e408d8a51011a0a1c11f417b855605e408d8516821b128c08d81a680ef01dc08641398d8a0c1c0e640ef804203bc03c81391e2600dc78c8151890a0a641a88342827303bc03c81391e461f5478385bd02a205e400d824682a301e4183844704a60aa46f481831e4904e60778079006e094c0018843103204e40bc83d310f60f2c24a84e502f504e622381db0626110c1e5410b806e006c19d40ef81de008408585fd09da04e42738f18827303bc08585fd05d2417401b8435083a40dc24a801b224d042e2038f3881df00840778f131e4616f408d84e905d103be01084a31e323c7424281010bf20cda010c0230032008477d826b07821862010c8cf033e03bc01080191df20e1c5ba8efd02163c0424d88031042415c23584e30271042e1c38b75072e0ce403d8de3099e1b244e940ef8042006478180ef05723c0a082cbbf00d103be00c8021033e03bc7808ef90bf21582077cef9070e0e5c4dc83390bf203ba056c303016d01b61ec84e309de05e418382b10b1d0086467819f004201e40f880790c8a01b4792849b051e01bc79085b3146a) (ReplayFast.packedGroup 6 0x1ae0d28dc680a701441928051003a014c2d6806b01ee03ec7ba8f791d7a100401c854481f701ac02985ad0b5e0144008810303ce23f40ea82e103de03ec00e8a71051e1bb40fe8f9e8207040c2fd805101ee0e2400882e9227e20bc7fe84010ca21114691410380a6014407b806b0b5a00747cd8e11002a102c291406b80a2194403585fb04ad03ee2fd813280e317ec20085ad07120c2c144879d088a040c6e6406b80a616b4008806b1f0601c436281e703aa07bc0228279040a257a038c0530b5a01ac7c1805101ee005432880ad1c0d01ae02880530b5a16bc03581e71522075414780fb041a01c474240fb8b5e16b407d81e703aa07bc07b835082670c544f48c4081f73f04038c4b503f901ae02880f7002a19441c4801100d602b40388ffd1b9101c632880f70c9e0052035c05300a203dc00a85ad1c3a102c02bc0310575014e028801d10ae014c02b8f751c0a100c40081371ef2399420c857280af014c02880f710ae007407d813700ae39cc6e38e77088a235a02bc051003a13e407b8857134204cc0af8b730712048402b889f00e201ac70a8e170ec23862035c40300d501c67688ecf0ec20eb2035c051003a15c40358819110e3eb202bc01d02423e6c708831d0efa15ca029c05109f203dc42b89a10266057c32883890022014c02b80fb026e056420f8e6b1cda227c1dc861f00e239ba0acc857026e173427c80f7134204cc0af83890022227c0ac8e0d1c1e382c1dd828d00e31e0403841598806127202bc0f710ae194400a8e07100202b47c1405380a203dc42b8053026e111419383e507ba0aea029c05101ee215c3288011002a03ec09b8215041e05641248053025211743e68056841f37240568e8082bf123c40f415980a216ec5b9413787121e7207dc80100a101c602381b308fe0afc016406b8022141c22e81db04aa0282028c07100a201ac07d81370b5a3e2c42684a31642083c7bb8e691366382209bc0fb00a201ac09b84a31eed04de07d838700a201ac00888571342227c3c88f8d03c20fac0218f8b0982239c40840fb80a201ac7c080fb0b5a26ac7c540fb80a201ac7c088571c1203ec2de8033064e04dc26540fb9f02215c70480331eee03ec136872b1f1503ee7c08f77066a39a2028c071018200440288ca500a201ac07d85af0b5a21340ac8e651ef63de40af8ebc84cb00d41f74159909a16b42d78159041f079c0ea887d0d8a004426780450afa03d410782790aea13440c0898901cd057e01a848507dd05660ac8dc51baa17b4706415982b239ac1c08e6c82b3102c2fa81591d8617b47c840fb802201441ed837302be07844d0818b07d6215c008827901f6061a0afc01100a20f6c1b981e11342010c1f5405180d6099402885af0b5a0aa40f3881280a3004442b826d02be0aa412f828303b60144702803308060b92028c5fb08021cac1878e0b00660142154c15f0552101c7bd42a98bf61cac7c882e31c15057e7ba8f831c0e102c6d986bb083a126c7c3820d02bd099603582a90b5a09941a4838303ce111c467853d1d7909962d685af0b3e3dd47c18f8507722bfc24d82651f0d0aa6035885705520d7c1c1c5cd07690d261a48e6486bf215c7ba8e671f0626cc70342a99342010c15443559cda101c73343498e5639aa181c3b907da13ac706423b862612142fd84cb06860f1c01b8e90840b06cc102406b818201aa113c01b07f501ae113806b04763e6418181670692384c29288568693236c7d1423b844e01ac008830302ce062c29288570475089e0358303044e059c1aa885703ce075422381ef0692298c4568ece86ab26ac0088e15080600cc2038fab04be0a0c0ed82e580a217ec187422780d60c0c008818b044e19142d78ab704be1e64141825d1342078407d847f1c2212bc2058e731156004c6d2849507d60e0c07880e8844f0044113885703ce16840ea84471ffa07bc1728a91050e0a3c1aa84d507da3ec21aac3ed1f390b967d58f9b1d9e39dc14ec4851461089e008818b044e08ee07d801106bd089e7ce8e11090a12bc27a82e51ce5026e7d58f9b1c2a121465284af1ced01ae177809b0f3206a455b864500d60c0c008818b04ba03ec23f8fb7044e0a741478fba81370bbc04d423799c6340a04dc01106aa08ec1aa809b00d606cc1dc8011044e08dc1afc35f19fe06040ea827900890d7e00881e103ca0fac13c80f1030e213406f435581360ee40358303002206a41aa81e703aa07bc0c882270f9a14b411b435583520ee40c580fb044e08da07dc7e5039603ec23c42379f760d547dc42278c9608da04dc06b060600447db8ca51d120eec29687cd0136089c11dc6c503ce21f431182030301089e03d8e24813700440c581a90fca340c0c9819118b6072c7e6828703de0dbc07884d5075501ae181809b00d503ee183838a81371e6412f8ab70136078407d42118026084207dc1a90022062c2fd8c4103de163c037409b8316191412e847f00220a0c113825f03c21e6455b80fb047600441378e21013613d41728e8484df3f0471484af06bd08ee34e806e81f719143cc81a904be076c2d789a105062adc008826f082a08dc70e840b014200bc0188e81002a3ff4183895312ce159c11d82a112b90286028831a80df11e40e5406b81f60c0c035872b00dd02562d08ffc80df233c29b8fd70bf6))) (q (ReplayFast.packedGroup 6 0x6fc05d81cf0881026e02c800380a2062c08785ad029e000c0f3805f828e1d6a001c14f021e16b42d7800300a2017c04d81c103d5026e0ba861d013605bc0e683ca81370e0c123405f829e043c2d685af0006014402f82110135053e0a7818983ce08a20a7c10f002216b40288167031206dc0a781c105d2081419f414f836e06240878003002216b42d78051029e0e0c2f882050591053e0e8861d07762bec0a741d1862a138411d82aa836f06240db809b821e16b42d7800300a2004404d8f791efe0814080409b87b20144008809b03a2074c102890483a717e47da41d182120cca0dbc10f0b5a16bc001805100bf017c4ff8701090a38ac7eb81631d2d067e0f28ae2831309e413f8155808a01ba090c5fb0b21043e4d080510022043c090800f030e062406f81a901da0504107815503820d0a0aac20f02a905d610783428283004406f80f302ea3d240a088c1207505d61fc90a5127210c4226903a82833d2481d83b1175615fc2af81b68243043c001805104aa0a0c09081410382074418a84e70fd23ec46408f7a828309e414182551342014442b804502820d542fa83e5066207e430541418b2605020a7c5fb0491050612090190622067c30e412180a2000c141865704f2095408789a100220f643308857028201142d981d901360b8409084171ef63dfc1e38ad2828309e414182550006014402285b303b20b840a0805f824a17e402f4141848214b43f3410f80a200440b98187035205040ba814f03820ba462083a5016641740f782870f660b6406580c508fe07640878c3901cd053e0088189030e08b40078051065e066c02182db05b22aac34080c50b46124429f821b07ee134c637857f029e18aa0bac141002205cc0c3800f00a2066c0e982d90382032c19d82e908fe0f8c1a14141802205cc0c381a9001e2684001805103be08540ab804305b2032c23f822b02ea00440a0422b95ee0c4c1248e84842b00440c48187001e2684028832f02ae010c16d868108fe0854092817582ea0cc210ac3d915ee0db413741df802205cc0c48187045a06a4007800300a2195c0cd836700860b6c16c82cd01960ea423f858d0afa13440ef81d30ffe08540b281ef06aa310418185fb0a91085657b831304920ad20e9c17303a5048612087e70fd204a419b8b9f0242373a108c27f02fa1d6a057c2bd015e0c22107c215088a0052086c5f91efd02be1a68d9880070044001810d012a004400781871342083c23c87b3071e07641a580ae841f26840088187001e084405d410d800609e413f838f021a05f40ea410d84f2000c13f838f00a2043442b81d903fb0c241a581bf8126108c5b7410d84f209fc05dc38f00df04340ea40038316000c037859d0b3e16bc2d68011030211a405d41af81e2037a0c8c01108d202ec1b3836f01e20c2447e80de83030a8407880cb0fb60ea205dc1cb030207943f68329055e3662037c0030022062c00781870312268411680bb0322037c23c806f0f6616d40d780450e8608d431684510bce10ec15781be835f16d41ed895b1292035c35685e7008a18b20c8c18b00a200440c48137030e06a44d081d302ae070402182d9059a16ec06583a90fb611fc2c687ff146624540f781af0321074e4d080110312061c007819b05b20b3406580c5075214fc2c6823301a240bc1fc419b8022066a05dc18b0022000c0c48187045a06a400780bb08f201bc3d985b518820e940f7828703a61d0c316863d02ca179c0df843a83d70ba419d89430455074e0c58051026e003c02881fc8177062c0288003026e00440c381a901760b6416680cb018a0ea4620823303de043c0ec40bb8022061c0d487b301670bec19c400384f209fc05d800304fe09e412a8051002202cc0ab81d30c3a0704022811f02922c740cf41d380a2004413c827f02ae09540bd83290b6a18740e080450e8608d4316863d087615b4157835b05c2067e0b7801508121f9c12085f0823f0114184832903c2074a059c0b304fe09e40288011031605cc08f8369039606140a4c0450b761d0c11a8a590c59047e1848329022f07843588184816709e413f828302f60ca40018051055e02cc08b81d109ce39e45088ed0822f05ec19485b50e8607aa059c14505f6047c08b85390166144c2ae80e6800709fc13c8003017705f43c6400380220f64141805110ae067c05d81490ee205cc090809b00060c745cf877d0ae6385a0b9c27f04f200440ab414984f200441ed83730fda215c13f828304aa01442dd820e817709e413f801107b60dcc0f0832902e61fb442b83870506095402885b5017605241078771024204a400187e7173e3dec76889951f65083e1078717008a14b42e981d8841f08d420e85f90776229403d84851c59067e13c827f00220f6c1b981e10652252442b828300a20ba482e8125041e04a4090819e841f051417d811f022e138c059823f08d507f60fe8125033f067c73e41fd824a18da0f5c235083a0cf20a4c5b5129205240a282fb023e045c27f80b301ce12ac34d836b0be6116c2f741a589523eb20acc485042505061dd814105d104de141879904be16bc008864306fe04da0a3c01106e20dbc13f81eb144104de126825d05b60c32099c4031345040e078858a81df13b407740fb80661362029cc4f0026174409781470a250146028841300a5) (q (ReplayFast.packedGroup 6 0xc1c4805f003a02b47bc8f7f1c0a04043bf8572815b0e2402f801d024a02ca038c18b00a202542d680030712017c2d7859f0b3a007400880a5018e01c430e8771077614b43e6886b146a2414450810f050e1b6c20e875707ae3a4a038c051012a062c2d680030712017c05280c7022216bc2cf859d00e2053c0c8817d04fe02bc0eb40718b5a167c001805100e2150400a8549015a0532088c02f006a17e46f040c7814a02540c580510b5a000c1c4805f0b5e167c00e80a905d205d40848741050e228436d87570a5a39ea054c095031601442d680030712017c00e8637012a000c2cf8256814b067c0aa409b803a095c73240958136045c04a8051014a048438b80a510ae0144001809b017602544d0801d00220f6c3ad81e10fda0ca4054804513c2031c0ec833107a21b542c1834b174204dc20e810f1ef61adc7bc40a58006025400e80a51cca0ba442b913f0fa23712052c0a5012a026c028800310ae0074059c5f5062a02cc10f8ebd09e63dfa059c2e9227e0cf420f87d11c0d02960018095003a215c05283150f0204947bc85731c0902964d08051013604443ad409b812a000c00e838900a200440c4800b014a066c02182790882013c0c381db08fe12240d480b313c2026c163811f0b9a060a04dc09b0bf6182c4b08548823f0b1c174830f030644fc1c98563078e382a088c1e106521fb40018011018f25241ed83890b6601142d4823503b2109c218834b018211cc23780d7018e0fe2060c0e701e6263c29a836a812b030408881170182014404a861d0222215c0ba4095812a062c008824d04aa030402880030222268400e88570eb607843f6811f0ee2043c022841d026f0fdc0ab8164823f0c5417487e90a5a38dc4ca8e7c8223000c00e80510312066c027847f091202cc30e806b842601aa060c0c10222045e320814a822303040c5809513420144008824d04aa045c42b8111041e047c1b481cb030a052422e809a8223045c42b80950316004412680c100062684028875b03c21fb41948949026e053c00180450222168c25e88a109ee263c439821b02af115c31841178182000c04a801d022e0c543c088570ae23b3c2b98dd6822f02540c580c1024a045c0e5879f02e9045e06089a100a200441b48309022d04de25a8b6709861ab2060c003134200741c480510022002c060815704f2013c0c3847f091206a405981c1077627841c9823701350306001801d0712004400580950182066c13c804f030e11fc0d489e1074a0a3c0d240c18336013c23f821281672f2c10490ee812b2684001801d00a2010c0bd83290182066c05988570c3a1dc402180030022256c08785b3012902ce0288003003a04dc71b8e7d05d6411c0598e7a826f0ba429688f5041e0f92060c0431342000c0bd8329002203040598157026e053e001801d00a2074c23881418bf23b5209bc0111342010c0ab88570b6604441078003016600441dd8129127e1f343f38c6905610446001801112b608d420e810f914a127423f83fd07f2263c27b878a8183010c0288003017603040cd80511342000c00e831510ae1d6c0ed85711da23b543078dd68183010c0cd8315058e0ba47f9852d077615c42f480148177123c12f87991562057c3238177065a2382059c389039102961c48011091e0a0c2ff8614805300a427a4095883a08d202fc1e711fa2b940a381d50ea611dc0c4404f802209e439c40038022000c139800f077a016c2cf85a104a2093c025c2f110a6037a001c00303ce013c028818b00be215c001c011000602544d0800300a2013c0a5810e80070144001804f02ce012c052859d0b5a0d0c3d880b3017615c418e81c7104a21b47f380c10a4a089c29740c184f60aec2058e24814b0304027814b1342000c0258051002202943ad811f0416076417080bb02c209540a0818701be07040d4839a817717e47c740b38bf23b9a052c003009e012c1a1404f802202cc0f38ab7031204ac29580a5009e40ec06284dd0b7102ce008888b002202cc2d08ffd0175013e0be8279009d02ee0088051016616b42d7859f0b3a067c05d815506ce09e40788181075216342be87ff0e8a184a05dc01100a202cc0cf85ad0b5e167c2ce800301761ec40aa836706ee09e40788181019603141d4847f0a7e163487f841b0ad60fe40f7811104660a1c7f187cd227e0e4c1e380011c4902ee174814f000205ba059c051002202cc65280ba81672684001801100a204dc05987b10382055c13c80f10776061c06581a908fe0e4c41f88110efa3f9c03a40b3826e05cc00881870352000c05987b3008603c4065847f09fa0f1c7db82ef1f4504de4d0801100a2062c1ed837302ae09e4078818701960314166853f036e0ea410d8137214a04442848b90836f14fc2c6823301a204441fc416f824a384a0a7c1251ce9016e0088273001e016a02fc5ad00bd026e2fd860280070304008800304e6026c007c00f03ce167c131409b800609cc1de80110136167c12882f905e2037c48984690651026e001805b877a052c02d40038022000c04a88570136052c4d0800300a2043e3ad81e1021d052e008827908f2061a087c38f0652052c0df409b8006004404d81e700c602942d0902503a902960f38011025602944d086410859026e0088003012a000c028809b0177268400880530286) (ReplayFast.packedGroup 6 0x13602c83471d2900ce02c8006804701c42de85bb0b7e00cc7a980231cae08346d2805905c23d2c29e839901d6163c7aa85fd09da156a011c0710b7a16fc01985b31e9e011c01189ab1e95008e2de85bf0b66168c01180351e9e0f1c1f78343054611fc304825d0a9e3bda011c5bf0b7a0e6407585bd0b7e168c34e8f550b663d3c2ce85f9062240640118ef7033e055412f828300d61e62011c48b076604dc011403380e2011c019804d0b7e16ec2d985a300b201847308e331cba09a434e8e551cc60d7423f849b0b4616742ab80e106b21f9c44b86eb0de21a4c564824080c316ec2d985bf00c2138c2d180ef01c2220c1e1869d0bf23dca077c5a31ed60e8c2b0869d0bf23db2070c49b20fa200a030c5bb0b6616fc1fc90a507fa1074218862703aa01846d98f6b1bfa126c161406187f200341ff8061052501360198071008e16ec2d985bf0b46167402c804d1ed639841dc80350a51013624d83471cba0ee44ed882b0ade11fc562821d000d00ce03885bb0b6616fc07780331eba3d6400a849b009a07640eb88030d7620842fb8df8809b0c1c37c8f5e806701c42dd85bf01de011c2d9803309361cac7b540338b7616cc2df8033009a167442b85bf0b4a1b8c0708179088e0c1c0ed8da505a2001a070c60d0682398a019c5bb0b7e038401981691c0205ac70140338b7616cc2df85a30066374c70084470b1e0d74112862508fe0bdc12e81ec81c316ec2d985bf009b0e8c07083071b4a0d0472e403380660132077c5bb0b7e01c402385b30b46167429e8f5d1eb2126c1ae847f04ba087477c40e181c23daa075c5a3073209a479e40e182d63db2038c0710b7e16f47a685b31ec20ee42d180591cb6220c29480351d661a74058c5f91ecd01c62df80e0808f16fc0238071016203867ab85bf0b7a3d342d9872b1ec102c62df804700e23d8c2df85bb1eca16cc7b085bd1e9a167402c852d1cb621ac2a082e7005e01dc42b8dfa80e3011c03885bb0b6616fc2d2859d016203ac070885701de3dac7808a29103218343e28e61168e23cc1fa81db1e8e34b41e140ef89361eac203865b1eb103ae05880eb03f216ec2d985bf1ed628a440888190efa1f142dd85b30b7e3dac5938b4711be3982075c5a50b7e16ec05883bb2276204440c8ff301b23c040088ffd05be3982070cdfd0f563802058c5bb0b7e3dbc2d98f690772200c2cd881b20060e441fe80b10bf63d6a058c5bb0b7e3dbc25c83f680e3011c2df85bd1ea212142dd8f530b663d3c038892b1ded01c62df85bd1ea216ec7a985b31e9e1674008896116820652023c5b3000616f42dd804700e23e947e88fcb1e560ee401281ad1fa6281c7dc85fd061e0b1c427836080e3011c2de800300e23c640128fb30bf2000c3da8f1880e3000c2dd85b30b4601c407080b1000e3cdc79c849b100601e44108f2320ae083443d8220816303841dc8025035a3f74058849b079e3e52070c0031e6200947ec407180e23f5c059c5f901f901c61dc80710bf2166a038c0031e6e281c1e68fc4808f02cc038848501c206b402383b91452302440881db1201011e0d685bd0b7606f402380eb027a20e47cf40eb890a16f42dd85a30b3a06e47cf8f7d04d20eb425d8101034d011e0128485008e3ed2070c485000616f42dd80e1008e3c6a070c003000e12142de85bb0b4a0ee457f849b0c1a37c407080ef07a63cec3978ea881c31214001838102c501c62d98003016616f42dd85bf01d605bc0388f2d01c201a2038c5a3140e06b41dc8fbb00e2270c143828f04aa093c7c0416f800616f42dd8f151f4e00940d68fa9078e17e43dd40eb800606ec0758f151f4e3ea40d685fd078e1eea075c003037603ac84283b9227e2a2411e40eb87b221ac17485fd15ba0b9c7ea40b3800616f42d980eb1e523e8c0128fcf03560eec0b78fb7129e17f43e282e9058e2e5c059416f8b6616f47d180031e52059601285e31f9d03ae2de85bb0b6603aa077c5fd01dd03ae00180eb1e2e07e479940eb8b4600940b28faf1f5a06ac09e8f790bf203aa0b2c02503f23f6c2f084b11f81058e30d8f1282bf04fc013415b8a7639720abc2531eb637e40538259090a092a0a7c2531bf1052e1298dfe8293125435c41479ebe15dc7ad413788fe095487a8df6824339840178e00823f42dc1d741179bee00bc72b4111821e38cc0178dd2821f00c44ab4101890a1c92063c1c516d2090a059c1ab0776172c3a840af92260ca2056c5fd02b502ae42b85ad028d02a684285c281372a1450d8511060e0a9c2c740958b3e215a038cfbb1f7218847db406b85b62aaa011c02303f5017e7fe8e92809f006c111404b831a1f42001c003009e131c13980ab071200441de800f0095014602c81c0809f000c1c480111ffa01c413c836f012a16b4001838900a200440c5809b00be013c056861c809f0074027847f00d5026e04a807104f20dbc2d68003003a0e2402880110316026c02f80a9015b1b0c0d740a983820eec49f83c902c6053204dc18b00a202542d680030712017c2cf801d01521b0c174825707d101c604a85ad0b5e167c2ce800300a2062c03880a5015e026c0c58051000602542ce859f0b5e16b403880a5015a02be1c4805f024222844c7884b0836086c2bf84570c5e18ac022835704fe0642056c0a500e2062c02880950b5a)))) (q (q (ReplayFast.packedGroup 6 0xe1c449804900b2128c02b8e57053a3d4202bc04700a211840118029070e224c02480590a8200d416b8e5e80a3011c02480290946016404d80511e9a396c1ba8eb280a300a42098047809200a42518019021201440868047024602c2023c04900a200a400c810d0946042402380590c7601c402b806900da00bc2a04069801a0f6c095806880db0064024806c80e3012401484a300320b5c084406d8bf2380a02bc019009217e47b840518032012401484a300b204241ba863a809300a402487fd0a5a015c00e8003005201e4028877100921ff42fc806d08123b52036c057003a0124001802900f20e74051850d03a63dfc00f86e904b23eca02bc003005201e402b84a300da17e47d4406d80921ff409485f900ae00a4251800300f201643b8802f1c3600a42518057000601e46c48d8500921ff402c87710812050402383d9070e065c2428ae5001a04ac7d980698a2a0a4c1ff4057805212c4024c003006600a607c806d005214c468385bf040e245c0ec81d51a9e175417e80c7000a0dec4bf81a102fa0382014c05701f201b43ea85fb00d23cfc0148df903ce23f455b88f5088e0b847ad8f5901d60f1c01a83ef05460584094865f0c022a8a014c0690bf603e402b803b005203ac22381db014e0ada014c057005e01a42fd80f90faa3cfc18e878f06361e0c04b802904aa01240b0402980ae00bc036831b0f061dec04b8011005101ae01d80a680af03e403685fb00d20064035820d1026068c2c781e71e96015c075406d8bf6006403480711e96068c035806d01ca01a400c807104a63d2a038c01900e201a47ab806d01f2036479f808f02f2163c106806b01ca1b143ca8101001a04ac13e80f10189040622381db060e163c7ad825906fa05c2072c5851bf1023e00c807100d23d5c06c8f3f00da03e4072806b009a095404780579bf2029c02b408f841a353c00988130c4600341f580f10196031423f8055011e2292072c3bb006a16143458df9092a126c36286231eba0fac150851c81b31f5407c4071803201a407c80710bf61f5479f40718bf603e407b8179003a0e24034801900da3d2c0388f5b16ea18540a48f5880e30064034806d00e209642ed806a80d303e400180250faa17ec783806901b20a1c14783651e4903663ea802500063c1c00381a31e2628d4842913f07762d34072839280d303e400180250faa17ec783800703463c4c78f80691e4a138441280d881f303e40e0811b087e040208dc0f90382068c30e8003023617ec12987fd0002053207cc0f9003204062fd810081f3000c08d81ab077604f430e813702f21ff4842877f227e03e4015802d0f92025c076847f016e053209ec3bb0006046c0d588130ffa076c842877f159a15345a6413780060b1408d410d8bf23aea084c5f91ea9040e253829b01cd04062fc8f5e81ff07746fb40ef800601e2075c5fb0029038616780de818f0bd432e40b384aa0582054c32b1e8101c612c804c80db17ec77c406b8bf6396202fc2ef00bd01a601280030046001c6d282fd041a353c409864b0e7a1f5c14c86330c7e10740f683eb077e1b3c24a86ab01520e8202fc5fb00bd018620083e080bf000c012800707b2068c409820d1b4a076c2c782e102f200e420090471e3616ec39e87d70c6618d420e88e480bb08344098da516ca004c6a782fb045e0ca41508102809b36943b38812808f10c428490a48047008c2dd85b30b46013402f8025008e3f3c7e6805d1f6e17f44a781091f1609a41b18ee080bb16cc02680470b7a3e8c011816500bd011e2dd85bd008e008c026805f004a01740f88fa880bb06b42d1859d0772098450383b9035a01743ef847f104a20644368a890bae01a47dd868f0f79017e2dd804d0046000c79685b31e52001c2de8f1511ce204444383fd127a3c7c0dd8add058d0136030804d0046000c2dd85b300be001c79980590e563c9202fc023004a018402680470cb216ec2d985a500d6017c0d683b90fbe27ac436877f0bae03fc016405f9fb63f0415c85fd10ba2d3c02f406b804612c4030c04d0046000c2de85bb0b663c6c7d680250fbe074c18a404d8046000c2de804d00c2009403c80071e2608343ea858f1e0a05e401c844e80c316f40118003009a16cc023806100d63c5c0038f1d1e263694276894f0bfa0b8481982c70b2a06cc1e38c0110b21a342eb406b8b7a01ac0e0810880d716f42d985a300d601b47d78f790bfa09a417482751d9d01b603683cd1efd01b60d685a304d2203c143825b032617f43e68275078901ae2de85b30b463e6c7ba81ad04d2203c00a82871646031c0ed8035102639ca030c0470046013402c8003000e16f42d985a302fe01843ef806b062a0a1c407810c80d71f7c40c85bb0b66168c2ce86e5164609540ed81d703aa189c1fb90a507fa0e5423f885b0d0a0b7444d81f50191018600180071cee3de41348ecf006a06ac063404d8046011c24d804d0772200c5c3881b08fe409c427806100d31c9c0d682550bae1ad442d4061809a200c4109057104a03f424d8023000616f42d985bf000e0164106811b0006163c0bc84e110f601a2026c023000616cc2d1804d004a01e40038f211b4a1f5403682e110d23c2a026c5a30b66008c07e804d04d217e47c989ff089e0f9c7e1404d8b6603f424d80b31dda01347e183e70ced) (q (ReplayFast.packedGroup 6 0xa12046c11302a60254244848d001a04ac046836b00c6079c07c40cf819e0514101846c81f30254244848d001a04ac046836b00c6076c66480bd817a11b412a80d7800e03e40b840bd81e2033c3c3832103c60412031c06308b214aa04ac00d199206c404a8153017a02dc06b8614812b04ac0f389f3012a14ac382891a829343d46d5846c828f00a401340bd801a02f206ac3bb01a90506201809c805300a41a2412d805204b2025c029009504f6014855281f700a407d40db8052036a09cc029095104960148288824700a412b410b805213f2084c02920b1040e014858081fb00a447c40e98052057206ac0290b35032e0148568817700a40fd40ad80520f92053c02909cd028e0148290811f00a4188406580520bb2030c0290ded01360149046804f023c036804d0012009c7b1801d119e3d42013c04d0012023c0368037004e0c645c480651d6e01847b88401015901960268a5f00110186047806d009a0024183844711fa076c2218dfe804f00a40308f45009a0024047806d1dfe01947b78027052e3d42032c065017637fc230802301463dc40308f45011e01b409c85711d6d019605d8dff08c2008c0518f7102020d9c77f804d0012209442180a700ca42dc1df40bb9dfe0134004808f00da00dc2e740a7811e01b40308f45009a00247b7802703fe3d42051c029009a0024047806d09da028c0858f5081470134004808f057201b2047c1a31ea20134039c2ef00110186026800900e63d4400e8f6300c23adc18f8f7109da023c0a5407380c23adc18f8f71009a00240398f6302d60e9c7b7407380c210dc75b406180c23d4402680090072100415d4061805200747b1804d00c20022035c4af00d9013e48882f105f202140518655111a188c02c88730652261c10c8102801f09cc007404d8946025c7a840438086055201dc0290ac1006e014833c801300240928f5680130424004804f009a006c06a40099e7e00ec77c806b0012055c7a5406b807601ca027c04d090a3d6c32480090d823d2a026c123090a3d6c0148f590952013477c85af08fe004414183c101950136014804c8077013c7ab803b00d63d6a027c03b1eb602ec00e80e91e9500ee0278f57003a00ec7a5404f82ce013c07e8f4a80e701cc77c404f805212140278659014d04de17580350166118a053c029014e3d6a092c01d021300247a5406980520632004c02907760e5c0348f5701fa416424280091eb501a6014803b00d23d6a07ecef900d63d6c014815881d300a4322825680af00a418a403b80ae00ea06ac029044500ee01d8f5e814f3d6424284a8813f01b4017805080e700240d1806d0b0a053a035c00900222adc12f8df903b601ac5a1806c80d701ac15b40099e96027c0148f4b00123cfc1dd859b104e3d72004c0291df20024026c53b1eb100260148f4b001203f47ae40099df23d2c0398623001a26e400480a704aa09f4140804d0652011408440a79e960eec32185ab0e92235423f818f12e219bc0e1849501d101ce0148ef91bf20eec2cd8f5d014e1ca4039845f04aa1c4c4fa8f58813f2adc014804b1bf101ce0148df9014e0774302403b80763d6409280d51df100ee0148073007613f2039c01d07763d2a01dc01d1e9611fc1dd802905d244fc01d80a7072100ee01483150f8a0ba489f865900763be41c883fd00e6005487a809f0a5501ce01486dd003a3d2c0a380731e7d00ee2d6803b154d0496014831110ce0ba489f82c71fe61c5400e8f4b1eb20ee45158df9024611fc0928c7b1eba193449d412580520044163885904aa197c2eb81a91775048e01484a91eb1046e0188050821f10047ab410d8b4e16941a986ae8213169c1c283870b4a0abc3a186b30c6618b42b2844a82031b1431183ea81d30b3407440e5805222ca070c029150d027601487ea80f300a4163406d813a39540368e5b01c239640728079115a38cc2ec84ed063e398a072c09d1caa01b472d80e11cb2125c29e80e508fe38cc5d18abe81cb027472a80e11cb210040368e5b095a14f473183051c65027601480e11cb21004072809d0aa6397204ec0290202038472c8ab7000e027472b85471c66188c0848e61048a076c3504109805201b472d80e11cb206642bc816b09c611fc17f8e62813b040404e8ab7000e038472c838502bd039607080e51cb1027608081090b5616b404e41098052038472c80e50b5e056c00341018052370c070885d1cb103e681380eb80520c3a072c07900da101c72d40e1812e228a06cc02905d1031e0148686818b00a43da40b18052220a038c02900e1025e0148124811f00a414a40798052006472f807180061ed4003406d805201b400e81251cad01b600e8e5705de3962034c615092a1bca02bc02904cd0146014834280933d343698f50808f011c1178b64808f320c46c8b6480530064023804900521f542518059013601447568f3d06ea3952028c029008e0144024809b00b2128c02b8007107201a44bb81110a82395c2c28df680d301a4014804700920164251838700da150418d8f510a422dd47a7406d821e00d436284cf0c46397c079849107d609f444d40698052011c04d84a300920e1c7578eb7077614b45ba886b1d6a06d445f846480af00a4023805108c2012404d802309460e1c44980571d5e0b5c75b4057808e014423080230052) (ReplayFast.packedGroup 6 0x314789400d800a000c00e83890016001c06c80bf0c1a3a7c2aa8de680170314002c0190009002600981431b4a08344098d3305f606fc5b28c830c4601545c684390652046488f800b11c2144c2d3853319790016006800f000a00240d18016801f00140048401000a00240088eaf001e0f547a64011800a00440044017853e01b2007c00d003a003c021800500121314757801180c6119c6fb400f800a0024006801d0ca203dc75780391241003603980058032004400e800d00b201b4002850d003e036402b800f0ae2005a00fc00509c6004400c8413008624440488026800b00bc1fc8011001a34ec20d8535092a001400c801f0826429420e83fd003a036401a9085074200c407f806e805f0fe4008800d1a76106c29a801d0032007c2a183b1010a429420e83fd00b201b408c811d026a037406982f307e6032439a81ed03aa036404e808900f9009e17085eb004d005e2968eae801f37d40258f3c801b018c00885e5002e078c0f4802f07ee020401b800d0c9a12d45b380b5001e10cc073400f87f214044c28d7e801b0064008802f07f2140427b801703d2104c007800d00c6013c4c7888d1142122425380f30c8e1a443b480cd06ce07dc0604037927a00be0088019002e103c20683fd03b6104c0178647006b00dc013402f914221cc266847c802f003403185e50826075400b813100ce1d6c20680850caa2284439401780fe0de40414011800a00640088f41011a128c7a640118472001400c80111bf6018c759801710ae01dc02c807b00d9005e00280191d66011403b84a31e9a0164036803507ea02a45058a928023016400c809e800b00641c3802f00660014008830101d6036401d80170092031c2ac84850222009c57286490d82148475a4049881201b201dc0110faa010c04788b1000a0bc418082e1005e00cc063847f090a009c01d84f100c21c4c324808b04ee209c34286810b561b6416e82c08077025c7574005800a0e1c02484a31e7a00a4013803b1e8e26e40588f4280930d3c3248146805f004425180970faa0ef40184011800a128c04b8f3c800b00140b38011000a02542d6885700a200bc6fb804902363aba04ac051005e00140b380111e9e01240228eaf10ae148c6fb4051800a059c1fe83f7083a0044050809500a2215a04acaf102060252050c0050b5a215c1fe816700220fe427183f7083a02548408387081638041dd89b90c2e009a04ac40b1bed02261dd811680a302540024037820e010a017c02f000a014401b83870b5e04fa028c00500a2025442b40518076048415d402f800a0e1c3ce40058066001402c806d09460e1c028802f00c6045c41c80b10076009c6fe89b90241001602c806d09460014757807b806a0382002c839004e0e1c058803b000a3ae44dc8eb4800b01640368839006a0fd418b84250cda095423f80a100f6010c09b8005011101ee03680b1004e1184011838717a20eec03d8dfc81430164036800d113604dc02184cf01ea040204ac095001d010e050800901460284004825300863d52051c4671c05028604b84a31ea9014e0318052801f018c007409b800605e204ac84d008901ae00c82b280870eec02181411c05010e16a83bb083a107c0368813041a076c0f38f03080203f45d486351eda16cc317403780d6009a00bc42f0f6e252c27183fd013a023c1db9057023d004601b8b43002200dc04a8009168600346f180170806010c2db80fa812b00dc4a5851f07fa010e09e8efc806f001c04a81e700da076c0f282270012100401b853d04e20adc2a280431bf90256003806d012a002401b825f02a2009a04ac25f028d021e78a80031e99016e8a880ea808b006400184a300b6011404b8f4d000616bc01384850271011602d80030b5e009c2d68f611d6a021c0228f6c810f13c4053405b8946000c2d6859f00b6048c7a7405b8826128c00180310b3e0ee406c8125210a030c1c640458022444c0018011070e16b42d780270826011405880291ec101167578f4f1e9a12147fe82651cad00c60088eaf1eaa003c0228df703b607840f2803100b63cf4043840b0141021e17580310165016e008827301be016c4c180ae808b1b74007801103aa080404387910eb60114139883c810f075c0ea80b900220dbc0938a20801f004405581e7001e1d6a037c077003a3bda035c485017501260318df708160e1c230809b1eaa40d4008806b03b601bc02483f880df026c7aa806b03ca025469d808701a2073c09783b100de09e481d409580c6026c7aa806b03b60e1c81a80111bee102c230804989c6012414180a10026045a043cd3b023a04bc068406b870e075c0ea82e1014a16bc01384850e2a028c27190a5012a40d46fb808700d502961c38373206902363ea8f67012e00240468dfb03623acc08782a4811b03644178403051603a475982d300d9018e05e80a5012a0234095800d016e11b403181e303d20ca4165827d01c626344b7849280c702dc04a852b00c6104205ec0a501e202f41798623065102f607880a5192604ec19440a585f609aa04ac08d025600344bb842b012a219408c83f9214a34ec179840f0ada0dac149814904aa188c4db80cf03b6035a04ac42b12ee025408a81d711fa076c05e40958a1213fc4bb808d036204ac0068d330a2a0ffc14984d701e6052407382cb014a))) (q (ReplayFast.packedGroup 4 0x429c3638309083a31b40864013801a00140018007102636941908023041a0164007848508fe1f5c18382fd0462026c194812d0a7a3c8c1568f20801f003c06a80050006001c02c82ef1e49003e06a848309020eec00284b10356039406c8057013a006c24c877f0f8a40cc21e8075015a032c015816d1b3a00f2000c0050002003c00580d900063c4c03182751d3d003e1c380010c1a01c4002400180020014001800b1bcd0006000800f00160014001800705a63c12007c0050006002c08d8e9e8003000400680050316002c04340018016001400180011e3a017c0778f12800300140018de7000e000411c86dd02663c4c1c3801303de036c78b89b900523c62000c0050002017c03280d91712250c00b800f1cfa00546e340179f6a386400ac4ed0645003e006800500ca2e24000805f001e013417080151c360c8c029819c802b001406c905d0002003c11c903705d61254035809a800300340078005000638447cf8f13004a3e8406c804d00020b841758e7300a60052007c0050006003a009c1d503b2353c02381fc801b002c00640119906114c049400d80220bbc0064011800a000c00383890c1a007400280031bce0364020800d800a000c006800f801600ca006c00b001a00141c48003000e18340258de8801b007400680050006) (q (ReplayFast.packedGroup 3 0x14004801100d20e44293843d03563fcc3be8fe7073e1294016802b182e064c24a84bf0aa203b410b82870026008401f80e0802700340f98cd480230eec084800d00120eec0028003001f00cc0038f1f041a008c40981db080203f4457849c80130eec0858005001206ac241848108fe0eec07280d900ae027400d805b09321dfc09487c520660ff420e843d00ea0f7c12a802d005605b41fb80ed007e00f444d8ca680130014001800700b2002429e809b00ba003a004c00d00260014001800700b212147918009001a003c24280050006001c02c8f230c86004c4098da50642008c1068099025a294479088270022) (ReplayFast.packedGroup 1 0x12000400280030016068c0034009801a001400183bb0012003c00d80790776)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40640 : (runProg 6 (evenMask 217) (s40640,get4 s40640 0) p40640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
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
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h54 h57 h69 h74 h75 h85 h98 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u68 := (R u4 Z141 4)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s40640 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4848,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R u54 (R u34 Z1930 34) 54),Z5729,(R u54 (R u34 Z1930 34) 54),(R u54 (R u34 Z1930 34) 54)⟩,⟨(R u54 Z2737 54),Z6969,(R u54 Z2737 54),(R u54 Z2737 54)⟩⟩,⟨⟨Z333,Z3830,Z333,Z333⟩,⟨(R u74 Z1352 74),Z5116,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u34 Z2138 34),Z5870,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2995,Z7146,Z2995,Z2995⟩⟩,⟨⟨Z627,Z4101,Z627,Z627⟩,⟨(R u85 Z1509 85),Z5283,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2332,Z6322,Z2332,Z2332⟩,⟨Z3143,Z7499,Z3143,Z3143⟩⟩,⟨⟨(R Z930 u81 81),Z4577,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1657 96),Z5478,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2475 112),Z6594,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3359,Z7705,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3647,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u32 Z1219 32),Z4911,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1995,Z5757,Z1995,Z1995⟩,⟨(R u119 Z2823 119),Z7014,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u4 Z372 4),Z3861,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨(R u75 Z1396 75),Z5152,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R Z2214 u11 11),Z6060,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3035,Z7403,Z3035,Z3035⟩⟩,⟨⟨Z671,Z4224,Z671,Z671⟩,⟨(R u96 Z1547 96),Z5312,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2350 48),Z6366,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3181,Z7540,Z3181,Z3181⟩⟩,⟨⟨(R Z984 u81 81),Z4661,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5548,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2509 113),Z6626,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3437,Z7775,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z261,Z3704,Z261,Z261⟩,⟨(R (R Z1279 u9 9) u57 57),Z5010,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2038 48),Z5785,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2892 u118 118),Z7080,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3880,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1425 32),Z5213,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),Z6118,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3075,Z7437,Z3075,Z3075⟩⟩,⟨⟨(R Z749 u11 11),Z4349,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1580 32),Z5371,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z6408,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u119 Z3254 119),Z7581,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨Z1030,Z4733,Z1030,Z1030⟩,⟨(R u4 Z1828 4),Z5649,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2615 113),Z6887,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3493,Z7806,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z293,Z3771,Z293,Z293⟩,⟨(R Z1330 u10 10),Z5067,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2083,Z5836,Z2083,Z2083⟩,⟨Z2965,Z7105,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z558 75),Z3985,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨Z1466,Z5255,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z6162,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3108,Z7468,Z3108,Z3108⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4485,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1631 32),Z5405,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2430 112),Z6502,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3321,Z7612,Z3321,Z3321⟩⟩,⟨⟨(R u85 Z1122 85),Z4774,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1879,Z5701,Z1879,Z1879⟩,⟨Z2667,Z6945,Z2667,Z2667⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1188 85),Z4859,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u34 Z1942 34),Z5741,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u54 Z2744 54),Z6985,(R u54 Z2744 54),(R u54 Z2744 54)⟩⟩,⟨⟨Z346,Z3845,Z346,Z346⟩,⟨Z1362,Z5135,Z1362,Z1362⟩,⟨(R u74 Z2166 74),Z5946,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2999,Z7152,Z2999,Z2999⟩⟩,⟨⟨Z638,Z4152,Z638,Z638⟩,⟨Z1515,Z5290,Z1515,Z1515⟩,⟨Z2336,Z6338,Z2336,Z2336⟩,⟨(R Z3152 u117 117),Z7515,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R Z934 u81 81),Z4597,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5488,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2479 112),Z6599,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3378,Z7711,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3663,(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R u96 Z1235 96),Z4923,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2009 119),Z5762,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2833 119),Z7025,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z400 u68 68),Z3865,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1401,Z5178,Z1401,Z1401⟩,⟨(R u75 Z2224 75),Z6072,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3046,Z7409,Z3046,Z3046⟩⟩,⟨⟨(R Z697 u10 10),Z4236,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1557 96),Z5337,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2360 48),Z6372,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3207,Z7546,Z3207,Z3207⟩⟩,⟨⟨Z989,Z4685,Z989,Z989⟩,⟨Z1809,Z5576,Z1809,Z1809⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6642,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3447,Z7781,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3735,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨Z1293,Z5027,Z1293,Z1293⟩,⟨(R u48 Z2048 48),Z5805,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2928 113),Z7087,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3884,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5227,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),Z6128,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3081,Z7443,Z3081,Z3081⟩⟩,⟨⟨Z766,Z4385,Z766,Z766⟩,⟨(R u96 Z1600 96),Z5376,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2402 48),Z6420,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7587,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1039 u68 68),Z4746,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1850,Z5661,Z1850,Z1850⟩,⟨Z2645,Z6893,Z2645,Z2645⟩,⟨Z3500,Z7817,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3794,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u74 Z1336 74),Z5071,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5854,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7121,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4001,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨Z1482,Z5259,Z1482,Z1482⟩,⟨Z2307,Z6294,Z2307,Z2307⟩,⟨Z3115,Z7476,Z3115,Z3115⟩⟩,⟨⟨Z894,Z4529,Z894,Z894⟩,⟨(R u96 Z1645 96),Z5411,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),Z6512,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3325,Z7620,Z3325,Z3325⟩⟩,⟨⟨(R u85 Z1129 85),Z4780,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1891,Z5706,Z1891,Z1891⟩,⟨Z2673,Z6951,Z2673,Z2673⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3633,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1201,Z4871,Z1201,Z1201⟩,⟨(R (R Z1971 u98 98) u118 118),Z5745,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u54 Z2754 54),Z7001,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨(R Z350 u69 69),Z3852,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1378,Z5141,Z1378,Z1378⟩,⟨(R u74 Z2178 74),Z6042,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3018,Z7160,Z3018,Z3018⟩⟩,⟨⟨Z648,Z4172,Z648,Z648⟩,⟨(R u32 Z1523 32),Z5304,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2341,Z6346,Z2341,Z2341⟩,⟨(R Z3157 u117 117),Z7521,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4609,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5505,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2483 112),Z6603,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3385,Z7720,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3670,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1242 96),Z4932,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2017 119),Z5774,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7068,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u74 Z496 74),Z3870,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u75 Z1406 75),Z5186,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2229,Z6080,Z2229,Z2229⟩,⟨Z3050,Z7415,Z3050,Z3050⟩⟩,⟨⟨(R u74 Z714 74),Z4277,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1561 96),Z5359,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2364 48),Z6390,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3224,Z7554,Z3224,Z3224⟩⟩,⟨⟨(R u4 Z997 4),Z4701,(R u4 Z997 4),(R u4 Z997 4)⟩,⟨Z1814,Z5597,Z1814,Z1814⟩,⟨(R (R Z2574 u98 98) u118 118),Z6664,(R (R Z2574 u98 98) u118 118),(R (R Z2574 u98 98) u118 118)⟩,⟨Z3455,Z7794,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3760,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5058,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2064 112),Z5811,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2936 113),Z7093,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 Z544 75),Z3902,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1446 96),Z5233,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),Z6140,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3093,Z7458,Z3093,Z3093⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4433,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5381,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),Z6438,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7602,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4758,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5671,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6932,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3510,Z7830,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z308,Z3811,Z308,Z308⟩,⟨Z1340,Z5083,Z1340,Z1340⟩,⟨Z2115,Z5859,Z2115,Z2115⟩,⟨Z2985,Z7127,Z2985,Z2985⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4017,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u85 Z1497 85),Z5263,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2314,Z6306,Z2314,Z2314⟩,⟨Z3125,Z7487,Z3125,Z3125⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4549,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1649 96),Z5415,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z6530,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3331,Z7631,Z3331,Z3331⟩⟩,⟨⟨Z1154,Z4794,Z1154,Z1154⟩,⟨(R Z1896 u33 33),Z5713,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2677,Z6957,Z2677,Z2677⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3641,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1210 32),Z4902,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5750,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7007,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨Z356,Z3857,Z356,Z356⟩,⟨Z1388,Z5145,Z1388,Z1388⟩,⟨Z2200,Z6049,Z2200,Z2200⟩,⟨(R (R Z3025 u51 51) u57 57),Z7171,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4200,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5308,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2345,Z6351,Z2345,Z2345⟩,⟨(R u54 Z3166 54),Z7536,(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z968,Z4629,Z968,Z968⟩,⟨Z1770,Z5537,Z1770,Z1770⟩,⟨(R u49 Z2501 49),Z6620,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3397,Z7769,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3697,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1254,Z4947,Z1254,Z1254⟩,⟨(R u119 Z2023 119),Z5778,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u54 Z2853 54),Z7074,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R u74 Z500 74),Z3875,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1418 32),Z5198,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2233 75),Z6100,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3055,Z7421,Z3055,Z3055⟩⟩,⟨⟨Z739,Z4329,Z739,Z739⟩,⟨(R u32 Z1576 32),Z5365,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),Z6400,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3235 u55 55),Z7565,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z1016,Z4720,Z1016,Z1016⟩,⟨(R u34 Z1821 34),Z5624,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u113 Z2605 113),Z6704,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,Z7800,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z289,Z3764,Z289,Z289⟩,⟨Z1316,Z5062,Z1316,Z1316⟩,⟨(R u112 Z2071 112),Z5815,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2946,Z7099,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z548 75),Z3973,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1456 96),Z5247,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),Z6146,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3103,Z7462,Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4461,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z5394,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),Z6446,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3317,Z7606,Z3317,Z3317⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4768,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1871,Z5692,Z1871,Z1871⟩,⟨Z2660,Z6938,Z2660,Z2660⟩,⟨Z3539,Z7841,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3817,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u74 Z1347 74),Z5103,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2133 u73 73),Z5866,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2990,Z7142,Z2990,Z2990⟩⟩,⟨⟨Z620,Z4037,Z620,Z620⟩,⟨(R u85 Z1503 85),Z5267,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨Z2327,Z6317,Z2327,Z2327⟩,⟨(R Z3131 u57 57),Z7493,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z924,Z4564,Z924,Z924⟩,⟨(R u96 Z1653 96),Z5459,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2471 48),Z6576,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3339,Z7699,Z3339,Z3339⟩⟩,⟨⟨(R (R Z1172 u21 21) u55 55),Z4821,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5722,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u54 (R u49 Z2686 49) 54),Z6963,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3615,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u85 Z1185 85),Z4849,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u34 Z1931 34),Z5733,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u54 Z2738 54),Z6970,(R u54 Z2738 54),(R u54 Z2738 54)⟩⟩,⟨⟨Z336,Z3831,Z336,Z336⟩,⟨(R u74 Z1353 74),Z5122,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u34 Z2141 34),Z5871,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2996,Z7149,Z2996,Z2996⟩⟩,⟨⟨Z628,Z4124,Z628,Z628⟩,⟨(R u85 Z1510 85),Z5287,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2333,Z6324,Z2333,Z2333⟩,⟨Z3144,Z7500,Z3144,Z3144⟩⟩,⟨⟨(R Z931 u81 81),Z4581,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1658 96),Z5479,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2476 112),Z6596,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3372,Z7706,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3649,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u32 Z1221 32),Z4912,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1998 u55 55),Z5758,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 Z2830 119),Z7015,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z377,Z3862,Z377,Z377⟩,⟨Z1397,Z5163,Z1397,Z1397⟩,⟨Z2217,Z6066,Z2217,Z2217⟩,⟨Z3041,Z7404,Z3041,Z3041⟩⟩,⟨⟨Z680,Z4225,Z680,Z680⟩,⟨(R u96 Z1548 96),Z5318,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2351 48),Z6368,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3191,Z7543,Z3191,Z3191⟩⟩,⟨⟨(R Z985 u81 81),Z4665,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1796,Z5561,Z1796,Z1796⟩,⟨(R u113 Z2512 113),Z6628,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,Z7776,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z262,Z3706,Z262,Z262⟩,⟨(R (R Z1280 u9 9) u57 57),Z5012,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2039 48),Z5786,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2921 113),Z7082,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u74 Z505 74),Z3881,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1426 32),Z5217,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),Z6119,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3077,Z7438,Z3077,Z3077⟩⟩,⟨⟨(R u75 Z761 75),Z4353,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1581 32),Z5372,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z6414,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u119 Z3255 119),Z7582,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z1036 u68 68),Z4734,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u34 (R u4 Z1831 4) 34),Z5653,(R u34 (R u4 Z1831 4) 34),(R u34 (R u4 Z1831 4) 34)⟩,⟨(R u113 Z2616 113),Z6888,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,Z7807,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3773,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1331 u10 10),Z5068,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2084,Z5839,Z2084,Z2084⟩,⟨(R (R Z2967 u50 50) u57 57),Z7106,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3989,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1473,Z5256,Z1473,Z1473⟩,⟨Z2295,Z6164,Z2295,Z2295⟩,⟨Z3109,Z7471,Z3109,Z3109⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4493,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1642 32),Z5408,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),Z6504,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3322,Z7615,Z3322,Z3322⟩⟩,⟨⟨(R u85 Z1124 85),Z4776,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1880,Z5702,Z1880,Z1880⟩,⟨Z2670,Z6946,Z2670,Z2670⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3619,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4861,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R u54 (R u34 Z1943 34) 54),Z5742,(R u54 (R u34 Z1943 34) 54),(R u54 (R u34 Z1943 34) 54)⟩,⟨(R u54 Z2748 54),Z6986,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨(R Z347 u69 69),Z3847,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨Z2168,Z5951,Z2168,Z2168⟩,⟨Z3005,Z7155,Z3005,Z3005⟩⟩,⟨⟨(R Z643 u9 9),Z4153,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1520 32),Z5293,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,Z6340,Z2338,Z2338⟩,⟨(R Z3153 u117 117),Z7516,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z936,Z4601,Z936,Z936⟩,⟨(R u34 Z1723 34),Z5496,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2480 112),Z6600,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3380,Z7712,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3665,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R u96 Z1236 96),Z4926,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2013 119),Z5764,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7034,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z403,Z3866,Z403,Z403⟩,⟨(R u75 Z1402 75),Z5183,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u75 Z2225 75),Z6074,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3047,Z7410,Z3047,Z3047⟩⟩,⟨⟨(R u74 Z702 74),Z4240,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1558 96),Z5349,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2361 48),Z6374,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3208 u118 118),Z7549,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u4 Z992 4),Z4689,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1810,Z5581,Z1810,Z1810⟩,⟨(R u113 Z2550 113),Z6648,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3451,Z7784,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3756,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5053,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2050 48),Z5807,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2930 113),Z7088,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3885,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5230,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),Z6134,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3082,Z7453,Z3082,Z3082⟩⟩,⟨⟨(R u75 Z767 75),Z4389,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1601 96),Z5377,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2403 48),Z6422,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7597,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1040 u68 68),Z4751,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1852,Z5666,Z1852,Z1852⟩,⟨Z2646,Z6894,Z2646,Z2646⟩,⟨Z3503,Z7820,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z300,Z3799,Z300,Z300⟩,⟨Z1337,Z5072,Z1337,Z1337⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5855,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2978,Z7122,Z2978,Z2978⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4005,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨Z1485,Z5260,Z1485,Z1485⟩,⟨Z2311,Z6296,Z2311,Z2311⟩,⟨Z3119,Z7477,Z3119,Z3119⟩⟩,⟨⟨(R Z905 u50 50),Z4533,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1646 96),Z5412,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),Z6524,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3326,Z7621,Z3326,Z3326⟩⟩,⟨⟨Z1138,Z4781,Z1138,Z1138⟩,⟨(R Z1892 u33 33),Z5707,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2674,Z6952,Z2674,Z2674⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3635,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u32 Z1203 32),Z4874,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1972 u98 98),Z5746,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u54 (R Z2755 u50 50) 54),Z7002,(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨(R Z352 u69 69),Z3854,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1381 u11 11),Z5142,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2183 u98 98),Z6044,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7161,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z654,Z4173,Z654,Z654⟩,⟨(R u32 Z1530 32),Z5305,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨Z3158,Z7531,Z3158,Z3158⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4613,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5508,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2484 112),Z6604,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3388,Z7722,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3680,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1244 96),Z4933,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2019 119),Z5775,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7069,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u74 Z497 74),Z3871,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1408,Z5189,Z1408,Z1408⟩,⟨(R u75 Z2230 75),Z6092,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3051,Z7416,Z3051,Z3051⟩⟩,⟨⟨Z721,Z4285,Z721,Z721⟩,⟨(R u32 Z1573 32),Z5360,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),Z6392,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3232 u55 55),Z7555,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R u4 Z999 4),Z4705,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨Z1815,Z5603,Z1815,Z1815⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6668,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3456,Z7795,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z285,Z3761,Z285,Z285⟩,⟨(R (R Z1306 u73 73) u81 81),Z5059,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2065 112),Z5812,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2937 113),Z7094,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 Z545 75),Z3938,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1450 96),Z5236,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),Z6142,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3099,Z7459,Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4436,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z5388,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),Z6440,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7603,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4759,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5678,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6933,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3528,Z7831,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z309,Z3813,Z309,Z309⟩,⟨(R u74 Z1341 74),Z5092,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2121,Z5860,Z2121,Z2121⟩,⟨Z2987,Z7137,Z2987,Z2987⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4025,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u85 Z1500 85),Z5264,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2315,Z6308,Z2315,Z2315⟩,⟨(R Z3126 u57 57),Z7488,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z920,Z4553,Z920,Z920⟩,⟨(R u96 Z1650 96),Z5416,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2458 48),Z6532,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3333,Z7632,Z3333,Z3333⟩⟩,⟨⟨(R Z1169 u21 21),Z4796,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1897 u33 33),Z5714,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2678,Z6958,Z2678,Z2678⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3642,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1215 32),Z4904,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5751,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u119 Z2818 119),Z7008,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z357,Z3858,Z357,Z357⟩,⟨(R u75 Z1389 75),Z5146,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2203,Z6050,Z2203,Z2203⟩,⟨Z3028,Z7398,Z3028,Z3028⟩⟩,⟨⟨(R Z668 u69 69),Z4212,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1534 32),Z5309,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2346,Z6352,Z2346,Z2346⟩,⟨(R u54 Z3167 54),Z7537,(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z969,Z4633,Z969,Z969⟩,⟨(R (R Z1787 u3 3) u33 33),Z5540,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6622,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3399,Z7770,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z247,Z3699,Z247,Z247⟩,⟨Z1255,Z5001,Z1255,Z1255⟩,⟨Z2025,Z5779,Z2025,Z2025⟩,⟨(R Z2865 u55 55),Z7075,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u74 Z501 74),Z3877,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1419 32),Z5203,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2235 75),Z6110,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3056,Z7422,Z3056,Z3056⟩⟩,⟨⟨Z740,Z4333,Z740,Z740⟩,⟨(R u32 Z1577 32),Z5368,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),Z6405,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R Z3236 u55 55),Z7566,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1017,Z4721,Z1017,Z1017⟩,⟨(R u34 (R u4 Z1822 4) 34),Z5630,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6708,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3488,Z7801,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z290,Z3765,Z290,Z290⟩,⟨Z1325,Z5063,Z1325,Z1325⟩,⟨(R u112 Z2073 112),Z5816,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2958,Z7100,Z2958,Z2958⟩⟩,⟨⟨(R u75 Z555 75),Z3977,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1457 96),Z5248,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),Z6148,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3104,Z7465,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4477,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1624,Z5395,Z1624,Z1624⟩,⟨(R u48 Z2411 48),Z6448,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3318,Z7609,Z3318,Z3318⟩⟩,⟨⟨Z1095,Z4769,Z1095,Z1095⟩,⟨Z1873,Z5696,Z1873,Z1873⟩,⟨Z2664,Z6939,Z2664,Z2664⟩,⟨Z3540,Z7842,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3823,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1348,Z5104,Z1348,Z1348⟩,⟨(R Z2134 u73 73),Z5867,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z2992,Z7143,Z2992,Z2992⟩⟩,⟨⟨Z621,Z4041,Z621,Z621⟩,⟨(R u85 Z1506 85),Z5272,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2328,Z6318,Z2328,Z2328⟩,⟨Z3132,Z7494,Z3132,Z3132⟩⟩,⟨⟨Z925,Z4568,Z925,Z925⟩,⟨(R u96 Z1654 96),Z5464,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2472 112),Z6578,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3351,Z7702,Z3351,Z3351⟩⟩,⟨⟨(R (R Z1174 u21 21) u55 55),Z4828,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5723,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u54 (R u49 Z2687 49) 54),Z6964,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1186 85),Z4850,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u54 Z1934 54),Z5738,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u54 Z2742 54),Z6983,(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨Z343,Z3832,Z343,Z343⟩,⟨Z1355,Z5127,Z1355,Z1355⟩,⟨(R u34 Z2144 34),Z5872,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2997,Z7150,Z2997,Z2997⟩⟩,⟨⟨Z633,Z4129,Z633,Z633⟩,⟨Z1511,Z5288,Z1511,Z1511⟩,⟨Z2334,Z6326,Z2334,Z2334⟩,⟨Z3147,Z7513,Z3147,Z3147⟩⟩,⟨⟨(R Z932 u81 81),Z4585,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5480,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2477 112),Z6597,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3373,Z7709,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3651,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u96 Z1229 96),Z4916,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2002 u55 55),Z5759,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 Z2831 119),Z7016,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z382,Z3863,Z382,Z382⟩,⟨(R u75 Z1398 75),Z5167,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2218,Z6070,Z2218,Z2218⟩,⟨Z3044,Z7405,Z3044,Z3044⟩⟩,⟨⟨(R Z694 u10 10),Z4229,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1549 96),Z5330,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2352 48),Z6369,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3205 u118 118),Z7544,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z986 u81 81),Z4669,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1798,Z5573,Z1798,Z1798⟩,⟨(R u113 Z2513 113),Z6630,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3445,Z7779,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z263,Z3721,Z263,Z263⟩,⟨Z1281,Z5016,Z1281,Z1281⟩,⟨(R u48 Z2041 48),Z5787,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2924 113),Z7084,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3882,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5224,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z6120,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3078,Z7441,Z3078,Z3078⟩⟩,⟨⟨(R u75 Z762 75),Z4361,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1582 32),Z5373,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2390 112),Z6416,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3260,Z7585,Z3260,Z3260⟩⟩,⟨⟨Z1037,Z4740,Z1037,Z1037⟩,⟨(R u34 (R u4 Z1833 4) 34),Z5658,(R u34 (R u4 Z1833 4) 34),(R u34 (R u4 Z1833 4) 34)⟩,⟨(R u113 Z2617 113),Z6890,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,Z7815,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3774,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1333 u10 10),Z5069,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5841,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7119,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3993,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨Z1476,Z5257,Z1476,Z1476⟩,⟨Z2301,Z6166,Z2301,Z2301⟩,⟨Z3113,Z7472,Z3113,Z3113⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4512,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1643 96),Z5409,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),Z6506,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3323,Z7616,Z3323,Z3323⟩⟩,⟨⟨(R u85 Z1126 85),Z4778,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1881,Z5704,Z1881,Z1881⟩,⟨Z2671,Z6948,Z2671,Z2671⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3620,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4862,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1954,Z5743,Z1954,Z1954⟩,⟨(R u54 Z2749 54),Z6989,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨(R Z348 u69 69),Z3848,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1371,Z5138,Z1371,Z1371⟩,⟨(R u74 Z2169 74),Z6030,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3006,Z7156,Z3006,Z3006⟩⟩,⟨⟨(R Z644 u9 9),Z4161,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1521 32),Z5298,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2339,Z6342,Z2339,Z2339⟩,⟨(R Z3155 u117 117),Z7519,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z941,Z4604,Z941,Z941⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5499,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2481 112),Z6601,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3382,Z7716,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3666,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u96 Z1238 96),Z4927,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u119 Z2015 119),Z5765,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7035,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R Z404 u68 68),Z3868,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u75 Z1403 75),Z5184,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2226,Z6076,Z2226,Z2226⟩,⟨Z3048,Z7412,Z3048,Z3048⟩⟩,⟨⟨(R u74 Z703 74),Z4248,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1559 96),Z5350,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2362 48),Z6376,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3210 u118 118),Z7550,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z993,Z4693,Z993,Z993⟩,⟨Z1812,Z5583,Z1812,Z1812⟩,⟨(R u113 Z2552 113),Z6650,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3452,Z7785,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3758,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1302 u81 81),Z5056,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2058 112),Z5809,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2933 113),Z7089,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3886,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5231,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),Z6136,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3086,Z7454,Z3086,Z3086⟩⟩,⟨⟨Z774,Z4401,Z774,Z774⟩,⟨(R u96 Z1602 96),Z5379,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2404 48),Z6424,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7598,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1041 u68 68),Z4752,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R Z1865 u98 98),Z5668,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2647,Z6895,Z2647,Z2647⟩,⟨Z3505,Z7821,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z302,Z3800,Z302,Z302⟩,⟨Z1338,Z5077,Z1338,Z1338⟩,⟨Z2110,Z5856,Z2110,Z2110⟩,⟨Z2979,Z7125,Z2979,Z2979⟩⟩,⟨⟨Z565,Z4009,Z565,Z565⟩,⟨(R Z1487 u21 21),Z5261,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨Z2312,Z6298,Z2312,Z2312⟩,⟨Z3120,Z7478,Z3120,Z3120⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4536,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1647 96),Z5413,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z6526,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3327,Z7622,Z3327,Z3327⟩⟩,⟨⟨(R Z1147 u118 118),Z4782,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1893 u33 33),Z5711,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2675,Z6953,Z2675,Z2675⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u32 Z1206 32),Z4878,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z1973 u98 98) u118 118),Z5747,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7003,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩⟩,⟨⟨Z353,Z3855,Z353,Z353⟩,⟨Z1382,Z5143,Z1382,Z1382⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R (R Z3021 u51 51) u57 57),Z7162,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z660,Z4181,Z660,Z660⟩,⟨(R u32 Z1531 32),Z5306,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2343,Z6349,Z2343,Z2343⟩,⟨(R u54 Z3163 54),Z7532,(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4617,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5526,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2485 112),Z6608,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3394,Z7731,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3684,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1245 96),Z4934,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2020 119),Z5776,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2840,Z7071,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z498 74),Z3872,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1413,Z5191,Z1413,Z1413⟩,⟨(R u75 Z2231 75),Z6094,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3052,Z7417,Z3052,Z3052⟩⟩,⟨⟨Z724,Z4293,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5362,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2376 112),Z6396,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3233 u55 55),Z7556,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u4 Z1005 4),Z4709,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨Z1817,Z5618,Z1817,Z1817⟩,⟨(R u113 Z2603 113),Z6670,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3460,Z7796,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z287,Z3762,Z287,Z287⟩,⟨Z1307,Z5060,Z1307,Z1307⟩,⟨(R u112 Z2067 112),Z5813,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2939 113),Z7096,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 Z546 75),Z3942,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1451 96),Z5240,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),Z6143,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3100,Z7460,Z3100,Z3100⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4445,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5389,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z6442,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7604,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4760,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1869 u68 68),Z5679,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6935,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3536,Z7832,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z310,Z3814,Z310,Z310⟩,⟨Z1342,Z5093,Z1342,Z1342⟩,⟨Z2130,Z5863,Z2130,Z2130⟩,⟨Z2988,Z7138,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z607 74),Z4029,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u85 Z1501 85),Z5265,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2319,Z6314,Z2319,Z2319⟩,⟨(R Z3127 u57 57),Z7490,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z921,Z4556,Z921,Z921⟩,⟨(R u96 Z1651 96),Z5417,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2461 48),Z6572,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3335,Z7697,Z3335,Z3335⟩⟩,⟨⟨(R (R Z1170 u21 21) u55 55),Z4803,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1899,Z5716,Z1899,Z1899⟩,⟨Z2679,Z6960,Z2679,Z2679⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1216 32),Z4905,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R u119 Z2821 119),Z7010,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u4 Z359 4),Z3859,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1390,Z5147,Z1390,Z1390⟩,⟨Z2206,Z6051,Z2206,Z2206⟩,⟨Z3031,Z7400,Z3031,Z3031⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4216,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5310,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2347,Z6358,Z2347,Z2347⟩,⟨(R u54 Z3175 54),Z7538,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z972,Z4641,Z972,Z972⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5541,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2506 113),Z6623,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3433,Z7773,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z250,Z3701,Z250,Z250⟩,⟨(R Z1275 u9 9),Z5003,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u48 Z2032 48),Z5780,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2872 119),Z7076,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u74 Z502 74),Z3878,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1420 32),Z5205,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2236,Z6112,Z2236,Z2236⟩,⟨Z3060,Z7435,Z3060,Z3060⟩⟩,⟨⟨(R Z747 u11 11),Z4337,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1578 32),Z5369,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),Z6406,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u119 Z3248 119),Z7579,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1019,Z4729,Z1019,Z1019⟩,⟨Z1824,Z5643,Z1824,Z1824⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6712,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,⟨Z3489,Z7802,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z291,Z3767,Z291,Z291⟩,⟨(R Z1328 u10 10),Z5065,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2074 112),Z5832,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2959,Z7101,Z2959,Z2959⟩⟩,⟨⟨(R u75 Z556 75),Z3981,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1458 96),Z5253,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),Z6158,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3105,Z7466,Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4480,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1627 32),Z5403,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2428 112),Z6498,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3319,Z7610,Z3319,Z3319⟩⟩,⟨⟨(R u54 Z1114 54),Z4770,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1874,Z5699,Z1874,Z1874⟩,⟨Z2665,Z6940,Z2665,Z2665⟩,⟨Z3542,Z7852,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3828,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u74 Z1349 74),Z5105,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R Z2135 u73 73),Z5868,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z2993,Z7144,Z2993,Z2993⟩⟩,⟨⟨Z622,Z4045,Z622,Z622⟩,⟨(R u85 Z1507 85),Z5274,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2329,Z6319,Z2329,Z2329⟩,⟨Z3135,Z7495,Z3135,Z3135⟩⟩,⟨⟨Z927,Z4572,Z927,Z927⟩,⟨(R u96 Z1655 96),Z5476,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2473 112),Z6580,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3352,Z7703,Z3352,Z3352⟩⟩,⟨⟨(R u85 Z1175 85),Z4836,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1924,Z5724,Z1924,Z1924⟩,⟨(R u49 Z2698 49),Z6965,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3617,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4854,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R u54 (R u34 Z1936 34) 54),Z5740,(R u54 (R u34 Z1936 34) 54),(R u54 (R u34 Z1936 34) 54)⟩,⟨(R u54 Z2743 54),Z6984,(R u54 Z2743 54),(R u54 Z2743 54)⟩⟩,⟨⟨Z345,Z3842,Z345,Z345⟩,⟨Z1360,Z5133,Z1360,Z1360⟩,⟨Z2165,Z5895,Z2165,Z2165⟩,⟨Z2998,Z7151,Z2998,Z2998⟩⟩,⟨⟨Z634,Z4148,Z634,Z634⟩,⟨(R u85 Z1512 85),Z5289,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2335,Z6328,Z2335,Z2335⟩,⟨Z3150,Z7514,Z3150,Z3150⟩⟩,⟨⟨(R Z933 u81 81),Z4589,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5485,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2478 112),Z6598,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3375,Z7710,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3661,(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R u96 Z1232 96),Z4921,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2006 119),Z5760,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2832 119),Z7021,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z395,Z3864,Z395,Z395⟩,⟨(R u75 Z1400 75),Z5173,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u75 Z2219 75),Z6071,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3045,Z7408,Z3045,Z3045⟩⟩,⟨⟨Z695,Z4233,Z695,Z695⟩,⟨(R u96 Z1556 96),Z5336,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2359 48),Z6370,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3206 u118 118),Z7545,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z988 u81 81),Z4673,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1808,Z5574,Z1808,Z1808⟩,⟨(R u113 Z2518 113),Z6632,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3446,Z7780,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z267,Z3724,Z267,Z267⟩,⟨Z1287,Z5024,Z1287,Z1287⟩,⟨(R u48 Z2044 48),Z5788,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2927 113),Z7086,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3883,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5225,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),Z6126,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3080,Z7442,Z3080,Z3080⟩⟩,⟨⟨Z765,Z4365,Z765,Z765⟩,⟨(R u96 Z1599 96),Z5374,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2401,Z6418,Z2401,Z2401⟩,⟨Z3264,Z7586,Z3264,Z3264⟩⟩,⟨⟨(R Z1038 u68 68),Z4743,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u34 (R u4 Z1834 4) 34),Z5660,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨Z2628,Z6892,Z2628,Z2628⟩,⟨Z3498,Z7816,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3793,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1335,Z5070,Z1335,Z1335⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5849,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7120,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3997,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1479,Z5258,Z1479,Z1479⟩,⟨Z2305,Z6168,Z2305,Z2305⟩,⟨Z3114,Z7473,Z3114,Z3114⟩⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨(R u96 Z1644 96),Z5410,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),Z6508,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3324,Z7617,Z3324,Z3324⟩⟩,⟨⟨(R u85 Z1127 85),Z4779,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1887,Z5705,Z1887,Z1887⟩,⟨Z2672,Z6950,Z2672,Z2672⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u119 Z1193 119),Z4865,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1959,Z5744,Z1959,Z1959⟩,⟨(R u54 Z2750 54),Z6990,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨(R Z349 u69 69),Z3849,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1375,Z5140,Z1375,Z1375⟩,⟨(R u74 Z2172 74),Z6032,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3009,Z7157,Z3009,Z3009⟩⟩,⟨⟨Z647,Z4169,Z647,Z647⟩,⟨(R u32 Z1522 32),Z5303,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,Z6344,Z2340,Z2340⟩,⟨(R Z3156 u117 117),Z7520,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z958 u51 51),Z4605,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5501,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2482 112),Z6602,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3384,Z7717,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3668,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1241 96),Z4929,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z5766,Z2016,Z2016⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7036,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z405 u68 68),Z3869,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u75 Z1405 75),Z5185,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2228 75),Z6078,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3049,Z7414,Z3049,Z3049⟩⟩,⟨⟨(R u74 Z704 74),Z4276,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1560 96),Z5353,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2363 48),Z6380,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3211,Z7551,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z995 4),Z4697,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1813,Z5585,Z1813,Z1813⟩,⟨(R u113 Z2557 113),Z6652,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,Z7786,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z271,Z3759,Z271,Z271⟩,⟨(R (R Z1304 u73 73) u81 81),Z5057,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2061 112),Z5810,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2934 113),Z7092,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u75 Z543 75),Z3894,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1445 96),Z5232,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),Z6138,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3087,Z7455,Z3087,Z3087⟩⟩,⟨⟨Z777,Z4413,Z777,Z777⟩,⟨(R u96 Z1603 96),Z5380,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2405 48),Z6428,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7599,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u85 Z1070 85),Z4757,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5669,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2648,Z6898,Z2648,Z2648⟩,⟨Z3506,Z7822,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z303,Z3810,Z303,Z303⟩,⟨(R u74 Z1339 74),Z5078,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2112,Z5857,Z2112,Z2112⟩,⟨Z2984,Z7126,Z2984,Z2984⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4013,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R Z1490 u21 21),Z5262,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2313,Z6300,Z2313,Z2313⟩,⟨Z3121,Z7486,Z3121,Z3121⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4545,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z5414,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),Z6528,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3328,Z7630,Z3328,Z3328⟩⟩,⟨⟨Z1148,Z4789,Z1148,Z1148⟩,⟨(R Z1894 u33 33),Z5712,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2676,Z6956,Z2676,Z2676⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u32 Z1209 32),Z4900,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1974 u118 118),Z5748,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7006,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨(R u4 Z354 4),Z3856,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R Z1383 u11 11),Z5144,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2191,Z6048,Z2191,Z2191⟩,⟨(R (R Z3023 u51 51) u57 57),Z7170,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4197,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1532 32),Z5307,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,Z6350,Z2344,Z2344⟩,⟨Z3165,Z7533,Z3165,Z3165⟩⟩,⟨⟨Z967,Z4620,Z967,Z967⟩,⟨Z1765,Z5529,Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z6618,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3395,Z7732,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3686,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1247 96),Z4935,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2022 119),Z5777,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u54 Z2852 54),Z7073,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u74 Z499 74),Z3874,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1414 32),Z5197,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2232,Z6096,Z2232,Z2232⟩,⟨Z3054,Z7420,Z3054,Z3054⟩⟩,⟨⟨Z738,Z4301,Z738,Z738⟩,⟨(R u32 Z1575 32),Z5363,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),Z6398,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3234,Z7564,Z3234,Z3234⟩⟩,⟨⟨Z1011,Z4713,Z1011,Z1011⟩,⟨Z1818,Z5623,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z6672,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3462,Z7797,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z288,Z3763,Z288,Z288⟩,⟨Z1312,Z5061,Z1312,Z1312⟩,⟨(R u112 Z2070 112),Z5814,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2942,Z7098,Z2942,Z2942⟩⟩,⟨⟨(R u75 Z547 75),Z3954,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1452 96),Z5242,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),Z6144,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3101,Z7461,Z3101,Z3101⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4449,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z5393,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),Z6444,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7605,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4763,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5684,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6937,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3538,Z7840,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z320,Z3816,Z320,Z320⟩,⟨(R u74 Z1343 74),Z5097,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2131 u73 73),Z5864,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2989,Z7139,Z2989,Z2989⟩⟩,⟨⟨Z618,Z4033,Z618,Z618⟩,⟨Z1502,Z5266,Z1502,Z1502⟩,⟨Z2326,Z6316,Z2326,Z2326⟩,⟨(R Z3130 u57 57),Z7492,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z922,Z4561,Z922,Z922⟩,⟨(R u96 Z1652 96),Z5453,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z6574,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3337,Z7698,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1171 u21 21) u55 55),Z4804,(R (R Z1171 u21 21) u55 55),(R (R Z1171 u21 21) u55 55)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5720,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2680,Z6962,Z2680,Z2680⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3645,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1218 32),Z4910,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1990,Z5753,Z1990,Z1990⟩,⟨(R u119 Z2822 119),Z7013,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u4 Z360 4),Z3860,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨(R u75 Z1394 75),Z5148,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2211 u11 11),Z6058,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3032,Z7402,Z3032,Z3032⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4221,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5311,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2349 48),Z6360,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u54 Z3176 54),Z7539,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R Z983 u81 81),Z4653,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5547,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2508 113),Z6624,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,Z7774,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z251,Z3703,Z251,Z251⟩,⟨(R (R Z1278 u9 9) u57 57),Z5007,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u48 Z2035 48),Z5784,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2873 119),Z7079,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u74 Z503 74),Z3879,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1424 32),Z5211,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),Z6114,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3061,Z7436,Z3061,Z3061⟩⟩,⟨⟨Z748,Z4341,Z748,Z748⟩,⟨(R u32 Z1579 32),Z5370,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),Z6407,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u119 Z3252 119),Z7580,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z1028,Z4732,Z1028,Z1028⟩,⟨Z1826,Z5645,Z1826,Z1826⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6886,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3491,Z7805,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z292,Z3769,Z292,Z292⟩,⟨Z1329,Z5066,Z1329,Z1329⟩,⟨(R u112 Z2076 112),Z5834,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2962,Z7104,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z557 75),Z3984,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1463,Z5254,Z1463,Z1463⟩,⟨(R u112 Z2285 112),Z6160,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3107,Z7467,Z3107,Z3107⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4481,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),Z5404,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2429 112),Z6500,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3320,Z7611,Z3320,Z3320⟩⟩,⟨⟨(R Z1116 u21 21),Z4773,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1875,Z5700,Z1875,Z1875⟩,⟨Z2666,Z6944,Z2666,Z2666⟩,Z3553⟩⟩,⟨⟨⟨Z332,Z3829,Z332,Z332⟩,⟨(R u74 Z1350 74),Z5110,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2136,Z5869,Z2136,Z2136⟩,⟨Z2994,Z7145,Z2994,Z2994⟩⟩,⟨⟨Z626,Z4085,Z626,Z626⟩,⟨Z1508,Z5280,Z1508,Z1508⟩,⟨Z2330,Z6320,Z2330,Z2330⟩,⟨Z3141,Z7498,Z3141,Z3141⟩⟩,⟨⟨Z929,Z4573,Z929,Z929⟩,⟨(R u96 Z1656 96),Z5477,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2474 112),Z6592,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3357,Z7704,Z3357,Z3357⟩⟩,⟨⟨(R u85 Z1177 85),Z4839,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1928,Z5727,Z1928,Z1928⟩,⟨(R u54 Z2736 54),Z6968,(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40640 ok40640)
