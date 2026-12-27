import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29522 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144003925214478352) (lf 57349) (lf 57349)) (node (lf 828759099802157192) (lf 9371765743541136310324) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 131405532717255) (lf 90169349029900) (lf 131405532717255) (lf 131405532717255)) (node (lf 1684415537923153974) (lf 135256305745958) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 5033385995) (lf 1135001675037114412) (lf 5033385995) (lf 5033385995)) (node (lf 16443154597) (lf 1157560353560641548) (lf 16443154597) (lf 16443154597)) (node (lf 103367511432038939215052822) (lf 78068681326606) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1056881)) (node (node (lf 3422740499) (lf 1144031964036055126) (lf 3422740499) (lf 3422740499)) (node (lf 4094009373) (lf 16375881766) (lf 4094009373) (lf 4094009373)) (node (lf 122060489244874) (lf 1071939182068645910) (lf 122060489244874) (lf 122060489244874)) (lf 3457321)) (node (node (lf 85232590831888008332066826) (lf 7527109337371195686940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1459212463857270788) (lf 1107960283042889736) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16174882985) (lf 130850071887898) (lf 16174882985) (lf 16174882985)) (lf 3375457))) (node (node (node (lf 873787397950750852) (lf 1080953530968047640) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1433647) (lf 9372080996614564446262) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 76974001537036) (lf 5436465229) (lf 5436465229)) (node (lf 1144050111280234678) (lf 1108000964973576242) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 112710479093899) (lf 927840490224205876) (lf 112710479093899) (lf 112710479093899)) (node (lf 135252279746710) (lf 1157533965952270358) (lf 135252279746710) (lf 135252279746710)) (node (lf 135804653068439) (lf 8781541969884674048014) (lf 135804653068439) (lf 135804653068439)) (lf 3449251)) (node (node (lf 810733705035399300) (lf 8043492064049366286352) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 8523341879) (lf 134154512769106) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 945838393307840534) (lf 16980353237) (lf 16980353237)) (lf 3326259)) (node (node (lf 17044242358287) (lf 8043555122140730982430) (lf 17044242358287) (lf 17044242358287)) (node (lf 114912455614601) (lf 134149545705480) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 16375906354) (lf 1957999) (lf 1957999)) (lf 3482023))) (node (node (node (lf 2617368583) (lf 1116982328255512604) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 9372026963314640552008) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 1099009160358248460) (lf 16174948553) (lf 16174948553)) (node (lf 1702429936701104218) (lf 1099009164250562630) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 43433863553039) (lf 900822190994817082) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622839) (lf 141301337702426) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 134149949046798) (lf 8120901705) (lf 8120901705)) (lf 3457297)) (node (node (lf 87421443301523) (lf 8043483061248158040088) (lf 87421443301523) (lf 87421443301523)) (node (lf 466993) (lf 7748263089678137262088) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 3355754522) (lf 14967070935) (lf 14967070935)) (lf 3195205)) (node (node (lf 8191210140627843072142) (lf 8855419026968287068190) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 927853687049044106) (lf 909801899707416584) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 139654017433774) (lf 1108000968060878930) (lf 139654017433774) (lf 139654017433774)) (lf 3244411))) (node (node (node (lf 110512261177481) (lf 783718705078321192) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686381) (lf 1157555955245629448) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 891790796242763790) (lf 1744981) (lf 1744981)) (node (lf 69827243728991) (lf 9076870056433054236754) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 927837191354310794) (lf 981896879892283468) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8254873627) (lf 111061681578058) (lf 8254873627) (lf 8254873627)) (node (lf 51133398212635) (lf 945846091768283158) (lf 51133398212635) (lf 51133398212635)) (lf 3391773)) (node (node (lf 84628054252200188107210760) (lf 6862900449926877265948) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 2105521) (lf 738672811387830280) (lf 2105521) (lf 2105521)) (node (lf 2105567) (lf 945864778902454298) (lf 2105567) (lf 2105567)) (lf 3457357)) (node (node (lf 810740302977712260) (lf 7600896323561772761134) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535523139655) (lf 1098956383799328780) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576213) (lf 1071965570347876390) (lf 139104664576213) (lf 139104664576213)) (lf 3539327)))) (node (node (node (node (lf 155655) (lf 774708756306296856) (lf 155655) (lf 155655)) (node (lf 163830319906826) (lf 8043618185729653817398) (lf 163830319906826) (lf 163830319906826)) (node (lf 131405532717199) (lf 945846091097194508) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905775538391) (lf 945864778902454322) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 13624270987) (lf 900815593925050414) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796951) (lf 88520215707662) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 1071934784022036494) (lf 119311441748119) (lf 119311441748119)) (lf 2105585)) (node (node (lf 5570453523) (lf 1144034163059310682) (lf 5570453523) (lf 5570453523)) (node (lf 12685058221) (lf 141303216980018) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 7748524306153106620438) (lf 8389369947) (lf 8389369947)) (lf 3195179)) (node (node (lf 1286173) (lf 9297996768450533867548) (lf 1286173) (lf 1286173)) (node (lf 1468220762355195910) (lf 891802895300214792) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16107765928) (lf 11006263334) (lf 16107765928) (lf 16107765928)) (lf 3490145))) (node (node (node (lf 106501) (lf 774708756574732316) (lf 106501) (lf 106501)) (node (lf 7449468967) (lf 9298077849736501100602) (lf 7449468967) (lf 7449468967)) (node (lf 7583965261) (lf 1107962482066341900) (lf 7583965261) (lf 7583965261)) (node (lf 1693423836756377656) (lf 130850071887922) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 112711552868493) (lf 837769597188259894) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655849) (lf 134151224344598) (lf 3825655849) (lf 3825655849)) (node (lf 9076798002144061571222) (lf 8781559984283183562766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 954862087519223940) (lf 7527109330774125920272) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12819325111) (lf 1157560360137310318) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 1108019658819026966) (lf 16980353181) (lf 16980353181)) (lf 3359031)) (node (node (lf 52231030431771) (lf 8043591150937750011934) (lf 52231030431771) (lf 52231030431771)) (node (lf 14564270217) (lf 945830694041829384) (lf 14564270217) (lf 14564270217)) (node (lf 69826438094895) (lf 945864784405479494) (lf 69826438094895) (lf 69826438094895)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 783715955963707422) (lf 4765048839) (lf 4765048839)) (node (lf 7583703087) (lf 9372026971011221946454) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 738672811790483470) (lf 50033618231379) (lf 50033618231379)) (node (lf 1702429936633724986) (lf 1107994368172539974) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 81605370651179753903570950) (lf 963872585778118714) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416524441) (lf 135250735710234) (lf 12416524441) (lf 12416524441)) (node (lf 14564384969) (lf 82466727739414) (lf 14564384969) (lf 14564384969)) (lf 3277079)) (node (node (lf 118208171548823) (lf 6862972505321892069400) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564857) (lf 5534662808028219293704) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 130849265991706) (lf 14967038159) (lf 14967038159)) (lf 3211591)) (node (node (lf 270361) (lf 9372026940224896368670) (lf 270361) (lf 270361)) (node (lf 5167996941) (lf 945830696726446088) (lf 5167996941) (lf 5167996941)) (node (lf 1657395039200477232) (lf 130852890558574) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3375485))) (node (node (node (lf 900812294115631236) (lf 900812295390167080) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 32439284441139) (lf 725157614727577612) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832804051) (lf 134149948260366) (lf 14832804051) (lf 14832804051)) (node (lf 140204310388959) (lf 1108016358405095534) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 44531361898505) (lf 963883580894396494) (lf 44531361898505) (lf 44531361898505)) (node (lf 12752224443) (lf 130852890878062) (lf 12752224443) (lf 12752224443)) (node (lf 67626072694859) (lf 90170020806678) (lf 67626072694859) (lf 67626072694859)) (lf 3359007)) (node (node (lf 14563877001) (lf 9150296715071022415900) (lf 14563877001) (lf 14563877001)) (node (lf 1663171) (lf 7453160220494521352200) (lf 1663171) (lf 1663171)) (node (lf 2105565) (lf 108859839004698) (lf 2105565) (lf 2105565)) (lf 3227987)) (node (node (lf 1324087980348211239) (lf 8855274920576303972398) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 61028197556239) (lf 675616912469835788) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664330421) (lf 945866977925742630) (lf 139104664330421) (lf 139104664330421)) (lf 756694357259911184)))) (node (node (node (node (lf 1204357) (lf 810737553325326360) (lf 1204357) (lf 1204357)) (node (lf 4094009357) (lf 7527172402059630149686) (lf 4094009357) (lf 4094009357)) (node (lf 131406606491791) (lf 90169349718028) (lf 131406606491791) (lf 131406606491791)) (node (lf 140204310421719) (lf 108859839004722) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 42333143965709) (lf 981880387217866798) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258007) (lf 141296773939214) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976631495) (lf 891790796242960398) (lf 122609976631495) (lf 122609976631495)) (lf 3219847)) (node (node (lf 10537345171) (lf 1135043456478969976) (lf 10537345171) (lf 10537345171)) (node (lf 16980091053) (lf 10805526578) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 7748542320551616135190) (lf 8389369933) (lf 8389369933)) (lf 3326251)) (node (node (lf 10478164998020239958042) (lf 8855419025868775440412) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 113263121064130) (lf 134151425556488) (lf 113263121064130) (lf 113263121064130)) (node (lf 16980517037) (lf 130852890460198) (lf 16980517037) (lf 16980517037)) (lf 3244399))) (node (node (node (lf 1155205) (lf 878304192388087836) (lf 1155205) (lf 1155205)) (node (lf 91277957943850287122137102) (lf 8043735281518988918842) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7583965201) (lf 9076689873965052117004) (lf 7583965201) (lf 7583965201)) (node (lf 16712130745) (lf 7748542346939895201862) (lf 16712130745) (lf 16712130745))) (node (node (lf 7526974222789667537028) (lf 927848737836482614) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3825639449) (lf 11007172634) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 8781596013080202592270) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 30238650343447) (lf 9297996761853464100880) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819292319) (lf 141303753949302) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 11006263322) (lf 8523604059) (lf 8523604059)) (lf 3375425)) (node (node (lf 86441664369572614550765582) (lf 8043618172535514284062) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1486237360290627659) (lf 74774978379784) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140203907735759) (lf 108862658003014) (lf 140203907735759) (lf 140203907735759)) (lf 3375481))) (node (node (node (lf 40134926016521) (lf 878304192522305566) (lf 40134926016521) (lf 40134926016521)) (node (lf 7583703081) (lf 10805583898) (lf 7583703081) (lf 7583703081)) (node (lf 120410953392339) (lf 7453160223793056235534) (lf 120410953392339) (lf 120410953392339)) (node (lf 14020102025499227422780) (lf 945866980610162762) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 96217938927759) (lf 1116994973108994106) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124059) (lf 11006165025) (lf 4094124059) (lf 4094124059)) (node (lf 16711885013) (lf 1071939182068449302) (lf 16711885013) (lf 16711885013)) (lf 3424537)) (node (node (lf 819742003801809042) (lf 7527109335172172431384) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1548473) (lf 639585917232857096) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 108856349179930) (lf 14966972575) (lf 14966972575)) (lf 3342663)) (node (node (lf 1319065) (lf 8043618180232095678508) (lf 1319065) (lf 1319065)) (node (lf 114912724082829) (lf 134149546393608) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194289) (lf 108856349179942) (lf 16175194289) (lf 16175194289)) (lf 3473789))) (node (node (node (lf 1006739467) (lf 981877088682983464) (lf 1006739467) (lf 1006739467)) (node (lf 1378133375436873746) (lf 90170759151628) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1098999269854716114) (lf 90169483345934) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 1153061708850118846)) (node (node (lf 79724190736521) (lf 1135020366734786638) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548349) (lf 17248977060) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 945838390623125526) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490079)) (node (node (lf 50031738724379) (lf 8043537106642709839900) (lf 50031738724379) (lf 50031738724379)) (node (lf 5167980549) (lf 675614719083724808) (lf 5167980549) (lf 5167980549)) (node (lf 1777825) (lf 1107996566926999578) (lf 1777825) (lf 1777825)) (lf 3424597)) (node (node (lf 1384489) (lf 9298086850338686091310) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 90169348931596) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135041812513849524) (lf 111058862293030) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 837759150552727568)))) (node (node (node (node (lf 1335435) (lf 900809545872900120) (lf 1335435) (lf 1335435)) (node (lf 12684992677) (lf 9371909859828724056118) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125297806) (lf 945832893064986636) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144050661371822294) (lf 1107996566926999602) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 81000834017453136196747268) (lf 1144009973803499566) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135802102669463) (lf 88520752578582) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 134149948456974) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 12147990681) (lf 5829873768000938803216) (lf 12147990681) (lf 12147990681)) (node (lf 4228341791) (lf 1107994370789785670) (lf 4228341791) (lf 4228341791)) (node (lf 14832853197) (lf 909809596288811030) (lf 14832853197) (lf 14832853197)) (lf 3195187)) (node (node (lf 14832345229) (lf 9372026939125384740892) (lf 14832345229) (lf 14832345229)) (node (lf 5973286983) (lf 891787497707978760) (lf 5973286983) (lf 5973286983)) (node (lf 16913399980) (lf 108862657577010) (lf 16913399980) (lf 16913399980)) (lf 3375473))) (node (node (node (lf 1543577607) (lf 963859940924637212) (lf 1543577607) (lf 1543577607)) (node (lf 130854635831471) (lf 9298140900131284402234) (lf 130854635831471) (lf 130854635831471)) (node (lf 14027448465) (lf 8781596011980690964492) (lf 14027448465) (lf 14027448465)) (node (lf 69827377979483) (lf 8781596043866528170054) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7527046286980976582788) (lf 1116992774085738550) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8120639513) (lf 17247387674) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 1099009160492466190) (lf 5973401625) (lf 5973401625)) (lf 3293455)) (node (node (lf 30238650327047) (lf 9372026932528314974224) (lf 30238650327047) (lf 30238650327047)) (node (lf 17114325151) (lf 630578717172793352) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 130852890460186) (lf 6376054815) (lf 6376054815)) (lf 3506497)) (node (node (lf 855771900802154638) (lf 9371783745845017919518) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 120410416455883) (lf 891787501197901832) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654084813006) (lf 1107996570014367818) (lf 139654084813006) (lf 139654084813006)) (lf 3473785))) (node (node (node (lf 79791760605864921497911300) (lf 963859941058854942) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702673) (lf 90170759118856) (lf 11879702673) (lf 11879702673)) (node (lf 8043744303020015894674) (lf 675618017618608142) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549821) (lf 1108019662308687946) (lf 16980549821) (lf 16980549821))) (node (node (lf 783713206245908618) (lf 927851485340483656) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8254906427) (lf 11006910514) (lf 8254906427) (lf 8254906427)) (node (lf 16711884953) (lf 90170020118550) (lf 16711884953) (lf 16711884953)) (lf 3244315)) (node (node (lf 963870386419851410) (lf 7896107267041817853976) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1515697) (lf 1098956383530893320) (lf 1515697) (lf 1515697)) (node (lf 106390194915959185433296928) (lf 16374972442) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3260747)) (node (node (lf 95119098552453) (lf 7600878309163263246382) (lf 95119098552453) (lf 95119098552453)) (node (lf 14027432077) (lf 7305550241306580729868) (lf 14027432077) (lf 14027432077)) (node (lf 16443662547) (lf 16374972454) (lf 16443662547) (lf 16443662547)) (lf 3408255))) (node (node (node (lf 1812062219) (lf 819749701120606252) (lf 1812062219) (lf 1812062219)) (node (lf 12416622757) (lf 891801246301208588) (lf 12416622757) (lf 12416622757)) (node (lf 47834326425623) (lf 1071946880798015502) (lf 47834326425623) (lf 47834326425623)) (lf 2105473)) (node (node (lf 7674638256168252850312) (lf 981902377450422358) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8389107771) (lf 17248321658) (lf 8389107771) (lf 8389107771)) (node (lf 999920078253867210) (lf 82471559675926) (lf 999920078253867210) (lf 999920078253867210)) (lf 3260711)) (node (node (lf 50029859659787) (lf 6862972507520915324956) (lf 50029859659787) (lf 50029859659787)) (node (lf 696397) (lf 891787497707880456) (lf 696397) (lf 696397)) (node (lf 1990819) (lf 1108000964973576218) (lf 1990819) (lf 1990819)) (lf 3490135)) (node (node (lf 101716168319113) (lf 9371927869829187059758) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967751) (lf 909804095509053452) (lf 131405666967751) (lf 131405666967751)) (node (lf 69827109511223) (lf 115456908869670) (lf 69827109511223) (lf 69827109511223)) (lf 963859940119330832))))) (node (node (node (node (node (lf 90117) (lf 734172511369134104) (lf 90117) (lf 90117)) (node (lf 3959808045) (lf 8043618184630142189620) (lf 3959808045) (lf 3959808045)) (node (lf 113813078204559) (lf 90169349128204) (lf 113813078204559) (lf 113813078204559)) (node (lf 1684412239320891446) (lf 16375562278) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 614411) (lf 810743601377476654) (lf 614411) (lf 614411)) (node (lf 1098981675520925860) (lf 88520082276364) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038389123694614) (lf 891790796242862094) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2105599)) (node (node (lf 5570224147) (lf 1080983768276009050) (lf 5570224147) (lf 5570224147)) (node (lf 8389107757) (lf 141303753916454) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 134150485327894) (lf 1810525) (lf 1810525)) (lf 3506473)) (node (node (lf 85232590957989897477251090) (lf 8043618171436002656284) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1630279) (lf 74774978183176) (lf 1630279) (lf 1630279)) (node (lf 16711753897) (lf 135256305745946) (lf 16711753897) (lf 16711753897)) (lf 3408225))) (node (node (node (lf 1089541) (lf 1134996726496591896) (lf 1089541) (lf 1089541)) (node (lf 7449485359) (lf 8043681238323460374586) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 909804095509250060) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 115456908869682) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835723) (lf 963869287243235380) (lf 112711552835723) (lf 112711552835723)) (node (lf 135252682399894) (lf 945844442500841494) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804116066455) (lf 1098987170259582990) (lf 135804116066455) (lf 135804116066455)) (lf 3482023)) (node (node (lf 954848893111255172) (lf 6862963493724590800912) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 4228243487) (lf 1157560358258262098) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 1099009161029337110) (lf 14832803997) (lf 14832803997)) (lf 3375413)) (node (node (lf 52228882915351) (lf 6715398556030482104350) (lf 52228882915351) (lf 52228882915351)) (node (lf 14564270279) (lf 1107960283042988040) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574799) (lf 135250937036850) (lf 69826572574799) (lf 69826572574799)) (lf 3506545))) (node (node (node (lf 4764852231) (lf 1134996726765027356) (lf 4764852231) (lf 4764852231)) (node (lf 3288719405) (lf 9372026966613175435342) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 1108019658147938316) (lf 14027399313) (lf 14027399313)) (node (lf 1702429936701104186) (lf 9076870049835984470086) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 43432789794823) (lf 918836589504331834) (lf 43432789794823) (lf 43432789794823)) (node (lf 12416622761) (lf 130852689133594) (lf 12416622761) (lf 12416622761)) (node (lf 5973286937) (lf 1107963581846962190) (lf 5973286937) (lf 5973286937)) (lf 3490065)) (node (node (lf 100615582834835) (lf 6862900447727854010392) (lf 100615582834835) (lf 100615582834835)) (node (lf 1056825) (lf 1098955284019249160) (lf 1056825) (lf 1056825)) (node (lf 14967070927) (lf 108856349081626) (lf 14967070927) (lf 14967070927)) (lf 3293509)) (node (node (lf 1318945) (lf 9150566932148176764958) (lf 1318945) (lf 1318945)) (node (lf 981896882577490058) (lf 8781596009781667708936) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1974385) (lf 115459727769682) (lf 1974385) (lf 1974385)) (lf 3277179))) (node (node (node (lf 110512261243017) (lf 810740302842593320) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879653521) (lf 1107974028146950152) (lf 11879653521) (lf 11879653521)) (node (lf 5973385299) (lf 909805195020681230) (lf 5973385299) (lf 5973385299)) (node (lf 115457138711704186634616894) (lf 134154512449618) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1187857) (lf 1080976071694614604) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 111061681315914) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978075) (lf 1071946881334886422) (lf 67626206978075) (lf 67626206978075)) (lf 3440925)) (node (node (lf 10330573028833030774792) (lf 7526983236581629083676) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105505) (lf 675614713446580232) (lf 2105505) (lf 2105505)) (node (lf 1826977) (lf 1071965570347876378) (lf 1826977) (lf 1826977)) (lf 3359055)) (node (node (lf 810742502000967812) (lf 7822257252446690033710) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 52232104534087) (lf 9076437672385918910476) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104933028053) (lf 134153706717222) (lf 139104933028053) (lf 139104933028053)) (lf 734170311808974864)))) (node (node (node (node (lf 155659) (lf 878296495538143256) (lf 155659) (lf 155659)) (node (lf 163831125213194) (lf 9150422830154240180278) (lf 163831125213194) (lf 163831125213194)) (node (lf 131406606491847) (lf 1071946880663797772) (lf 131406606491847) (lf 131406606491847)) (node (lf 140204444672215) (lf 1071965570347876402) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 111060205011083) (lf 918829992434565166) (lf 111060205011083) (lf 111060205011083)) (node (lf 34638307680279) (lf 78073982828558) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804250415303) (lf 134149948358670) (lf 135804250415303) (lf 135804250415303)) (lf 3162371)) (node (node (lf 1237139) (lf 1135039058432458864) (lf 1237139) (lf 1237139)) (node (lf 12685058205) (lf 16375881778) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 1098987170796453910) (lf 6241869853) (lf 6241869853)) (lf 3244331)) (node (node (lf 33537051025421) (lf 9371783744745506291740) (lf 33537051025421) (lf 33537051025421)) (node (lf 1468220762757849094) (lf 909817293809729544) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16644636840) (lf 108862657576998) (lf 16644636840) (lf 16644636840)) (lf 3514795))) (node (node (node (lf 9463472261) (lf 783715955829489692) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 8043708259921224646714) (lf 7449600047) (lf 7449600047)) (node (lf 5436448785) (lf 76974001635340) (lf 5436448785) (lf 5436448785)) (node (lf 16712130805) (lf 135256305745970) (lf 16712130805) (lf 16712130805))) (node (node (lf 112711552835717) (lf 900819991971561526) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825655833) (lf 141303619960854) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 1098989369282871310) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 954862087519273092) (lf 7822257235954015617040) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 12819325103) (lf 141303217078382) (lf 12819325103) (lf 12819325103)) (node (lf 9298154428528259072156) (lf 134150485917718) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3522871)) (node (node (lf 52231030431759) (lf 6863008537417445982238) (lf 52231030431759) (lf 52231030431759)) (node (lf 972891882211819656) (lf 1071931485487251464) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1648386740367253550) (lf 1071965573972082758) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3277175))) (node (node (node (lf 1122313) (lf 810737553727979550) (lf 1122313) (lf 1122313)) (node (lf 3288703017) (lf 9372026973210245202010) (lf 3288703017) (lf 3288703017)) (node (lf 1522263958689046546) (lf 675618011981463566) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 2072701) (lf 8781596046065551425610) (lf 2072701) (lf 2072701))) (node (node (lf 81605370723237347941498886) (lf 981886984287633466) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16711622825) (lf 141303753916442) (lf 16711622825) (lf 16711622825)) (node (lf 16711885015) (lf 891795194289274902) (lf 16711885015) (lf 16711885015)) (lf 3293463)) (node (node (lf 118209782161559) (lf 7379517368183718068248) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564849) (lf 639585915622244360) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 16374874138) (lf 17114587351) (lf 17114587351)) (lf 3227975)) (node (node (lf 270353) (lf 9371765736944066543656) (lf 270353) (lf 270353)) (node (lf 51132458688525) (lf 1099009160089813000) (lf 51132458688525) (lf 51132458688525)) (node (lf 1974511) (lf 135256306122870) (lf 1974511) (lf 1974511)) (lf 3391869))) (node (node (node (lf 900812294652502148) (lf 918826693899681832) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11289668611578937106450) (lf 1157503178955145228) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 16443416787) (lf 1107963581577773070) (lf 16443416787) (lf 16443416787)) (lf 140204310388927)) (node (node (lf 82209907429036952849072140) (lf 981897979403911246) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12752224443) (lf 130852890615918) (lf 12752224443) (lf 12752224443)) (node (lf 50033349713947) (lf 82466727837718) (lf 50033349713947) (lf 50033349713947)) (lf 3408159)) (node (node (lf 7969822190145161576584) (lf 9297870667660967264284) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1728707) (lf 7748308125674411048968) (lf 1728707) (lf 1728707)) (node (lf 1810593) (lf 945866977925742618) (lf 1810593) (lf 1810593)) (lf 3277139)) (node (node (lf 1324083581899038726) (lf 9150422825756193669166) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 61028197523471) (lf 675616913275142156) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982863572) (lf 1071967769371164710) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 783715955024183312)))) (node (node (node (node (lf 1335429) (lf 819744752580083736) (lf 1335429) (lf 1335429)) (node (lf 1351112876781576204) (lf 7896107283534492270646) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 8781650092566125297862) (lf 76969169698828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140204310421687) (lf 945866977925742642) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 42334217707533) (lf 1080959579020197934) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633159703) (lf 1157536164438687758) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804653068499) (lf 909805195020877838) (lf 135804653068499) (lf 135804653068499)) (lf 3227907)) (node (node (lf 12147957907) (lf 1144050655733727352) (lf 12147957907) (lf 12147957907)) (node (lf 16980091037) (lf 17247977522) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 8781559988681230073878) (lf 6241755165) (lf 6241755165)) (lf 3457325)) (node (node (lf 85837127663781805736280076) (lf 9150566931048665137180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117661167575234) (lf 1107975677414391816) (lf 117661167575234) (lf 117661167575234)) (node (lf 16174915757) (lf 16375906342) (lf 16174915757) (lf 16174915757)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 900809546141335580) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221903) (lf 9371900854828492554298) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448525) (lf 7748542315054057996300) (lf 14027448525) (lf 14027448525)) (node (lf 16712114361) (lf 1098989373040967750) (lf 16712114361) (lf 16712114361))) (node (node (lf 7527046280383705464964) (lf 963870386754863158) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8120639541) (lf 10804838426) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 1098993767329447950) (lf 5973401685) (lf 5973401685)) (lf 3293453)) (node (node (lf 47830836387863) (lf 9371783738148436525072) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325175) (lf 5239505895649074839560) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 108862657576986) (lf 6376087583) (lf 6376087583)) (lf 3408193)) (node (node (lf 105014031999119) (lf 8855274911780210950174) (lf 105014031999119) (lf 105014031999119)) (node (lf 1486230763086635018) (lf 7748524298456525225992) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 140203907735727) (lf 945866983428735050) (lf 140203907735727) (lf 140203907735727)) (lf 3408249))) (node (node (node (lf 40134926082057) (lf 900809546275553310) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703057) (lf 725156514947497992) (lf 7583703057) (lf 7583703057)) (node (lf 120410819158163) (lf 8781325797102559870990) (lf 120410819158163) (lf 120410819158163)) (node (lf 14020102025499227422780) (lf 1099009164518998090) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 113810124972175) (lf 1135009371618508858) (lf 113810124972175) (lf 113810124972175)) (node (lf 67624059232283) (lf 11007172646) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368537) (lf 134150485131286) (lf 14564368537) (lf 14564368537)) (lf 3473689)) (node (node (lf 963857191877664914) (lf 7822257240352062128152) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548465) (lf 7305550239107557474312) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 111055640870938) (lf 17114587295) (lf 17114587295)) (lf 3162443)) (node (node (lf 1319057) (lf 9372026947921477763116) (lf 1319057) (lf 1319057)) (node (lf 14832738507) (lf 738668413609689100) (lf 14832738507) (lf 14832738507)) (node (lf 1974481) (lf 111055640870950) (lf 1974481) (lf 1974481)) (lf 3506557))) (node (node (node (lf 1812045835) (lf 1080956280485314600) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 141298251169804) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 891802895702867982) (lf 1761367) (lf 1761367)) (lf 1153061708849987774)) (node (node (lf 114908697059465) (lf 1144027565989544014) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124085) (lf 135250937389174) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 1071939182068547606) (lf 121510733439179) (lf 121510733439179)) (lf 3522847)) (node (node (lf 32437673615379) (lf 6862963500321660567580) (lf 32437673615379) (lf 32437673615379)) (node (lf 696393) (lf 90169080496136) (lf 696393) (lf 696393)) (node (lf 2105553) (lf 111058862293018) (lf 2105553) (lf 2105553)) (lf 3359063)) (node (node (lf 10920724719606218145800) (lf 9371873826633658515502) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 114912858300615) (lf 76968364294156) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135043461982617780) (lf 1071972167417741350) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 900809545336029200)))) (node (node (node (node (lf 1597579) (lf 927831143637172248) (lf 1597579) (lf 1597579)) (node (lf 11611185293) (lf 9298140897932261146678) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125265038) (lf 1071933684510408716) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144050661371822262) (lf 111058862293042) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 95117487743115) (lf 819754099167117364) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465954168982) (lf 90170759233558) (lf 104465954168982) (lf 104465954168982)) (node (lf 135804116164759) (lf 1107963581577969678) (lf 135804116164759) (lf 135804116164759)) (lf 3326211)) (node (node (lf 14295474329) (lf 6862891436130552741904) (lf 14295474329) (lf 14295474329)) (node (lf 8523341883) (lf 1157555959674814538) (lf 8523341883) (lf 8523341883)) (node (lf 16980353243) (lf 8781596017478249103382) (lf 16980353243) (lf 16980353243)) (lf 3227955)) (node (node (lf 14832607389) (lf 9372080982320913285148) (lf 14832607389) (lf 14832607389)) (node (lf 4899528713) (lf 909801896485896200) (lf 4899528713) (lf 4899528713)) (node (lf 16107798700) (lf 111061680865330) (lf 16107798700) (lf 16107798700)) (lf 3408241))) (node (node (node (lf 2617319431) (lf 981874339434151964) (lf 2617319431) (lf 2617319431)) (node (lf 130853696299150) (lf 9371927876426256826426) (lf 130853696299150) (lf 130853696299150)) (node (lf 14027432137) (lf 1098993767195230220) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979451) (lf 1098993771087544390) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1171471) (lf 1135007172595253302) (lf 1171471) (lf 1171471)) (node (lf 12416639157) (lf 108862456250394) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 9076870019049658892302) (lf 5973385289) (lf 5973385289)) (lf 3375377)) (node (node (lf 47830836371463) (lf 9372080975723843518480) (lf 47830836371463) (lf 47830836371463)) (node (lf 9371806279240076607646) (lf 630578717978099720) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8523604047) (lf 16375906330) (lf 8523604047) (lf 8523604047)) (lf 3522881)) (node (node (lf 999887088878010510) (lf 7896107270340352737310) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 113813212455051) (lf 7748542312855034740744) (lf 113813212455051) (lf 113813212455051)) (node (lf 139654084812974) (lf 111061681258570) (lf 139654084812974) (lf 139654084812974)) (lf 3506553))) (node (node (node (lf 79791760605869319544422404) (lf 981874339568369694) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16174686383) (lf 88519813152776) (lf 16174686383) (lf 16174686383)) (node (lf 8929188018558074372242) (lf 90169483149326) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153060609204125884) (lf 134153975578698) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 927828394321764490) (lf 963880282359513160) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3959840795) (lf 108862658322502) (lf 3959840795) (lf 3959840795)) (node (lf 1794139) (lf 90170020216854) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 1253401) (lf 9372026936926361485336) (lf 1253401) (lf 1253401)) (node (lf 1515681) (lf 9076437670186895654920) (lf 1515681) (lf 1515681)) (node (lf 1827037) (lf 135247849472026) (lf 1827037) (lf 1827037)) (lf 3293515)) (node (node (lf 99517413499013) (lf 7896026214343152943150) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832738445) (lf 7453124193896525578252) (lf 14832738445) (lf 14832738445)) (node (lf 16577880275) (lf 135247849472038) (lf 16577880275) (lf 16577880275)) (lf 3441023))) (node (node (node (lf 122891) (lf 837764099630121004) (lf 122891) (lf 122891)) (node (lf 16443187381) (lf 1157555955514064908) (lf 16443187381) (lf 16443187381)) (node (lf 65426781003799) (lf 134151425605646) (lf 65426781003799) (lf 65426781003799)) (lf 1056895)) (node (node (lf 7674638256168252833928) (lf 1080981569252753494) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074925) (lf 17247387686) (lf 4094074925) (lf 4094074925)) (node (lf 122060556427474) (lf 891795194289471510) (lf 122060556427474) (lf 122060556427474)) (lf 3309863)) (node (node (lf 50031738740763) (lf 9371729701549977747484) (lf 50031738740763) (lf 50031738740763)) (node (lf 5704884229) (lf 909801896485797896) (lf 5704884229) (lf 5704884229)) (node (lf 16241934498) (lf 115456908869658) (lf 16241934498) (lf 16241934498)) (lf 3539287)) (node (node (lf 12416524453) (lf 9372026949020989390894) (lf 12416524453) (lf 12416524453)) (node (lf 114912858267791) (lf 1071933684510310412) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528440148023) (lf 134156391399462) (lf 66528440148023) (lf 66528440148023)) (lf 981874338628845584))))) (node (node (node (node (node (lf 155653) (lf 734173610880778264) (lf 155653) (lf 155653)) (node (lf 3959808011) (lf 9372026952319524274228) (lf 3959808011) (lf 3959808011)) (node (lf 131406606491851) (lf 891802895568650252) (lf 131406606491851) (lf 131406606491851)) (node (lf 1684415537855774774) (lf 135248118464550) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 9597722763) (lf 819750800632234030) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 141296640409612) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 909805195020779534) (lf 119311441748167) (lf 119311441748167)) (lf 2105597)) (node (node (lf 3422773267) (lf 1117012565295038554) (lf 3422773267) (lf 3422773267)) (node (lf 8389107741) (lf 17247977510) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1107967979624480790) (lf 6241869909) (lf 6241869909)) (lf 3522857)) (node (node (lf 85232590957988797898440714) (lf 8855274910680699322396) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 47834058006599) (lf 90169080594440) (lf 47834058006599) (lf 47834058006599)) (node (lf 16644964552) (lf 16375562266) (lf 16644964552) (lf 16644964552)) (lf 3440993))) (node (node (node (lf 872488965) (lf 734173611149213724) (lf 872488965) (lf 872488965)) (node (lf 4228243495) (lf 7822338323837052616762) (lf 4228243495) (lf 4228243495)) (node (lf 7583965263) (lf 945832893065084940) (lf 7583965263) (lf 7583965263)) (node (lf 1693423836756623416) (lf 134156391399474) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 95118293082253) (lf 981883685752750132) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515577) (lf 1157555956185153558) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 9076689875064563744782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795)) (node (node (lf 954862087519273106) (lf 6862999522521609830416) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8523341871) (lf 141301338030162) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 9076870023447705403414) (lf 16980353229) (lf 16980353229)) (lf 3391797)) (node (node (lf 34636696870927) (lf 6862972508620426952734) (lf 34636696870927) (lf 34636696870927)) (node (lf 119310502125705) (lf 74774978281480) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574767) (lf 11006853170) (lf 69826572574767) (lf 69826572574767)) (lf 3539313))) (node (node (node (lf 2617434119) (lf 1144003926019784732) (lf 2617434119) (lf 2617434119)) (node (lf 3288719401) (lf 9372026969911710318676) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 134149814829068) (lf 16174948497) (lf 16174948497)) (node (lf 13946306041455445753914) (lf 1108019662040252486) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 43433863667727) (lf 927843788759089210) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416622745) (lf 16375881754) (lf 12416622745) (lf 12416622745)) (node (lf 8120901657) (lf 90170020020246) (lf 8120901657) (lf 8120901657)) (lf 3522833)) (node (node (lf 118207768879251) (lf 7379409281792660979736) (lf 118207768879251) (lf 118207768879251)) (node (lf 96718788214909369626001440) (lf 9076428662987640897544) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 111055640772634) (lf 17114587355) (lf 17114587355)) (lf 3342661)) (node (node (lf 270367) (lf 9298140884738121613342) (lf 270367) (lf 270367)) (node (lf 981897982089117834) (lf 1098993766926794760) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723024) (lf 134156391841902) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3309947))) (node (node (node (lf 756688309946753156) (lf 819747502097350696) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16174686377) (lf 88519813840904) (lf 16174686377) (lf 16174686377)) (node (lf 1531274456747122770) (lf 945833992576516110) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 115457138711704186097745982) (lf 1108000965242306642) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 9346855575561) (lf 1135019267223158860) (lf 9346855575561) (lf 9346855575561)) (node (lf 12752224443) (lf 141300801503306) (lf 12752224443) (lf 12752224443)) (node (lf 67626341195859) (lf 134151425671190) (lf 67626341195859) (lf 67626341195859)) (lf 3473693)) (node (node (lf 10268893321) (lf 8043492070646436053020) (lf 10268893321) (lf 10268893321)) (node (lf 9445588753034933305504) (lf 675614714251886600) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810649) (lf 134153706717210) (lf 1810649) (lf 1810649)) (lf 3457359)) (node (node (lf 30239724216359) (lf 7896044228741662457902) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028197556295) (lf 639588121087950860) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028021) (lf 1107994367903711270) (lf 139104933028021) (lf 139104933028021)) (lf 734172510832263184)))) (node (node (node (node (lf 1161938600137375748) (lf 783715955561054232) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 163831125229578) (lf 9297996782744185028662) (lf 163831125229578) (lf 163831125229578)) (node (lf 122609439662223) (lf 134151425589260) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672183) (lf 134153706717234) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1155085) (lf 927837191689322542) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 141296773840910) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 1107963581577871374) (lf 119311441649815) (lf 119311441649815)) (lf 3187075)) (node (node (lf 1728659) (lf 1144046257687216240) (lf 1728659) (lf 1728659)) (node (lf 16980091061) (lf 17248976946) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 9076689879462610255894) (lf 6241820749) (lf 6241820749)) (lf 3260715)) (node (node (lf 51129237069837) (lf 8043699236229295472668) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393167559) (lf 945846090828759048) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355549610152) (lf 111061680865318) (lf 136355549610152) (lf 136355549610152)) (lf 3539297))) (node (node (node (lf 1122437) (lf 819744752848519196) (lf 1122437) (lf 1122437)) (node (lf 7449468943) (lf 8855364999165921312826) (lf 7449468943) (lf 7449468943)) (node (lf 7583965257) (lf 7453376395475658784780) (lf 7583965257) (lf 7583965257)) (node (lf 136905775554777) (lf 16375562290) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 112711552966797) (lf 918834390481076278) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639543) (lf 1157560354231730198) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061472918) (lf 9076707889463073259534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326217)) (node (node (lf 1237015) (lf 8043618164838932889616) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 16375881850) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1107967979893473302) (lf 1826911) (lf 1826911)) (lf 3391803)) (node (node (lf 86441664369572614550798358) (lf 7379517371482252951582) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1663051) (lf 134149545803784) (lf 1663051) (lf 1663051)) (node (lf 1648379043718479918) (lf 134153707487302) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3309943))) (node (node (node (lf 22541666230281) (lf 819744752982736926) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288702993) (lf 9372063014101892137072) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157712302098) (lf 675618012786769934) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1711438235534573660) (lf 1098993771355979850) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 81605370723245044522893318) (lf 981891933633462330) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16711622809) (lf 10805526554) (lf 16711622809) (lf 16711622809)) (node (lf 14564384921) (lf 909809593067192342) (lf 14564384921) (lf 14564384921)) (lf 3375385)) (node (node (lf 100615985488019) (lf 7896026202248525037592) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564833) (lf 738668413341253640) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 135247849373722) (lf 14967038111) (lf 14967038111)) (lf 3260743)) (node (node (lf 1319071) (lf 8043618178033072422952) (lf 1319071) (lf 1319071)) (node (lf 12249052440094493458444) (lf 9076870015751124008968) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175194289) (lf 16375906426) (lf 16175194289) (lf 16175194289)) (lf 3416479))) (node (node (node (lf 900812294652559497) (lf 927833893154439208) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1378131176279400466) (lf 88520081489932) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16443449557) (lf 78073513066510) (lf 16443449557) (lf 16443449557)) (lf 140204310257855)) (node (node (lf 82209907429036952849072136) (lf 1080977171206242382) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1540283) (lf 141303217422446) (lf 1540283) (lf 1540283)) (node (lf 67626072694811) (lf 891795194289373206) (lf 67626072694811) (lf 67626072694811)) (lf 3440927)) (node (node (lf 32437673631771) (lf 9371657643955939688476) (lf 32437673631771) (lf 32437673631771)) (node (lf 5704884297) (lf 1098960781577469960) (lf 5704884297) (lf 5704884297)) (node (lf 1777873) (lf 1071967769371164698) (lf 1777873) (lf 1777873)) (lf 3293523)) (node (node (lf 1324087979945549830) (lf 9297996778346138517550) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 100948774286038799349235726) (lf 9076473701182937939980) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135043461982863540) (lf 134153975185446) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 810737552788455440)))) (node (node (node (node (lf 1597573) (lf 837759151089598488) (lf 1597573) (lf 1597573)) (node (lf 11879686309) (lf 9371846809433940754486) (lf 11879686309) (lf 11879686309)) (node (lf 8191291231262545068174) (lf 891789696731234316) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 135805995245751) (lf 1071967769371164722) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 42334217805837) (lf 1116988376039227438) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730989123407855638) (lf 1157555955648282638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976631447) (lf 945833992576712718) (lf 122609976631447) (lf 122609976631447)) (lf 3260675)) (node (node (lf 14295441555) (lf 1144052854756982908) (lf 14295441555) (lf 14295441555)) (node (lf 1564735) (lf 1157536168196784198) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1098989369819742230) (lf 8389369885) (lf 8389369885)) (lf 3457327)) (node (node (lf 10478164998020239958028) (lf 9298140883638609985564) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 117661570228418) (lf 90169081282568) (lf 117661570228418) (lf 117661570228418)) (node (lf 16980222125) (lf 135250937036838) (lf 16980222125) (lf 16980222125)) (lf 3309935))) (node (node (node (lf 1351813) (lf 918823944650850332) (lf 1351813) (lf 1351813)) (node (lf 131404458745999) (lf 8855419042361449857082) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448521) (lf 1098989369148653580) (lf 14027448521) (lf 14027448521)) (node (lf 16711884985) (lf 9076707920249398837318) (lf 16711884985) (lf 16711884985))) (node (node (lf 7527046286980976582794) (lf 981884785264377910) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3825541145) (lf 17247289370) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 9076743918260092289038) (lf 5973401673) (lf 5973401673)) (lf 3211535)) (node (node (lf 47832447000599) (lf 8043681215233716191248) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226783) (lf 630578716367486984) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 111061680865306) (lf 6376054863) (lf 6376054863)) (lf 3440961)) (node (node (lf 122606218043535) (lf 9150422816960100646942) (lf 122606218043535) (lf 122606218043535)) (node (lf 1486237360156401674) (lf 1098987169856929800) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 132507191861423) (lf 1071967772995338314) (lf 132507191861423) (lf 132507191861423)) (lf 3424633))) (node (node (node (lf 79790579942186610048679940) (lf 918823944785068062) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879702701) (lf 1157502079175065608) (lf 11879702701) (lf 11879702701)) (node (lf 133605361377491) (lf 1098960781980123150) (lf 133605361377491) (lf 133605361377491)) (node (lf 1711438235534327868) (lf 9076870052035007725642) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 113811198713999) (lf 1144016570873266234) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341811) (lf 17248321574) (lf 4228341811) (lf 4228341811)) (node (lf 16711885001) (lf 1107967979624284182) (lf 16711885001) (lf 16711885001)) (lf 3490073)) (node (node (lf 963870386017198226) (lf 7896044216647034552344) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548449) (lf 7748272096877392019464) (lf 1548449) (lf 1548449)) (node (lf 761945) (lf 115454224252954) (lf 761945) (lf 761945)) (lf 3195211)) (node (node (lf 1351843) (lf 6862999539014284247086) (lf 1351843) (lf 1351843)) (node (lf 121509793849485) (lf 639588115450806284) (lf 121509793849485) (lf 121509793849485)) (node (lf 1974449) (lf 115454224252966) (lf 1974449) (lf 1974449)) (lf 3359103))) (node (node (node (lf 106507) (lf 1134999476013858856) (lf 106507) (lf 106507)) (node (lf 1387141674337476658) (lf 141296639721484) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 65426915254343) (lf 909817294212382734) (lf 65426915254343) (lf 65426915254343)) (lf 1153061708313116862)) (node (node (lf 7674566190327676371080) (lf 981901277938794580) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4094124077) (lf 11006853153) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066955) (lf 134150485229590) (lf 122610245066955) (lf 122610245066955)) (lf 3211559)) (node (node (lf 50029859659795) (lf 8043555121041219354652) (lf 50029859659795) (lf 50029859659795)) (node (lf 5704851461) (lf 74769341038600) (lf 5704851461) (lf 5704851461)) (node (lf 1712289) (lf 1071972167417741338) (lf 1712289) (lf 1712289)) (lf 3424599)) (node (node (lf 1333096279248805896) (lf 9150548926545760272430) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 131405666967755) (lf 76969169600524) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 134154512121894) (lf 2023543) (lf 2023543)) (lf 918823943845543952)))) (node (node (node (node (lf 1335443) (lf 963859940656201752) (lf 1335443) (lf 1335443)) (node (lf 12684992653) (lf 9372026953419035902006) (lf 12684992653) (lf 12684992653)) (node (lf 8781650092016033906830) (lf 134149814140940) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1117028513516011702) (lf 1071972167417741362) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 112709673787531) (lf 837768497676632116) (lf 112709673787531) (lf 112709673787531)) (node (lf 135252682408119) (lf 141297310810134) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804653068487) (lf 78073513263118) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 14295441541) (lf 8043483056850111528976) (lf 14295441541) (lf 14295441541)) (node (lf 4228309039) (lf 134153975898186) (lf 4228309039) (lf 4228309039)) (node (lf 14832853149) (lf 1098993767866318870) (lf 14832853149) (lf 14832853149)) (lf 3277107)) (node (node (lf 990895282853224588) (lf 8043537107742221467678) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 48933166964745) (lf 945830694041731080) (lf 48933166964745) (lf 48933166964745)) (node (lf 16913105068) (lf 115459727441970) (lf 16913105068) (lf 16913105068)) (lf 3441009))) (node (node (node (lf 4764803079) (lf 981891931620196380) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176731410574) (lf 9372026955618059157562) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 16174948557) (lf 9076743917160580661260) (lf 16174948557) (lf 16174948557)) (node (lf 68727731871803) (lf 9076743949046417866822) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 25840603766799) (lf 1144014371850010678) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639145) (lf 111061479538714) (lf 12416639145) (lf 12416639145)) (node (lf 8120901717) (lf 1071934784827932686) (lf 8120901717) (lf 8120901717)) (lf 3408145)) (node (node (lf 47832447049751) (lf 5829873772398985314328) (lf 47832447049751) (lf 47832447049751)) (node (lf 516153) (lf 7305541231908302716936) (lf 516153) (lf 516153)) (node (lf 6375989279) (lf 135250937036826) (lf 6375989279) (lf 6375989279)) (lf 3547567)) (node (node (lf 999903581619609750) (lf 8043699237328807100446) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 120410282221707) (lf 1098989368880218120) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957436039342) (lf 1071972171041849426) (lf 131957436039342) (lf 131957436039342)) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 981891931754414110) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686313) (lf 88519813251080) (lf 11879686313) (lf 11879686313)) (node (lf 8929206032956583854226) (lf 78067875921934) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2089087) (lf 1107996567195795530) (lf 2089087) (lf 2089087))) (node (node (lf 927837190414786698) (lf 981894680869027912) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8254873651) (lf 141300533067846) (lf 8254873651) (lf 8254873651)) (node (lf 67626206978131) (lf 891802896239738902) (lf 67626206978131) (lf 67626206978131)) (lf 3293467)) (node (node (lf 10330428900450345598984) (lf 6198817663272125448220) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 2105529) (lf 639585922064695304) (lf 2105529) (lf 2105529)) (node (lf 1827033) (lf 8187691034) (lf 1827033) (lf 1827033)) (lf 3342667)) (node (node (lf 6641602578041397330052) (lf 9150404811357684154414) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 990906280989769868) (lf 7748272099076415275020) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 135256306770130) (lf 8187691046) (lf 135256306770130) (lf 135256306770130)) (lf 3473791))) (node (node (node (lf 5033287691) (lf 981879287706239020) (lf 5033287691) (lf 5033287691)) (node (lf 12685058213) (lf 134151224262668) (lf 12685058213) (lf 12685058213)) (node (lf 65426780905495) (lf 1107975677817045006) (lf 65426780905495) (lf 65426780905495)) (lf 1056893)) (node (node (lf 1204243) (lf 1117010366271782998) (lf 1204243) (lf 1204243)) (node (lf 4094074909) (lf 108862456250406) (lf 4094074909) (lf 4094074909)) (node (lf 122060556427466) (lf 909809593067388950) (lf 122060556427466) (lf 122060556427466)) (lf 3326247)) (node (node (lf 50031738707987) (lf 8043591149838238384156) (lf 50031738707987) (lf 50031738707987)) (node (lf 630789) (lf 945830694041632776) (lf 630789) (lf 630789)) (node (lf 16712081609) (lf 134156391399450) (lf 16712081609) (lf 16712081609)) (lf 3539291)) (node (node (lf 11342749833) (lf 9372062977818008420398) (lf 11342749833) (lf 11342749833)) (node (lf 131405666967695) (lf 134149814042636) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826975031351) (lf 1108016358136594470) (lf 69826975031351) (lf 69826975031351)) (lf 1080953530431176720))))) (node (node (node (node (node (lf 90119) (lf 756694357796782104) (lf 90119) (lf 90119)) (node (lf 163831125229612) (lf 7896044233139708969014) (lf 163831125229612) (lf 163831125229612)) (node (lf 122609439694991) (lf 909817294078165004) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204444672243) (lf 909835981346619442) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 13624254603) (lf 837765199141748782) (lf 13624254603) (lf 13624254603)) (node (lf 31339772796967) (lf 1157507577135939598) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 945833992576614414) (lf 135804250415315) (lf 135804250415315)) (lf 2105593)) (node (node (lf 5570256915) (lf 1135026963804553306) (lf 5570256915) (lf 5570256915)) (node (lf 12685107381) (lf 115459526115378) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 82471559774230) (lf 6241869901) (lf 6241869901)) (lf 3162411)) (node (node (lf 85232590957989897410068490) (lf 9150422815860589019164) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1468216364308684806) (lf 90169080692744) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16644964520) (lf 135248118464538) (lf 16644964520) (lf 16644964520)) (lf 3473761))) (node (node (node (lf 73733) (lf 878288799225069596) (lf 73733) (lf 73733)) (node (lf 3154436111) (lf 8043699252721969889338) (lf 3154436111) (lf 3154436111)) (node (lf 5436465169) (lf 134149814239244) (lf 5436465169) (lf 5436465169)) (node (lf 13872528070710259286072) (lf 1108016358136594482) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 112710479126669) (lf 1080962877555081268) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655861) (lf 134150485188630) (lf 3825655861) (lf 3825655861)) (node (lf 8191327264458147414166) (lf 7748542316153569624078) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567)) (node (node (lf 954862087250788484) (lf 9371765723749927010320) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 8523341855) (lf 141303620681838) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 1071939182874443798) (lf 14832738461) (lf 14832738461)) (lf 3424565)) (node (node (lf 52228882915343) (lf 6862999530218191224862) (lf 52228882915343) (lf 52228882915343)) (node (lf 13490512009) (lf 909801896485994504) (lf 13490512009) (lf 13490512009)) (node (lf 62129856700463) (lf 909835987386449990) (lf 62129856700463) (lf 62129856700463)) (lf 3211639))) (node (node (node (lf 4764917767) (lf 756694358199435294) (lf 4764917767) (lf 4764917767)) (node (lf 3288719377) (lf 8855419057754612645974) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 675618011176157198) (lf 1728595) (lf 1728595)) (node (lf 1702428837122097210) (lf 134153707143238) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 81604190059559036492267526) (lf 954865386523361338) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16711622837) (lf 17248976922) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 82465922433046) (lf 14564384981) (lf 14564384981)) (lf 3211543)) (node (node (lf 100615985504407) (lf 8043492068447412797464) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564861) (lf 630578722809937928) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 115454224154650) (lf 14967070879) (lf 14967070879)) (lf 3162439)) (node (node (lf 270365) (lf 9371927861033094037534) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 9076743914961557405704) (lf 1679437) (lf 1679437)) (node (lf 13577380161132323012656) (lf 1108016361223667822) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3342715))) (node (node (node (lf 900803498022609028) (lf 837761900606865448) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16174686353) (lf 141296371974152) (lf 16174686353) (lf 16174686353)) (node (lf 14564368595) (lf 1071934784021938190) (lf 14564368595) (lf 14564368595)) (node (lf 115457138711701987074490430) (lf 1108019664724607086) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 44531361898509) (lf 1144026466477916236) (lf 44531361898509) (lf 44531361898509)) (node (lf 12752224443) (lf 130852890460193) (lf 12752224443) (lf 12752224443)) (node (lf 67626341195803) (lf 1107975678353915926) (lf 67626341195803) (lf 67626341195803)) (lf 3490077)) (node (node (lf 14563877015) (lf 8855148809891132719132) (lf 14563877015) (lf 14563877015)) (node (lf 1630403) (lf 7305586267904576503816) (lf 1630403) (lf 1630403)) (node (lf 1810641) (lf 1107994367903711258) (lf 1810641) (lf 1810641)) (lf 3195219)) (node (node (lf 30239724199943) (lf 8043618181331607306286) (lf 30239724199943) (lf 30239724199943)) (node (lf 43435743043599) (lf 738672811656265740) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641074869) (lf 108859839004710) (lf 136905641074869) (lf 136905641074869)) (lf 734173610343907344)))) (node (node (node (node (lf 1138821) (lf 878297595049787416) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 9371783759039157452854) (lf 1417261) (lf 1417261)) (node (lf 131405532684431) (lf 1107975677682827276) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775308983) (lf 1107994367903711282) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 24740957921293) (lf 963865988708352046) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258023) (lf 90170759168014) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 78073513164814) (lf 135804250415255) (lf 135804250415255)) (lf 3195139)) (node (node (lf 14161207443) (lf 1144046259834699888) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 141303753916466) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 891795197779296278) (lf 8389369941) (lf 8389369941)) (lf 3309867)) (node (node (lf 10478164982626875817996) (lf 8043735265026314502172) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 963883583378350274) (lf 1071946880395362312) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16980517069) (lf 115459727441958) (lf 16980517069) (lf 16980517069)) (lf 3211631))) (node (node (node (lf 11074084997) (lf 837759151358033948) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 9371873833230728282170) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 1098987170125365260) (lf 5436416017) (lf 5436416017)) (node (lf 16712130777) (lf 135248118464562) (lf 16712130777) (lf 16712130777))) (node (node (lf 6346382602072256233604) (lf 927841589735833654) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3825639465) (lf 141297311498262) (lf 3825639465) (lf 3825639465)) (node (lf 9076798001593970114710) (lf 909805198242299918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765)) (node (node (lf 17044108140563) (lf 8855274904083629555728) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819292335) (lf 17248977018) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 11006165018) (lf 6376087639) (lf 6376087639)) (lf 3350935)) (node (node (lf 86441664369572614550798350) (lf 7527109338470707314718) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 50033081294923) (lf 1107960283043086344) (lf 50033081294923) (lf 50033081294923)) (node (lf 1648386740299874350) (lf 1107994370991112262) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3342711))) (node (node (node (lf 40133852274697) (lf 837759151492251678) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288670225) (lf 9372081028500401651824) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846519826) (lf 7305586271203111387150) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1711438235534573628) (lf 9076743951245441122378) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 113809185431691) (lf 1080966176089964602) (lf 113809185431691) (lf 113809185431691)) (node (lf 1531963) (lf 17247977498) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 945838390623027222) (lf 14564368585) (lf 14564368585)) (lf 3408153)) (node (node (lf 118209782210711) (lf 9371765728147973521432) (lf 118209782210711) (lf 118209782210711)) (node (lf 2105535) (lf 639585916427550728) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 8187592730) (lf 17114587343) (lf 17114587343)) (lf 3293511)) (node (node (lf 1319069) (lf 9372026945722454507560) (lf 1319069) (lf 1319069)) (node (lf 14027432139) (lf 1108019657879502856) (lf 14027432139) (lf 14027432139)) (node (lf 16175194321) (lf 135250937069686) (lf 16175194321) (lf 16175194321)) (lf 3441021))) (node (node (node (lf 1138699) (lf 963862690173468712) (lf 1138699) (lf 1138699)) (node (lf 1378133375302656018) (lf 141296639623180) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 16443482325) (lf 90169483247630) (lf 16443482325) (lf 16443482325)) (lf 1153061708850118878)) (node (node (lf 82209907429036952849055752) (lf 1117005968225271886) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1556667) (lf 16375906465) (lf 1556667) (lf 1556667)) (node (lf 67626072629275) (lf 909809593067290646) (lf 67626072629275) (lf 67626072629275)) (lf 3473695)) (node (node (lf 50029859676187) (lf 6862945485923151052828) (lf 50029859676187) (lf 50029859676187)) (node (lf 630857) (lf 9076473698983914684424) (lf 630857) (lf 630857)) (node (lf 2105561) (lf 134153975185434) (lf 2105561) (lf 2105561)) (lf 3342675)) (node (node (lf 1324087980348203014) (lf 9371783754641110941742) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 100949364644900102929465358) (lf 675616918106980364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117027414004367540) (lf 1107996566926999590) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 819744752043212816)))) (node (node (node (node (lf 1204363) (lf 878304192119652376) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 9371900852629469298742) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781587041621250719886) (lf 909804095509151756) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140204310192311) (lf 134153975185458) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 81000834017446539126980612) (lf 1135002774548742190) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93696104730989123407757334) (lf 141296774627342) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116164807) (lf 1071934784022134798) (lf 135804116164807) (lf 135804116164807)) (lf 3293443)) (node (node (lf 12147990675) (lf 6862873421732043227152) (lf 12147990675) (lf 12147990675)) (node (lf 4228341815) (lf 1157555959406379078) (lf 4228341815) (lf 4228341815)) (node (lf 14832853205) (lf 9076707893861119770646) (lf 14832853205) (lf 14832853205)) (lf 3522863)) (node (node (lf 12684861581) (lf 9371927859933582409756) (lf 12684861581) (lf 12684861581)) (node (lf 1646665) (lf 74770146443272) (lf 1646665) (lf 1646665)) (node (lf 16913400012) (lf 11006853158) (lf 16913400012) (lf 16913400012)) (lf 3342703))) (node (node (node (lf 1006706695) (lf 954852741669879836) (lf 1006706695) (lf 1006706695)) (node (lf 104465417232526) (lf 9150566947541339553850) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948559) (lf 909804098730672140) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812229816) (lf 909835984567877702) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7527046286980775231620) (lf 1080963977066709046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120639529) (lf 10804936730) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 945833995261329422) (lf 8120901719) (lf 8120901719)) (lf 3244303)) (node (node (lf 47830836371475) (lf 9371864802941729341456) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325167) (lf 738667313829609480) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 115459727441946) (lf 8523604055) (lf 8523604055)) (lf 3473729)) (node (node (lf 122608365592727) (lf 9297996769550045495326) (lf 122608365592727) (lf 122608365592727)) (node (lf 1486237360290619402) (lf 9076689871766028861448) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 140203773255855) (lf 134153975922762) (lf 140203773255855) (lf 140203773255855)) (lf 3449251))) (node (node (node (lf 79791760533807327459983364) (lf 927831144039825438) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702697) (lf 725157614459142152) (lf 11879702697) (lf 11879702697)) (node (lf 133605092909203) (lf 9076473702282449567758) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980549853) (lf 1071967770176766026) (lf 16980549853) (lf 16980549853))) (node (node (lf 113811198828687) (lf 918844286085726280) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341787) (lf 11007172658) (lf 4228341787) (lf 4228341787)) (node (lf 14564270233) (lf 82471559577622) (lf 14564270233) (lf 14564270233)) (lf 3522841)) (node (node (lf 963870386419859607) (lf 8043618169236979400728) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 2105533) (lf 8781289765007005958152) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 130849266090010) (lf 729169) (lf 729169)) (lf 3244363)) (node (node (lf 99517413531813) (lf 6863008546213539004462) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980237) (lf 639588116256112652) (lf 13758980237) (lf 13758980237)) (node (lf 16577896691) (lf 130849266090022) (lf 16577896691) (lf 16577896691)) (lf 3383707))) (node (node (node (lf 5033271307) (lf 1144006675268616232) (lf 5033271307) (lf 5033271307)) (node (lf 169328817668149) (lf 88520081686540) (lf 169328817668149) (lf 169328817668149)) (node (lf 65426781003847) (lf 945846091231412238) (lf 65426781003847) (lf 65426781003847)) (lf 9445881518900173848766)) (node (node (lf 7674638256168252850316) (lf 1135023665269669972) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4094124061) (lf 11007172730) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253867210) (lf 1107967979624382486) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227943)) (node (node (lf 32437673615371) (lf 9297933718055750565916) (lf 32437673615371) (lf 32437673615371)) (node (lf 598021) (lf 74770146344968) (lf 598021) (lf 598021)) (node (lf 9445732885817342951584) (lf 134154512121882) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473751)) (node (node (lf 11879653541) (lf 9371909855430677545006) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 891789696731136012) (lf 114912858300559) (lf 114912858300559)) (node (lf 69827109511255) (lf 1108000964973576230) (lf 69827109511255) (lf 69827109511255)) (lf 927831143100301328)))) (node (node (node (node (lf 1597587) (lf 981874339165716504) (lf 1597587) (lf 1597587)) (node (lf 846773498580074636) (lf 9372062982216054931510) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712209) (lf 1107962482066243596) (lf 1712209) (lf 1712209)) (node (lf 1144050661371592886) (lf 134154512121906) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 95118293049483) (lf 900818892459933748) (lf 95118293049483) (lf 95118293049483)) (node (lf 1107989974287310998) (lf 141297310908438) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 122609976533143) (lf 7748524301755060109326) (lf 122609976533143) (lf 122609976533143)) (lf 3416479)) (node (node (lf 14295670937) (lf 6862900443329807499280) (lf 14295670937) (lf 14295670937)) (node (lf 4228309023) (lf 1157555960211685458) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 9076743922658138800150) (lf 14832804045) (lf 14832804045)) (lf 3309875)) (node (node (lf 1302559) (lf 6862963501421172195358) (lf 1302559) (lf 1302559)) (node (lf 14027399367) (lf 1071931485487153160) (lf 14027399367) (lf 14027399367)) (node (lf 138554572898476) (lf 130852890460210) (lf 138554572898476) (lf 138554572898476)) (lf 3457393))) (node (node (node (lf 1543626759) (lf 1080953531236483100) (lf 1543626759) (lf 1543626759)) (node (lf 130854635823246) (lf 9372080998813587701818) (lf 130854635823246) (lf 130854635823246)) (node (lf 14027432081) (lf 945832895749701644) (lf 14027432081) (lf 14027432081)) (node (lf 69827243499579) (lf 945864781586907206) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 43432789811215) (lf 1144021519950659638) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639129) (lf 115459526115354) (lf 12416639129) (lf 12416639129)) (node (lf 5973385241) (lf 1108019658282156046) (lf 5973385241) (lf 5973385241)) (lf 3440913)) (node (node (lf 84023517546408279781031942) (lf 6862891440528599253016) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 516145) (lf 7453115184498247565320) (lf 516145) (lf 516145)) (node (lf 8523603999) (lf 11006853146) (lf 8523603999) (lf 8523603999)) (lf 3178821)) (node (node (lf 999903581619609742) (lf 8043744273325080887326) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8043708269824413548682) (lf 9076707886164538376200) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1144046262788145326) (lf 134154512793682) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3219847))) (node (node (node (lf 110511187435657) (lf 1134996726899245086) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686289) (lf 1071945231127920648) (lf 11879686289) (lf 11879686289)) (node (lf 8929206034056095482002) (lf 78068681228302) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69827243729007) (lf 1099009165055869010) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 927837191354318991) (lf 1135017068199903304) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 67623924949019) (lf 111061680865313) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626206978123) (lf 909817294749253654) (lf 67626206978123) (lf 67626206978123)) (lf 3375389)) (node (node (lf 10330573028833030774806) (lf 6346391615862070296604) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1450145) (lf 675614712641273864) (lf 1450145) (lf 1450145)) (node (lf 1827025) (lf 909835981346619418) (lf 1827025) (lf 1827025)) (lf 3391821)) (node (node (lf 774711505958748292) (lf 9371765740242601426990) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1695823) (lf 8781289767206029213708) (lf 1695823) (lf 1695823)) (node (lf 139104933028083) (lf 945864778902454310) (lf 139104933028083) (lf 139104933028083)) (lf 3506559))) (node (node (node (lf 221195) (lf 1116987276527599660) (lf 221195) (lf 221195)) (node (lf 134702859460773) (lf 1107974028415385612) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151126) (lf 90169483935758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1056889)) (node (node (lf 1812127763) (lf 1135024764781297750) (lf 1812127763) (lf 1812127763)) (node (lf 8389107765) (lf 141303216980006) (lf 8389107765) (lf 8389107765)) (node (lf 120960977617098) (lf 945838390623223830) (lf 120960977617098) (lf 120960977617098)) (lf 3424553)) (node (node (lf 50031738707979) (lf 9371765730346996776988) (lf 50031738707979) (lf 50031738707979)) (node (lf 696325) (lf 134149545607176) (lf 696325) (lf 696325)) (node (lf 16712081577) (lf 1108016358136594458) (lf 16712081577) (lf 16712081577)) (lf 3318163)) (node (node (lf 12416524425) (lf 9372080992216517935150) (lf 12416524425) (lf 12416524425)) (node (lf 122609439695047) (lf 76974001438732) (lf 122609439695047) (lf 122609439695047)) (node (lf 1684415537923154006) (lf 130850071887910) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 1134996725959720976))))))
set_option maxRecDepth 524288 in
private def p29522 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2861b186850d061a242b0834f010a07044e481ab1332027e050809f0b3d06ae0e28085011a1a143418689149e1a1c526867906c20d3c28a83051f021b8434f87330d7a274c0d589cf056e092c1a28323148308dc4fd41ab8d061a1c3448a4d00c601745208939049a06aa35ec0a31db906ae34486830d0a293c28a842f0cf213040e387830ab214e452487330d7a0c142b7835d01de03ac025804f0356256c1a28f15055a052c2aa4a438d121a0c2b9856906c60d841ab83dd077a02241dd8a4b01ee06747a68a43127226644e480bf02de2a327c5c2b90c4e058c7c4c7bb1f0f1e2c36a4f85849217227c1c08900413e0618281949eff043422d4f7d8d121a142cc4f7b8ab203ac35187868d831ba43c046a38d461b023bec6a70ef93de63cc86e98fae1ba27bac7190f4f1efc3d34f6b8d0e1a0c1ae834f05360a742eb84a30c313abe02481ed02122c0e37c8eab04d928860b28a1f8216055250ec1fd1429286604d8020942f13a47ac4a1583aa0782500c5fb1491272e2ac86291e661e124bfcb0f1d5e2c0a362c6a70d891ed61a287350d421ed4314494f8cf21ecc3144927850200d40f140618ae60d8c1b0806101f522fe351879e8e0b1a9c3824557897a18a22aac6830d0e287c3448a1d0d0a288433c856f0ad215842cc8597117e272c2aa8557096e12f42628a19142e253c238811b023e25fc2f683050bae195425487cb02ca1a7c7b5879b124e094c2e449cb8d061a1c50f8689143a1a1451086790ae60d8c1b08a0112fe071c28a83051ee619541a082b705721f2c3e989cb129e1a7c352879b0dce17240ca842d0862023450a892700c603ea500c6890d0a165c2cc86830d0e287c50e86791eea18a43d987b50f761a7c35086a50f961e7436a8a01129e07240b1804b1ed6249c7bbc25308621722500c6850d06288433c811b0232285c500850f05fe19527bac2b90566253c08c8a009ee70c1428a86290caa3dc63d98f6f8f9a1f2a7b5c57306c60d847b54f6d8d121a1c2c34f6b815203ea756c5d91d591d0e3bf8742965f1a1c3448584917f1a0c45e88bf06ae0d3c5978f698bb215ea36bc6a70dad3d9e34486850ae615a41b08357043e0f742cf4f6582e218f45674b2f85ce283c586cb2f05ba2c327b1c56906c60d5c0ce4f618a2a0c147afc1911ebb1b9c35287d30ca93d6e03e83b29eb30b7475dc1091d753b7634486850b2d1ef6227876b801a1dac3c986948d531ef435446fd8dfa3b741c44f57851a1bd27aac49907293d4e274844c9ea31a0c2a785769e9f14740ce4977863a0a9c1a2497392e60be417a897692e725cc1818988872b0d9c1ca4f4d869e15840df4f4b8ab23c0c3ea87809e87073c28e8f429e930d647a3c349046d3ce621a8f389e8b1d241c44f438a8615da779c2271de53d06148829318253ce679c83aa9e7f1ccc1a24f3d89fa1162795cf2b06893cee0ea8200837707340dd4f3986ce008279bc2dd04e13cd6353878c9e671a843da47898d4a1e242ac4f318aba1052797c5830be53cb615385fd068a3c0c795c7310fab1f5c3ea44f9877213e2363c7bf0d8d3ca66e184eb1b751c963e687249e4f09dc1a287250f9a1cca792c44d1e47061c3b486d98f521b62539ca7314e20d920ebc25d0612075c10f4af995ee2be41b24f2183a23c542b783648e4f1edc3934f1f83ae3c761848282837307340dc4f1b8db63c663c9870c9e2f134c78a4e9987663a64105416b83a2135c0b54f1583a205aa35ac6b50f7e1d52789c7570ed13c463bf87c49e1f0334786cf090e953c061828f009e17033437b8f098f521ada333c67b0a6e199a783c7490d221d541d9438f86ce0e3a782c67b0a76199a781c67b0ccd3c0633e8515068a06543998eff8f9a1b8277ec6810b8e3bee1a2879f0f421cda77cc7690f831ea43e04ef780360e523b9c7d70ee51d8e3eb87629deb3a6474e47139de20822109c6e50d461c4c1094ef39dd23bc674f87089ddf1be4364c7930d913b362768ecc9dab3b541c3474f8efe1d3a776c3b71dd73a641064ee980f6089c1064ee78ea2083434ec69d0e213b963878699801a1a5e34c86969dc70edc74c8e849d1b3a341c34ee18d3a1bf276fc6fd07163b7634e87509db71efc35a46f58dea07ba76cc49902b13b5e02486890d0e16142c3839703e20e1c0f58ed58e9e1dfc37d4ed3806a0082768c44f1d960e2a767c6890d0616e2766c477071639bc765c7490f7e1d9a3abc7a90ead3b2614782709d8f0a3c23b8eba9d8b09bc75c844c8edb1dfc3b64ec38f261daa760c04903d93afe11482089d7b042c0104ebb889e09c475cc76d0efe1c7a75bc041045e07ba75ac1ed0deb1bd4348871904e13ace01a81289d631c643df80450dea07b2757c28d15591abe3de86ae9d5b1a1c342846b0bd53aae3c9871c9d530ed4753c00d0eae3a963d486929d4703c4750c08501b93a7e73b81ea93fb17f44fe4e9d81060ed2736c0831cd93a6e1ab834f05c93a663878e978efe1d6a74ac081076d3a4e1f28e91876e3a3e1c58e8d9d021d52745c6870d06125c30c4e8985b609c2743c08500413a1603f820c9d071c3c1064e818f7e1d22385c7a90e1539fe24c845e9cfb08a47388e7b83de39e63848e778f7e1bd273ac3e5071539ce1148aa49ce301fc114820c9cdf041c2274e6d87ca0eda735c04903dd) (q (ReplayFast.packedGroup 6 0x27de27783b693eb2bfc584828d154927760f78697801a1a5c37d49d396260a34557496d809225b24e7c65f0f521e442d749c981063b8a4cbc00d1d0a1c2c349497f932e2a744bf829115f5271e3248ef9089d027604e86890d0628b42d28a2e8e231c44324872f0f8d26e61c58749801a1d243df868e93371a24343868313c227bc4f589e913ae17e42d18b2893331efc7a2499792fe0a3c1498a9e93170a3c37a497b8cbe16ba3a0c6870d061d044bd85f90bee276a4bdc6830d0e1d042aa85fb13ed1e3e3df878e92ef0f7c1db496d9dbe07ba4adc6850aaa282431c8a0c8dab18fc31e86d4929f020c74c4939850a07ba487c6390c7e28a23ebcef5041502762d485a701391f2e083844c8efb03fc0d0803f0d6f03340068ea50d6d17862f0857a8ee3097c07b474193ba27f44fa473f9cf2081a399c44504ce03e2395c43b0a3215da2e3c6810b8d1c1e22180f68e0717a4290865a8e030c14329412b8dd21f22092c12b00220492360c4c90a9210d42bb450f8ab21b040d841db85fe19f4121897703b6143a379c1c705ee05c40c844f1835a13c43be86f28a2712e4099815e83c300d40f041958396024428981948dfb071c180808f0329143e33e850f0ca91b9e2ec836b021a11ac22e46d58d0a1a0c1ab834f05ca119451f46d18dfa07b2348cb2f074e0d741b086908d9f176c74546c38daa1e2c38181f48d4f15cc2b783aa8d4b1e8c350c78b0d851a7e129843101d51a461008f6c8d1b042c0a94679838e3d820a2c1c9057213140a2815e88a71f4c1b1c78b0dcd08f62eb857a83b73dbc399408b9d36022a04fc09f132e262c0bd896c813f027c4dc816f147504561b3857a811715a404583670d0e1a143418561022a13ec23285d911aa08f42f685eb08a600840ed8f7c847b0d5c1b0821f1ef904562b4835706c60674341857306c20d3c33c846514761a3407b8f4d126626e40b78a8d017e02f476e8a2f0aae08f420081148d1b022c1a0836708060f12328c367021e176473f446588ca0b8432846798d0a1a0c4cd8997131618f4232865185b62c4a2f9c6a70de5119656782dd1571022e04580890681022e3448685011616620f3cefb0b91027e0b8816d138d022e2b4835706c606741a7836105ca022c34486850b2e0ef41dd8ecf047a155c7b58555013e079457f822d1521027e1ab8361043e3dac2aa834f05ca022c34486850b2e0ef41dd8ecf047a11942b48363033a155c1e3820f00de006400b800f06ce1a1c04f85f303c21184090839100c6056c1cb81e68aaf1a0c2ab897a83cf00a41c0873f0e821a3434887070d56194411481e700b62982328cb05156a1636170820a813f0d841ab809e8aaf1a1434189ff13f23d944f744658d0629ac53a8a8514de089c17089ee813f0a0410f409d8d061a241b1809d0ad20d5c04f819d13310d062b9856907ba3b7219ec6a10679027e34286830d12293c1828515038e19e404f8f5e867b1dc42324143860a14543288f710c4d027e3418689069e158404f812d06c606f44e4816d147a0d5c17441158ae615a41ee409f8d121a0c3428a4f060a027c34f87cb0a2a19e432a40e9860a1454073c1c70329027e3418689038e1a1c52686cf013e256c26282b902bd027e3418689022a28143d98687149a1a141ae834f013e047c5558a45097a039c1568555053e175c2f540e786ba2aac1a786830d0e1a2452686790c4e17d414f85551d5a050a04fc09d0d061a1c344857306c60d8404f893901f6017402f858c813f1a0c3438689149a155c52484b70f061bac3428a4f0a2a071c04e8679013e0cf41568555028e05944e485390ab206c407480e714a9027e3d986830d121a1c5268557149212dc1a087330d0a293c18281c70cf20d5c1a783450c4e17ec2aa814713920c6404f434186821a0c3438689149a19e431445578d061a2408a8a050f661a1c526867902961554156811f0aae291208ac6cf0d061a243438a4d0b7e256c35284bd148a045404e86890d062434487811d1dba290c01046a58d061a243438a4d0566253a2dfc2b3038e13140af42eb8f421c020a1c6830d0e1a24526856f0ac22ab42548a0081431edc368409f85d228f204ec6830d12027c2df890f121a3af434486850d060d8c1b0834f010a0bac11b8f4d13f6272405e8939013a026c2cf409f8d061a2404f895b02861a24341856106c60d741a780a08b7f1a24343836106ba00cc01582010b0d0bae34286830d12293c2b4856106ae0d3c042808705d613f454b8a3d0c7a292a0a1c143153a1a2434186a5150e1cac4fd8e73081e16fa395ca9d0d4a2a1c341868906c20d3c11c8729881e16e2352c6890d060d841a780bb044e29020a2c6d50d4a1eec314414382860d3c1b0823904422a7455086890d063b5c1ef85b882872a74341868913f616ec73941118da21edc35f40a1837a2724098829b0aa9027e04680a1022200c43448683121a1a14527890f0cf2008404f89990283071c28a83051eba3e02088c6890d061a1c5268141022205140a189c9133229242aa861f0bf62b2c0b68e9b14791b86353872a8d7b08b457f41ab8fae1ca2050c36106ba0d5c1a780a11e41027e3428689013d028601586890d06243448780a100420d8c34286830d121a1c2b48561069e043408a8113022206f42f9899913922b1c0b784fb1495) (ReplayFast.packedGroup 6 0x1a1434485990682086c5764341875a0d02353cfb71ece1e147d98fb7162e2bfc35e8a950d0e1a242c285730ac2104c75186a68d7b256c35e47859f6e1e147b346bd8d7a3b5a548c22d04522a427b3c6870d12161c2c285730ade0eac0fe8f668f0b1a1c34485870b0a3edc2b98fb30ac2104c35381fd1f8208a43c28adc9f831a2434385850b0e1a9c0fe8ad48d5b1ab43a847858d0e1a242c3836106ba3b5c1008ea30f093efe45f87dc9f7b021c1eb83c09f771d943ee4fb980ea08227dbc6890d0e1a142b9856f06c20d5c2c285990b2e161c1d583d703fa087a7dac07505ba29527d9c6890d0616ea7d8c19d0616049a7d7c51709f93eb626585849f570cd40df4fa98e920e1a7d3c3970b113a960828ea49f4b0cbc7d1c2bf05393e8607080db1f3f096407d409781c6025a5b3c03b008a2d9a7cec3e507653e6e0048e7a9f33077c50a820f04e61c72752c2db1d493e160848f849e0f0a147834f979dca082a7cac1d50af53e4e148810104e12b3e1078ace9f2306f40704f8f85022852560c03503bd2afe5608abf06c93e360ea89269f173b9410441dd83e207727c2c28f04d93e061398a149eff1eac37c4f7d87362d427bbcf330c513dce10781de9ee301140f64ee3820611ec1498ee295f700cc0fe83a715f53d962de826701b93d860198e869ebf07f41d385889ebb11cc1c94a87820a2a1a76aced50eb93d3e16d8a4c9e9b009c5c24f4596ea0b6c5cb4f3d804e00e434940b99d561a5205ac0b9001e02d279ac0ff0d353cb6015806a8e3b082c151c71d04dd0a86151834905413c8608282db1d9113c629984f09e3f0434234845c9e330a3c5b24f118b1216141658636953f2a7c2274f0784e609b273ac3e51e0e39d2785cf1308993c0601e83889df71ae43874ef58ed6112a771c045027d3b76149804503dd3b5634e82089d8f08b41044ead807a2d8a752c28f14993a6e37883449d33089c02081ee9d2339ec1044e8f80920e22745c7650f0539fe26586369ce73dbc3cd4b2f82ca00b40354b29853a0afc0a94b15844e082250dca1b0cc92bee0788068959f07c40ef4acb80860f9c74783b2958f1a6438f826c9573136409341dd84e6077255ac04707112abe23082730bdd2ab60138b6095570edc552c47307be0e52550c4eb07220e4c1ef8473076e3c4c3db4a9f9e263a7254ec0390d312a5e1108208952700dc07280250d261ac404b47cd8212020c3e64a8d85b62952543c2db04de082c51ec273041e078a50dc7890fbd278650d83889333266434747cd89d60b6c1db82710e421d723dfc65d0bfd1ede2758e6e8f53171c45f87828f43146427d479386423cb208ec10b023913c60e284f0828719f40a1478d8cfa3dca3c5c67f1f151e1e1b58f3c8f0b168451e477f808e27823bcc1c71e01051633f81448a27072428947018cfa1c0239ec6811f0918a633f86288c4b19fc3124193838e064a0c8c1c70321063e0e3818e8cc719ec33146658cf61992313c67f0c4d193e33e864e81df072c07740eb839603aa2e2c6810b89172634085c882c707240b1415f8392057a0aec1c902b905860e481608cab19f432a464d8cfa1932329c67d0ca51c5e39e87168e5f1e2c3bc46f18f161bc234dc72f0d351c8639787208d5b1cbc35646dd8efe1b72365c77f0d951ace3bf86b28ecb1e843b247618f421d8238ac7a10e291dd63db87748ebf1f343af472d8f9a1cb236dc7930db51ac63d486b08d571efc35545598f1a15623c1c7870ab11e063c285588e731e0c2ac47378f0215621a2c73906891a2e39b8344801b1a2c006469b8d360032347c68f001906b60e281ac835f07140d740ed839603b20d8c1c503611c0e34287028ee3074c3b8470783a61c1a0f0c1d503c11a7e0e5869e8de7142c3794a758d023dda537c36b1efd29ae0e78f4e94c30b0c78f40fb83a603ea07ac1d301e903e60e980f881ef074c07b419d839e06721e0c369078107060e681c0837b07340de445b86d6116a22cc36b08b10e4e1b3839287230d9c1c8445d86d6117222fc36b08bd0f161b483c4877f0da41df43c386d20f0a33bc6830ced18de343863683bf07540ef41dd83aa07720f1c1d503c506fe0e681be8ceb1a0c33a46738d0619ca338c6830ce119be341866e8cb71a1432d473383a61cca39ac3450e6a1bfe3db86fe94ab09c438e820a8e770d142ac8f350e751cc63988344949f0d1439e873a949b09c4106871d9e321c72525c40f0729292604280f10165291607880d8883b11dc274841d000e0024521c3b71e26113a20ec47709d210740058ed0883b11dc2748e90882f0424763423f883a157c20b423b84760d2c11f477d80f21df2368c0490da12906084844a8f3f10c42ac87870f421e7c7bb4a3f80863a423adc6491e221d6a51ec95b07ca2a4a34ac695001928be0118020945b2c241478b28945303940654a1b9d021c62506c4ed089927ce276844e93e33c2c0f746b98efe1ae24f0c47d071527662768e6e93a71a1434189e113e627c44ec863b13a62c12349c69300191dde3b287a10eed1eae3c987aa8f871e4c3e1411d804204740a949ff88ca266a4adc9ff12b62c5a35ec2270d7928161c58a019d021c224ffc3e907d62c524adc3e716351b564ad86d50d0a15544ad863b143527f60248ed51cd51e463d4879093f73a9c1db49f98102))) (q (q (ReplayFast.packedGroup 6 0x1a7c0d0815e8347094c0d481a3068a3e1c0af49c3839a26c40e78327063e027c5048563069a183433949b58bca178c09249878f021dd423f4943839a073c4da816f130d243e0e681cf121d24fe0e681cf03a224fc0b789429327264c0b689c2938b05b428a89c4928f07340e781d1128e05b44a04e9b82620aac74d81b0936f07340e7863f0c761a0a4afc1cd039e18e4487c95f136d1e160e681cf121e1e127e6c2291d4927de04082df09de27dc32f875a9f973edc0248751070d3f2658b8364962b01ec58a4fc7845a16b2796c0f71e5a03e27e2c079020a1a6a7e1c1090f793f0603f869a9f6f012434d46b587d208bc35a4fb3872610d41ca4f238622095410f45578aae08324f9c9f309da3c8a7c0c3c308660f127b6c36b0bb23e527b5c5530ce53d9e0158e869df3113477c86469ec7150c1e14a59873629627a1c47b1d75262e005800713153bee23c828d1d753bb63a783869dd7074c0e680da9daf074c0e6840301b53b56767806f00fe01d453681d3039e0f5c539ca7301613b4e01880b09d9f020c03f8abc8bdb18ac2f64ec5832206b437486de94e700c45394ea1817209c2705c3df01b529ce1ad835506be0d3401a8a729c0f00cc10d81e296630e6c3424b2b874e0e42593c06500d6110c3b849b980860f9c4dc4b2585762852591c06b00ca13242218364895f094c21885c682230ae42628161022203b2255c4af0aba12aa286c42b0a1a1e0258fc2b90c4d2c6e2a981c0941b041c5064b17899e131c1c94b1389220e52587c55b0ace10624c4c3c307e60ffc4c4851d09f5085610c821505dd2c3618687029613022420183c0960b10241e04aff88f2112a578c44301f12b965728af107d20fac7034af19c2a0f9c7054aed8672154c0df4ae5992e32441f28c9295bb0ccc3394ad587220e54030c54100c12a860f182c303bd07e601781f914292a5607280589527153c33a4a9189d2290a542c5430a92117a030c4c900c12a061f483b68d6b0edc35a80cc94f715442a985c094cf13bc3244a618ede112a524c07b0d3528b62cc859b061a27fe292865a93eb15340dd49ed8a920d92355c03d0022008c74086ab1cee3a3c02d81ed08e6056c142815493d70a34080869703d927a6087849b0bb6116a159c2b30c4d185e2a58616829f15340a783310379185e19986170ce5278e0ea8ed293ab132426b815493a7128c1ca49c98b96267c4d0c3370b71267e2e585bc9337146428f845c931302dc058825f01f125fe2e5859a8e5700fc76d86c7019a2a9409f406180c21caa360c0610d8115de0308f4286cb01842bb42ef80c20d92176c2ed068e0bba4bcc043070d1a0e34189c492bf05bc4c44207959e081a4adc3270cc91e164c689bd02da289a3a0c95f134205c44cf472981e2019a388c36303211b561108a4c8d9f0ae426286270d4f171c45f87b88d230a3402286f48d130b8410646878b8e1a94076468588fa0a4c3684683947205b44ca461f85ba293230ac49908bd15ce27782e1139115be0158a488ad301ec06545619d020e1a2abcefb01990d860408aa086bb020c775808a869f3a5c74e406180c2088434486870ae615bc1b0834f0b0e16141ae83ab047207f476783df15aa3b5c56e44f781063bb2232c1091d890eee04183ba88af07c47c043bb9daa0eca1aec0610d121a0c1b0834f04721ca411b4357834203321a0c711041907a6117804103d505360168020828722642d18892815b3dbc39c40ab94ea1a9434f406180c21a9c1b38f950d221a9a04ec3c70117020c1d940618156018434286890b2e02741eb808b068216643538fb30ade15a41ab834f05ce3db453081d9015a17d4367847102860e5430a84a313a62c3434486830c3e27ba0a1c357069e0b9c343868507723d8c2ab846513ce27544f189ed13d625e415984bd0c72050a056c57906ce177405683930722115c2aa40ad86ae0d3c173836706ba0a7405683b907760e340108741021e2cc44bf86d4815b0d5c1a782e713fd02ae0458af080c31a143448597013a0f5c1a086a71eda2a44044840301ba01841c840a980e22a4a04ecfb30d4e1a1434485970ae615a41ee8599015202ac051878506ce15e401080ad0436022c1a0820f078e15841ab834f12b613dc173814d03d210641ca861508ca02744e985570c3f168c4f441e99d420f7c5728b0d129d053634386830ae61584251861f072a05340f4495b9f661a9c34286890b2e15cc2b483dd0b3202a405580a30f0a022c2ee478586ce15e401085730ac20d3c22b810f0f09022e34486850b32165c2bc86a706ce3ecc2b9856f0ad215841a785d90bae022c1ee80a90156028c010810b09521e160de839503d3036420c408b8bae17641a086850d12165c35383d703d22c8c0458b248aab0eec01041e98d0a1a242cb83d70bae0d042cc820f0af21a9c1b38fb30d0e0d841ae8357069e07a4142897f1eda16141d3820103b20b9c08580210776119404e899a83d307a45878b130cbe3dac2aa41e986c20d741ab834f02121e145428af91eda07f401481f1160a299c114803b00ea1a5c0f447859f6a2a04045c65f01151af603a8a5486831a243428599041e165c7d9834116360f5c53d86bd16122c9c2ec8b2b163e0b7403a810914a91af67d986a715fe0a143438683145a27d4251861e87630f7c1d843419f66) (ReplayFast.packedGroup 6 0x1e2453a853112ce027c2e58674824b07340e881cf127a25a415c84c50c52073c0e981cd12321ecc3dc8f6f117e09d44b5858f14ea259a049c0ef025e074c0e7893f1286131415c8093123604940c589810c521ecc3dc8f6f117e29d44c2858f121e09d6284864c831707340e789610a66074c48d893f0572131433f81c30856141c4e54125839a073c04989610a66074c48d812f127e03bc4a182b9098a19fc0e184e3024a260421589ca824b04bc27181cd039e024c4b0853303a6246c49f80ef1286131433f81c3024a1ecc3dd8f6f0f1210c44c2858f0b26243c4b98654824b04bc49f80ef12860ae42628628812704bc49f80ef12860ae4262867f03a607340e1816f0a16247c092890f012613bc273818b135e163c3cf89b2831710ac04887390ebe0f32049c1cd03a6247c09781cf0c521ee445f8a751366163c2c880b5135e1d040498a82824b04bc49f80ef12860ae4262878c81df0654097835b039a073c1aa835f069a07440778275127e0ad40b7850b109e2144497809f0316243c4af83050c9a1f3c39382b1024a0a0457c42b1839a179c4d382b104ed0ad60978275039a073c0e8882f106224bc04f89b5039a073c4b083270a66074c48d893f03a2243c4af85090c9a1f243e887d5117e198c33285f50b4229d44c2857f0afa24cc4b74275825e074c0e681cf03a205c40bd8919104a209c49e892f013e18fc298831b031625ac17c864f0f921f443ea88bf0cc619942fa85a114ea259c2bf857d126625720c5c1d1039e26d2077c195025e158c0e981cd039e0d3407789470316063434089270ce6027c18d8931123a094c53a82750f4a1e6c7b7872505f20bcc15a899492631a04097894703a607340e1816d05ee24841298a750f4a1e6c5278f6f056226a42f28683138a1952392c1c3039e193c527899505620ad62f2897c84eb07340e7812f107a20ec497809f12ca0c644a381c305a626dc16f85e512fa0ac479f872504e9062e07781950c56062a0c6c1cd039e26440b689c0831707340e7812f0ac60d34339809f128e074c0e885cb0afe15f4036818b126201340298934831707340e7897102da2672077c195025e07340e788cd119624bc04f80ef146a18ac49d40ef839a26c40e7812f032a2334465892f013e14fc33d89c303a624b40e889571306070c129843114ea1e8c3d286a1031627342c18a23009e130c077818d0f11062e02682b501de062c527493b83a624b40e889570b9615fc2be89cd126701b4026893194ca298c32f8a5e925f158c1a6892b847a19ca493c62b03291e160978927146d1a0e09781cd039e1a0a0cacb2d06aa15ac32d812f0ac607340e7834d16160b7c0ca85a10b961e1427784ed12be2c74590809f0ce60da42ed8f9515dd1e160e981cf130624b451c8a35060a145432a8253086239cc2e34195965a04bc58582df06aa15ac32d856303a607340e7834d0cea027c4af8983125a28e418285150caa1f443e988bf06c629d451a86fd032a27442c98784925302042758fc2924f07340e78992924b0a3c454473b839a0744008815288a70f241da418f8b9616e2097c12f031e2b342298925124607340e9865d156e0b744d88649125a02f43e2873b15123a5c5158409157a3b3c1db49259fb6279a0c7c18f1589248e2e585ba825f158c1a68675025d1ea62ed849708bd114e229812e8c2710241e2445386be0d3411b8563069a19d42db845303a6073400c80da88a708842b1834d0ce619d45598ab7159a0b7430985b708a615ea309c35b039a0d541af834d03a2176c3088613157e292c0ab810915762a640248f5688a7074c0e687a8825f2b1409781cd159a0d6c1aa835f069a07440c789230bae176455b8ac9157e0b7408489b112ae28ec22983270a7e197c51a8ac3086212fc2dd879904421ba40d781ad00f604c452644bf84a6171a229c1cf130612fc4e885910b2628e45138515060a024422944bf839e260c25f8301011e163c51c851508a7195422981929247063c48b8fdb1599245e46588cd0af51ea600d80da8ec3094c21887a88e07197c302418f959a063c1ad835506be0d347ec83691f2a2ac235ec08707ae0f0a25fc20f03a6073c05a8a6d0126023c4c0418f86b60d541af834d0af2175c2ec8ab7157e13a455e818f041e249c558418f869a0d541ad835f157e042416e8ac9031e0f0c1eb8a6d1f6a0a3c559418f839a074400b806f14aa0a141488151153104be1aa856b159a074c7ee89310cb624ec0c78ab703a624c40e681cf06b60d541af834d03a20b7448f8923122e246c49989250a6616542c8850b064e0bf4494892f1d8a064421486e7025e04c43728abf0d7a1d8427483cc831f0d542b581cd039e2b340e98fdd1262196c49d8a5103860d7c0e88703156e0b7448f8923122e246c49585330b2a164428584bf125224bc21482810e72087c77f808d031d3f7656681d3125a3f6e16e8ab6927724ec5584fd9957a13a43738abe92770d542b58acd03a624c432d8937841e3e32494c9290c7e24da498c9310c7a18e44994931926218fc49d4fd782021a627eac1fd00c93f4e0fe81de9fa318ac2c24fcf8c56161a7c3c2270775256e1f4822d07751bce1b186f28e7708840e981cd07be1cea388c71106891cee06f80c1151106a629f895a8347068c21882530e760d140c686a11f0e)) (q (ReplayFast.packedGroup 6 0xe5275ccf3d0d2a1c2c75587009d531c2c752c7210e013a8e66a828d1a9917c632582730be139f60228e7c9d371c2c79e4e8d926e144273ec2db051a39f2739c045051a27720eec69903b92fe603f8e71008a3b92596c4a31495269e02089a6964b0cdc2db8a929643005c5588d35121e34e258fcee51dd12c760858b689637042c6294b13821633ba584c0411f89259e1468ac68efb00a4604426b81fa089c0d08ee90e561c220eec71f0e1e1bec00880fd05b62654135820f03ba07b204fc2a9013d0f661ec8966881b08b43be43fb881a0fec1b249b5936a09c254bc20f152d2c0e275876f0eba2bfe3db8473072a0f7c74a4af980ea2fe24d3c699134d2b5600b806092e7292c207849d12e52b2e1168f8a9593061c09e827095871b6c0c34abf874e0d8255ec2db1ce10e9624583a507252aee0d08f2480c30c6c0304ab5851a3ada54cc2270de92a1e11486f494eb00fc5244a658c3a29861998a9294bf0a443814a518746122c1c940619612100c1c880610729246e040891a947f042c66449c5821a271251cc3e7147d28d6085810d19e128c60858cc6945704346a34a2785ba08324cac07f1329288e2738f8902c1270e08689c2940704340858d1093e704346b549ed821634524f5c10b1999279e086810b19c127460858cde8e93011c3a4896e939b3a341d949cb8052301a4e2c10b19fd270e0858cce938315440de49bd80e61a6a3d2c96f1d962462169c26305a51c1e032870700d51c1638287a4937301cc34c49b7960607b2064cedb019126d60c386dd0e3d26ce0218f0f070d26c60238cd8935f011c1f5822d0342155a4d4c049007a2e724d3c70f162926760858cda932b0b6c105499382163312368c28f0da126460858cea931f11dc1c4498d8216338a4c2c03d07360e1a4c1c10b1a0526060858ce492fb1c843e3472589d60204392497584b20bba4b9c01712e50e2e23c8047071525ce0788ea301b625c619a81bc92df11e455a496b88ee0e2a4b4c55b0aca129a4b3c3db06c925962a18fae92c712641c9496188e61ee24afc3c5078215043d0495d80220e9c035430b85060c2c09140af839e074c0574947831206124a1c0471fad25061628122927f066409141179d72112a05bc117016d0f5601883db033202da1e8c3d107a924f61ff8b1292770e6c78049358742019a499c3c51f0227b2498c3330b8124be2a381ba925b318c63383e518c124ae62682db188d249e0e881cf0241248612c80f8923f0cdc33a491d8cba186a3e5c4eb0f95246e27583b49233040c57f490f88020f1456a83c090bb0b84738483d874612341c948318a2e147c1e1482781023cd2412c031024d1f5e04383f507a20f023e4c12702b6016a3dcc3a707251ed627580811d511ece25183928f3f020c105479b83e212fa3c9c2850c411e361388649050a1974310478b85be13b475d43d587aa0d923c2c4fb01211dae16f84ed08c9018603083c48ec310047de475f84b608da3a0cfc10edd1ce60908f1702511ca62008b2a8e4f040c02384791f822982392c76b08991c0603f8a868d17072474d46838cf61e4a33cc6810f3d193e0e587608c9b01f44dc455780f6155a314c04513d5185603f8ea4831b0c5c0c6409f8396027a2f4c07f1f99179e08389f28b2b01f4565459183921e2a14bc253052d062e124818a8a2b0af4592451181061f5a286c10b02991406015872889ff19f433c44e7898a2c7a271c10f0c2912fe02481ea879b1454380431b81123b5a17ec3391ed50bde19c8b1a85a710e407b42b58b96161a158c34b06b20a6a14bc43101d61a9425f424d8a02156c27f41e788fa0e220e1c4c10c4d06ae28d865a8347095411b41958066086c0ef418d85e60a9c345418b8b4e171a097c257024b0cbc11b40ef82c20a5c0d586cc815b151433a409f85ea093452740938a2a1952048c19501260494048809f06020bf418289d1140628e42f4859514620de4513409f8126073404889b1039e04bc0ca88cd119624bc04f832701de1e140e88957057213140e9892d0cfe070c05689d1049a1ed2056c0930122070c09781cd1362074c496812503a2255c07787850cfe0ae40e78195119a232c497809f064e13140d18a350a7e16442c98683144e145432a842b0159024609280ef01261e140978947098a0ae4048878d0d0502460978093038603bc3c2812505ee251c15c81d3039a05b449081cf032a217442d892f013e0c6c0c5818d0b1e16444de80b501220b84541418b8cfe094c21881e6824b03bc04987850cfe065409781d3039a070c0e781d1107a20ec4c1891d1282259426282b9125e027c29f812505ea0be41798975132a25f42ca85e9131a263c7bb850c824b062c0e681cf012625940978195107a20ec497809f0a7e260c18c80ef0f0a07444a082b9098a074c48e867f03860ac41268253024a25d40c686830b26193c4c68f6f0856144439c42b18cfe070c3da418b839a073c0978195012620f441d892f013e260c4b2831901de1e140e889410572131433f81c305a626dc3da8125839e074c48e8983025e093412989750b220632049c195025e158c0e681cf069a024c0b8817b104a209c092863f1256027a092c12f012605c40e681d1039e05ec49e80ef12d20ae4262867f03a624642b181c3069a04944b1842b0a0e18a43dc87bb117e) (ReplayFast.packedGroup 6 0x5c22b8fdb052203f403f82db149a29541078f8d15aa40ea51bc997144a11ec1488457002e2b544ae8fdb16ea35240138a750f5e1c0c6a74a25932e044c6a68eb912ba2e8a4cbc997144a115c51b8ad50c2a17a41108227163610044cf4a3795aa403c03d8b08944b115c089899715aa004407e8ff91ffe0b6c7f780411dd2402c3878fe10eda009c1bf8a41146e3d724cbc45715aa28c47f7900112ba265a395c1a10e55277623d8bc31481115e54e8b1d02262774512801108f62f0c520837f051a01140ee80fd002211ec5e18a4106fe25746b98b7b05ba2dac8168457131635b48048bbf8442267a512c95d1449277658e8a9d02260a3400889dd08f62f0c3db8bbe97870a347c24bbf8106115c50b8fd693bb0a345ed808312ba277258eca9d163a351475c895d17352c7654e8113163a2efc1488bda977f13ac16d8e0105023e34703820f2062307a58ec08312ba2dd40138039204e353a589c40f133d167e2c0859e953b044c54e89eb1ffa2c4c03f895d08ae2c7254ecbbf010213ac1b08a9d17860a3c5edc4eb05b61f345528eba978713ac80882db02160a047c68e07041e40c45f44bbf9ff228c40418b099612115e147801101fa009c01d86990df61c7c22b81ec953b3fec51b803b004e3be251bc3a702162dba512cd711d722efa4eecb81004e00e48138d86931301d45ed4973808a0a34231c22913b904ee0138a9c8227118c08990350276000c0148027025a03f416d89891812370c5c68d8f051a2dac1358dbd12e631da4c4c463022640d409d8003004e257416d801f003a03f45ce8bc9051a2dac1358bc316aa40bc2bd45918342061a1d2c721027104ee81a82db00fe044c23180fd0f0a3a846fa4113a06a007c00e813b0052009c1bf837d022608f456a8f570b220fcc1ff83a5002e0b6c17689570f4213ec28b8a24822740d409d837d004e00a4231824d02250ec62758f0b1235044e089878512ba36dc6e68a37051a0ec2089c2ed05b61e14089413b88c640d400f801d002e15ec2eb898915aa3f6c09d498988c6262407e807f05b63a844ae8a37957e36324c4c7852071255e1e1809107a60d922c8c9891685044e2fa8bbd17222d0c2758361032a381c2c18113146e255c2628590827703f416d807f1d4204ec387820d2077322c1168dfa827701fc36e876d0d3204ec01f8cc0a07303f416d807f1d42004481c870f0e3e1c046c9503980fe1b743b68699027600e45e84ea1808a0a34750503780fe2b2601c8f3d0d2a3f0c36c8eab159104e61388139030d40d600f801d0af6175c81a80271a7625745bf5035803a007c2bd85d708c603f46c28d4b16d640b46be902f18d12626008801707ae2622819c22d041940be2078a4b0b9618442dc502789d23be607e869b1f861d745554b6b808a0a3433c4a8781060b74750467985ba2a1a231c46316d6279c013810b0cf12dae085902f08c6009c014800301fa0dfc5b582df09da2db65068ef90ed219f40a086d903092dae7b5895d16e12c264ae8fec954f13a416e84f688c7042c2314a51845215ca4f6c083076d118e00f801d08c608f468e467992ba2daa231d027003e007400b902f0af6175c4f68ad51fb63d5c1ef83f307fe2db427680fd15522a9c62a8d2314a201e45848041045e0d943b787970d263f0c281844d0b5e16b4784853708c619e40654b6d803a007c2bd85d71a5527b600880fd13da33944ae808116da00ec762503187921442817c01f003a15ec2eb900ca05b010416e807b163d409e0859026a0571d643ae8eab0d3a1c02814c0371749409e67a8785803e007411e42e9869a15ac1aa82e90f0940962758df0a04728b40f150218df607b2344c07f0d11407e1708ee8a03b152c33a4ea385223a8a80dc28d052237da09dc07f09da0b844ec813b030d40660868d789a37043468d50178216348280ac10d0216347a7fbc079007e06847fb8694a027042c67c5011821633d27abc0171ead403e0858c46a01b042c669500b82163492804cd6d081e318a4d3c07b134d401e27682df158701e401f81a115861a52532ca650c3140160858cd8a007042c6824f858ece1dbc73b87211ee2115e22b8f84937300a44dc5001821633ca7ffc10b18ad3ff60858d169ff7042c67b4ff9821633527fbc6c9027d3fd60858ce6932f03f44c882db021601fc5b18c4b004e265a75cc0271d713fce10789949fe3375c5cf810b004e3ae46794fef802e3f6a75cc039002203f475c4997806e08b44cb4f258e1e3c9253aca3101fa29d27f6c10b16bd3b1634a86991d89045e23d81171f253fae03e807717a93fa66ca85d71b253f9e2eb8fdc9fcb3c0c0d885f38be61f827f1c10b1a0d3f8603f8f7784521a6437d870f1eed3f7e0858cd083bb03f40ee4fdd8c5617ba7edc4011ead3f661498eb68e270a043898f8c9d531da4754876e876313a416e83b09faf25745c14fcd88ae09b27c5ce1705023e341148713942a083c0f887129f1308a47bbc209159e07aa4c6c017131a042c54d890e9ed7042c6744f5792be0e521d8c0fd04e23aec38f84731d2e0ec41ca4f358c56186275cc07f1d713c9638f87009a37042c68d4f1789de0ed24aec1fd03c2044c4ae4f0f881e2caa0eec07f03b93c0616e8d4e94eb29d462e4ed788062caa767c29303d93b16755870f0e01298630e861914c2)))) (q (q (q (ReplayFast.packedGroup 6 0x7aa145c4c70c3907766ca8a1d1745007e0c181dd0516403400f801d047a3fe45188477147e0b7407e801700920a3c8168417142e19e480784db13d6184c7ef428b83ba060c23c82130df61eb41458d590f0a356c6a082931dba1c0c3028221104e355a145c1dd04261c7c0c180fd05ba3e4c138828d1a9a007c00e823d1a950a2633d867d0c85084e3a7876d12de0dcc48c41dd83061d046998d651aa20b740ee801f003a03f400b823d1ace0a4423d8d6d1a86285c26d8b6b205a3a845e38d5f078a358c03a840917b107760858cca8307060c14581dd00520a247b5899d0425077614581831fc61c9c14581831ed6084c809801f003a01240ee828f047a2c6a3bcc409133d1c9e14581830e82042c687428b851603f42f8c5f10e470dfc1bb87a48be301fc39385ed86e61d22145c1830e8200447088db11c8e3ae41408a1d17710a260858bee8427042c6954183948a060c10982e100fe13b407e828900fe007c00e80fd1322260c7db876f13b208f423b900284270b8403f84ed01fa11e402389d90ed21dbc36c870b0f8226f40c28e850b1a191c1218301042603a2144c02906fe2db20c1ca450ef20a240c182df09da004407e90051d5211344ec846108ee3fec2eb85f10e1a1c0438d87c10c8e192c75b4183948a1de4144804900fe0a2c27682df082e012407e8ff50bae060c226846106fe17c434a42778bae17b20c1c2df0ed21dbc36c87c10e4226f4323864904de09c433e82ff02820c841438277030a060c39180790a7e1ba40d84779948a0a24808804913020a2e03f84ed002203f4754844d06fe3b12144c07f05be13b407e8479008e39bc7ac8fc30ed20a2414580290db21c2c3e081851d0a163432382430ef126f601489bc948b1d045228dd10e82042c67d807f09da03f40228e0d1b323e34107858d0e1e1db477c8698948b0b8479e810b0e820b8427680fd00fe291466e8ced1f1a083c2c68a550e1e1c34147876d1a1a38642264a4589da1d0400f801d01fa005c6b68a45047a3792522c07f153a0a340148027149a09c452a8221044e1c7c10786dd1f1a061c6028b8918e6067c5224f3d82161d0403f801101fa36b46f18d0b1d720a345da8f0b94aa07f47b94ef986fe113275dc4610be13ade2eb862b0bd53ac66858e95953a378a70cc4610bae17c675587c304de17c43234d6d85223d0a68dc47b1fed163603f858c978701d40418bf11f7a34d25d5c1fd03292c8627684eb1c6d2b562768e368e83111c3a046cb808a1b2c34c499d84363e323abc4eb1d291d063ab8741133a044c5e1807f1756346c56a8f5707be2c8400080271c3208b40d08d6c9c3331c44ae8b50964310346388b211901346e0088d1b1b363e2c6e94bab81fa38546cf8e2512ba3e3456a8bab1fe2083c64b8027134d35b67ab83df0aae0b845d8895d1b49346e0228dd2816f0f5c10d80b71c0d2f0e3ab8741133a044c5e14be584c603e25e1c12d003e00746ab8d531ab22b5411e8c5f1aba356c150822d1a8208ec23d865f0526277c4ed8aff8a9619ba3a0c1130eae267400f801d01fa005c7ed8dd31b36385c4ae823d174e386423d8d53008a009c3a089d91c352a7e11088278cba248a3abc99d0226020c54f83610eae2c0c34e83a7175a2e1c7c68bb1041e16323abc4eb01fa009c01c8f3d104e1d5c3b78afe953f020c00f801d01fa35646ae84e9047a356c23d8d41153e01141bc837d1de92c8600880fd12ba3f84590803b16a12c8600880fd008201ec4d38699041e1bec0ef81f103d12c4e32f8340946b0884344499d822626740898991022628fc03f89831fc62574170810b01fa2d947c680270076083c7cb49f392fa192222bc1f11f4d09ae1138cb0822728d422b811305222c844f98d3700fe0b6c73e861504d636f41108b1318ed27ce51a829113e60a4400880fd00fe0b6c7908a550e32083c73b81df03e23dc24f9ca3508ae25745be8bc3010601ec4f98ad518c92f1e703819504e607c4758826c9787004407e8027027618a438f8fcc9643115c6c78a3508ae28ac4ae8eb91739044e51a8457022603f46e0901916422a74013895d178d2c8622b81131bed28d622b8113202a28d44e185e91e42185468d871f0442089c74b899f202e0f7c207840113f2329a365c47b0d952c7615e829c8d971b2c3b68ee302f2113a58dc10b1a592a7603f82db1d412a661eb8bd2931b009c5c94457953a115c089898d051a2c6c23d8b1d0f162f6c6dd828d008a03f400b8fdb15aa39f463c82db15312c7654e811308ae2c6c4c6847b051a03f400b8d3f16d6285c69c8fdb1a692c6e4c6828d002e34f473e8bdb1b8e3f6c6dc498d93263fd416d8f21051e1c6c5ed870b13a239c44c646c988f60a4434a8fc30d923aac09f817b1f252c261168688953b2c2454e845702263654148847b0f16365a584ca9d08ae044c58445ad8b8616b2584cd3d052211ec5848d391a7e0b743818f751f252c2623d82910b422c8450b8d3e953b115c8024a758216335a51bc6971d6d28964fa81bb07fe0e524cbc28f1d6d115e22b8113002e265c5128fdb146d08161028270946f28dc07e847b00222f0c22784db13ba0dfc146804503ba1af456a8a751d3201ec34b4a7581fa319c5b5897300ea2f9251bc95d146e39f475c8bcc946f03f46bf8b6b1b0d28964cb8a25146e) (ReplayFast.packedGroup 6 0x193e340864e8d6b01f435a41418cfa05020c5c42503151b1e030810913221b1c2008bbf178639ca363c6c712e639cc1138c788b571a0433d85aa8d8f01ec62d4691854222122f8c22700f639ca2aac3671d0d07761138a4c8307089c348417f83aa08f42068c2e82ef00d4577411783123ae2039c4010729018608485f100c201cc014802702120dfc1be83b102ee060c0bf811703b905fe03080730052009c084837f06fa0ec40bf8183986a36dc0ca81fd177905fe0c18bd882ef38cc616899d1b4d01ce0398061021205fc2aa8ac9052205dc03f82db14aa083c7c686ca8c8b042439283790f6915560bf806116da11ec14881770f16379a0bfc07302fe060c31585d700c2042479e89290aaa191454e8ba48c8b07f41d3858a8aab2a746cb4183821215520bfc07300c2042477b8b210c8a38da039c17f00c204244be8db71bda396c20682df00e630d20bfc1091d29018608485f10306042400f806102fe008c014802706fe1dac3b0891d03ba29144ee86c6923b2cf42068b9882ff01840c1891d02fe2b2248ec109142205dc6b68b9880c3060c1b4810900c200a4013876b0ece1d8659b8b89170a1d8473e8b8e8ed72d0c5d08b91081b0a345e3406186d2042420680610ecf075411e455589da1912030c5550e4204b400c8061144a2a745698c6f121e068411d8d631b211c861b4823c8aab2a746c5440d830604b408484471d6224743b38abb147d060e00f840d0e4207540fe802f142a1dac014837f06ee0df4140812d0542012c0c18f4f052215520c1c1090306378a3b5c281025a04247838f571d611c86206812d0542007c03f804b12c21c84011837f06ee0df43b583a703ba0a4445585548ed7042408b8bb68e430424206872116562b24201829102ee346c6374721821228440bb8d8a881b01fc1b48109081a008c1bf872103aa07f450a81df04e6083c3b5823d1c060a34546472180fe10341be837706fe00a4025810912c21c84520844d08e6136c3dc86bd18091c861b4812d0ed21dbc385872113d628243dc83a713ea08f442988d703422a62504cd8b18e60b6c77449eb93d60a3474449619c3236b2206c12d0212103423987b91d62175c315861d0c320ccc14d82bb057a07e47e78d8b0b962fba206c04b06d2042420681d503fa00bc50a827312ce08f409681091d62380c3b38afa881b012c08489610bae18ac5048d8b13d62cac63783df080210346c84a09821201144b38aaf1de927ae1b48d8b00c208f24b0c12d1c323ac23b3c109200d1b2e5ed8d8c8d8f365c6108f43174907760138023025a0a8436381dd05023652363c28d0d8e0b6c22382ed049a282427686c989d63972363c28d004e00a4011812d003e111c4b08ee308c20dec1ba81d50aaa39f45a28bcd010e0a042008127142a257c1c782c902d505fe0bb810908f60a447fb878b13d601fc59586c900722e920bbc47b0212011436586c90e3e3e4c0bb817f0d8e1d9c7374ac982123c2c03f82db1dae37bc2758ac9157e2e8a76bc2db00fe3b5c2768e049daf04245618ac9191a3b5c5d14f0b82122a7271ac3df133d2db66f281091c6a020475082df1c912586084828d05b639f4138871f0eda2db4520896117993b8e5798c0f1cfa021c4878dc6976f37946d78bb7051a0b6c7854a11953a37920bbc109008a3b8c0bb86c88aab0d9c59583a70aaa284270ccb910e5238627abc10908f60a447fb8afb1adb00e403f86c895f72a745d08ed71915291608484ed05be29145068d6d0ede1c84138828d191a365460f8afb17453d3e6e58c43179e3d0e0ea808702993cf654e8df09e0f2a74700414d86ce0532494c62b0102042401c813b12521c9438f847308c218747838fdc9df302047a7497d821225f454e8e0292fb13ac040810905be3a845648abf17411916322846112f93bde2eb84eb0102042477b84611fba09cc4b38de712fb0b7c4be4967808a259a77bc1090c8a1c940228de69d7309cc0944eb79f7a29c270ccd931cfa37126b1c22d1091018600c80609a1f15243104bef9cfa36aa5ecc0271b762f045dcc28116f307f40f04b6d880204242268a4109b611cc77b83c4923b380c5e880271539191631585d705be13b40848a0d0ed61da43b782730f821c8413b82710c960a1448e864480e700a40398ea0963701cc09c89bc95770224201895f143929d60138b94948b0b7c276810900f22aea4bec5d71fba3adc139864b04de25f43234a3f85be13b4084903716b128c61b48f82943b100c1ca49eb991e100c6f34991811201822d6c5ad0425260e1478e989303172c2c240b78022005c05b496f88ee339a3a0c15b02ad115e75487b6871301242258ecb0711084e0248e811cee0e1c22b84be840b084c2f686fb0e3e081473545ed8e46011c23c85ed1de9045e16d811683070a3416d811704e236bc5db871b03fa1c2c7f981de803f007c3a0818314e91d0600f81831aba007c0c18d3f0e82004407e82130df61c7c4b78d4e8c07180c1cb86230b151d0600f81830e8235a200fc01f004e060c008898113263fb480681fd1f1d260600f80270052060c3a0837f06ee1e946998b7917562fda4b7c28d04da1cfc13849198bbe16623c2c0490452081a39fc27304d22854393c1f11d81081e33c827304de1c6438d8e770e16081c0f54679942a078c0f8820f0e7e)) (q (ReplayFast.packedGroup 6 0xeec05183d70be20da40ea80df039b15ec2ed82e881bf15d42b883ab1536011c07f868f1cee1a6c3a881a30ac6074c0e684ad053e0e6c52d8a631dba0a4c23e877f04423fdc1ef80df14ad0a7e54d81a306b60d3414f89448be3028c0ec80230052009c5388fd314a50ef61dd80a306aa0d341de86091dd62a241dd80a307ae29b40148a9b156e04042f88ab28c13028c74a83ba8ad715ac54d458d805e3f4a2b5c039007e295a1d2c4ef0ad508160448b0482731a6474140b5953601140238afc815f081434940a381460eec0578a7d03a6073c09c40af815e028c54d81011daa00a456282db1d422c02057cb0b01470ba40868355069a0b9c1dd83a5015e2a8c05a8a6d010e028c5584139810e3b4a05ac1d3039e02d4541808714e502d654d810106d6024426d81d3039e163410780b502723a1411086090e3e1f147c9826f0c8e29fc139864b04ed182626d8a9b03a6073436e859114d2022406c4139953604040488ed509b60744387870d0dba3aac2c881871e6e04e453481310d32022440a8a2e8b1b2a6c08080911daa136c0e8858d14aa1c3c38686dd1d56061c09c8131027a1a644a8895506f611444a940af87763b5454d81d3039e2c4453b8ab7010e02d405780ff041e249c52e43a5821a0d541a682e714262a6c0808ed515460e940148ea115650e96046835506be0e94304821e874b2a8c0488ed509b62a6c2ce864b074a3e3457b43a58202191c3e287c70dba0e944dc4aa985b626ba551c2db05ba2b3254dca9b0346043400f8aa28163010c34c40af805602bc0584a9b83462aa43048a9a815f076405740a38066028a509c60915ad1cee00f8b068163074c0e7802b016111565618ee88147074c0e780af014602c20d1c2e90346284c39d845500262a3e1b5857a9427068c174810f039a073c0e88a8e9377089c30a49ad87ca27324acc06712973cec2c540b9817209ba174c56305d125160e681d1135a252c4a2813d12b126b64dd8a13026626b24ddc135026226ea74dc5db0af52ba658a8ac39cf23a62555c2010b112a3e0a98451024515ae07f8ac283b30d542ba856b069a028c1ee8ae9014615ac2ba83dd03b2005c1e285630ad6043427d49279d3616320ecc35506be028c10f81d90c1300d4140892683b32aac1af83550146087c0ec8a8f0ad615d41ee83690b2615c41ad8f950b12161c1d586370c120e52555c56b0aea028c1ee836906be0d5410f81d5069a00841dec3bd15553a561aa834d15d30ee45554a8f81462a3a570c227097d2a3e1af8355043e00bc0e981d11fa9028e10d80a292cf3b942c6495b8202259a051c0a307ae2b821ddc5630ad613f40d1c355069a2aaa051c56b0aea0eb41ee80a30b26086c10783c7069a256c1dd81a30b7a0f7c5698f87151d0eee2b58575075a0f7405181d3039a036c1e385750ad60eb41ee80a3041e0f7c574822107752ba60e981cd01b1256e0e981cd06be0d3411c80d9041e2ba44ad8a8e95570b94048444f9556113a744c54909513a1e26d86e69cdf134422d4e37899a134c22d4e31990a32241f28c829c330b8416e8d309adb0cc40aa81ba9ac705540de4d618c3a19ca68dc3dd0a4a166256acc311abe2b547184c31986238fc2778d60986313ac2748d6887e30e141f845c98dfe1e742e44c2d9f7e1992407c5cb0b11202e04380209013202c010880904062032405c80b0406203a40bc815102e00820efc02f03bd1c1638281f492eb0cbc4ba4bfb84be087a428c84f10a200825f7c259046d1dc60528770947f029c51f418189d60602512c44514492f6e1988b1c97b3021c28642a385b60a8c4ca4bc7820e1a625e1c22903d52efe2e68a2c976f3c8403f80b8964f00b40b28b2696db042401289a6936f078c0ef827303e226da0cec121024e148c0ce46d188ee1b422c8c07901fe16425a2cc65194e13bc65b4b35964234fc69b84e91a692c8679484ef09da36ca57dcdc91a7213bc6da4ac99f92106a55dcdff1a9213bc6f54ab9957237e46a384ef1bd12ae655c84ed09d2351255cd0251a9d27ae41889ea955f14641dc84fc953335240d08cf2951b338c6e3847d1b5529163c7897a948312ac25484c90721270606c89c101b928fe293819c94730abc3984a298aa2034c0dd47178e2e1f82512c26701ed2846197825b05dd28262e583118b36165c18885210cb527ae263893293bb145c263854106c925f621c839092e710d421b858492c30074009812692532ae42f7445380ee114a295c1990a55247621e843b0b09246e2c588d78b0a099479d47b786620a72320c4e90c811dae3db8f1312351ca616182c70b151b1e113822d1be508167848a2882ff1b1c394820506d21c8c014802302060dfc4ee817e8e531b1c081840d0ed60814013802900c21ca459a476b8d8e040c03082050006008c014840d008a2fec114871317f91b1e1028723040a00a4030876b1a661b1c2008eb7121d1dae0308d33003e0814011899100c200a4013837706fa2dcc11d86c706d200843b583a707ae235a3b5cbd3074e089c44446c7810e2fc22f6c1030bd905fe363876702fd1b1e2068c3082ff05fc7224205840a040c363806f003e0da44f146c78c52259c0f8827303c1081610280610d8e34ca102c28d02060812345c31f0d151a0e29b86828ec3041477c43b1820e0ec2365c07d1471) (ReplayFast.packedGroup 6 0x3ea0a0c01d0482095428c82ed03ae15e44cd806301d2039c2f585650ab6140c0a0884311ee234c483830102e2064c10182610dbe1394224863f0dd223fc48a860b095219cc17e812d062a06b442f41418282090412a82ed0aca156c417835504b9098612a85650ab60d545ff41d784aa1464120806303ae220413082ed10f5098643e88290c7a0f3437987d284bb097461582db17fd097617082dd17e9090603181d70481039e03181d701ce0906293859c81cf090407381d501d2004c00e8123058a0a0c18382f106a60d1c03181d70aca156c12a8519120e21f446583550cfa140c12f87fb011e1bf41b187d304b9097e0e385670ab6140c07d816500ba0a6c0de8871116a216c1258317055205b4388425d8ca60b74613425583ae018c2ce424181ce018c0eb883b0a321672073c1d501d2004c00e8123058a0a0c18385670aca156c2bc801909b611744ab8b34812b35bc6bb84e91b09018e074801d00260754186852900c6250414140638af203a400e851b08ba004c292850303ae0c3429485e504f60754091806300320f0c59a406390fa241447a88e110760c0425e8095038e039c37186e506c63ccc45f836d11ba018c17382411195018e33f83150696018c438824b056e0d12031c0631e7509060e8824104aa0adc438826304ca095c3fd8903112210ac39e42558cfe0d1431383170bea0a7445a41d784aa195c0eb4255861203a400e801303aa3c741ac82c5127e087a0ebc30901d2098426d81d70a560be20ebc3090aca156c0ea81d706aa087a0ebc0e903ae09842c9827504ba095412f81c70af2007426d845d0a06050447b890b0ffe225c3408431067a23fc2c4890b0aca156c7e780ab094a03041c688f084eb164c293826109b60c242b2855b03aa0d545fd821f0696095413a426184c211bc2938519107511be184857901d217ac17c8199106e20d42cb857d06da20ca130c57901d217ac130890711ee146447285970afa0db446f42f983aa11ba130c14103af0c242ad850303aa02345fd821f069609041ac825504c20a0c32b85970a4e146413a81d71206241c3fd8891060a10c432a87d1117e171c2d085a50cea24220ebc309011a075c0ea8bfb043e0d2c12a826106b20a0c32b85970a4e14641e9827501d2004c00e81230af2266c17c84ff10ea23dc44b852111760794309433d8a5e1124259833d0f01184e2bc801d13362ae2290c8970ffe0064158814b028e23fc06c885f089202f463242f98af200744cd82f884eb20ec42187e5105620fc39d843104ea1f4445f873c81d3075428f852101d20234309830908df165c130821e81d311bc07445238096058217cc1d5164103a60ea811f0a2e192c29185210a3e0064418801d002616741848f1d06920a9416382bb05f21dc43a2881f104603a41b187d3079a18f43d2c2e7102d1dc6482891101d20d8c3e983cd0c7a0b9c4684745898a1d1436089068e8b156c07486e30142057c09681bd0d8222d4098885a8d83075459a42f98a0620ec4218803108220b439d87450f9e194c17c86c08e8b13142b2855b1e6602840af812d026a20e425485f50c4d1cee31e86c185ce20ba325c5791e3d184e28f85210b39182615b86268be3094c076459f8c2e17022bbc3951f66150c0e9409b801e0594593809b00c915d67aa849907f515c60418075182d04fe02281ef1dde04fa2b5c65f05c208a41a04563821605940a943fb88b6259422f43a186ce00ac0ea858d03fa257450c835f874e01a2196c35105860672053c55101a610e45148aed037e3eac1a3834906960cc419680f901ee2884053808712461062101cd7b05ba3552053c43901f203dc08580a706ce278c1d040a7887203dc08580f902ca00b4096841506d2029c286835f02461dc42bb84cb0406205c0a288d084070fec4048203028a21fa1d0c165005a042c1d081990242048c237828287f720340a28894814f0eac1e180a702450f6645788b100410e860b2802d091a074c1d0897d12690f461cd87a4877b042403e83e715210eee76f84be802b004c00a857a80db01b44ba43b580da28421d5c06d13d50d96036893286bf01b44ee435b80da2b221aac06d07b10d3603683fa863701b41e842ef80da243a10ac06d04290ba60368b22853f01b436041d980da3d420e9c06d06c9074603682ee839f022430941cd9c0e065410d8b0d0b3d068e114813882ef1a6438f8f9281bf0b7409c40b587ca27e2051c4e9076902463f781e50fd501b605a806d0776028c1aa834d05ca0e441dc8090816b0e5c1dd80a307ae17c41e38a9b077a03fc76a806d06360e9c2b5869b0e8a0e04230836901be004c0bb80b50af5037e0e781d102460434089873a816b1764174406d8146076406f8ac101be07541dd80a307ae01b453c83bd03e2073405a8b1881bf01b456d40b5953603fc05a8afd13720a4c810406d8776028c1eb8a9b077a03fc76a81d903a6074402385f10d361a3c3a88e7701be068c2c6829f072e01b40f88af315a60a4c760429f9536011c0f38af283470eec05183d70be22a6c0238ed503460d6c0e9834d03a2073400985790536019c03283970b061874239899881bf0eec1b4857106b615d41af83ab01be182414f823d0c56252a14fc5750ae20eac0d18563095a296414f460981be2bba0e6c3bb06d2073206fced5077a))) (q (q (ReplayFast.packedGroup 6 0x1e8c3b186a10f120fbc1e580ea8a4f18d416582cd100e0b0443280630af200740ea81d30a4218c4293839502aa21bc1948ce70bfa21dc2a2845f05aa0a3c294ccfb08ee33fa293c6350c620b2c16682c10a4221b403181d30a5a201c432801d06b20d242a6854b0a820544423887710e204c418f852710d215f443985b90b463494680828f19e5149e33d884710da012c0e48019072e130c02784230b121fa439980bb01c206c411c86ef0dd21bc42d087650e6e1f7c0d484df07dd148603181d30af20764687880710ca018c00e81d503a607642a8854910ee0544186886f0a0717f467344e5887210d43f484bf809e21a2254c291051a2e8a252c8d908861fda237c051103110ae45a88a504d2232a1e6c04f0fd10e3602680530fe50e2e5b88b6903262d7a1b1c27503a50cf61c28ad48657219402988aa8653219409a886e861b0c34459813110b10c36099813510990c0e0ea8b3511690b566768cf708ee33c2167c80703ca20320dbc879014a20b20bdc2d50a7e0b6c16e81ad0be6198a04fc01d03aa027c2a8854902f606dc15bc15919cd06de04f82cf0822150c2a8854902f606dc2bc801d08be0f7c14282b7045239843e68d7e859f027c2a185510a9205ec0db801d059e05640a982b7057e089c14e832906050b3e0bd8264856f00741508153052e0afc14e8329061a221a0dbc01d067a34140ac815306523e8a0bdc09f0a9215442af80630aba07642a183df025a011415081b7056e0cac0bd8c9b1c1e0cf420582cf0476155c447813d11090cae1138229194a102c65d42b7836e04b41508579003a027c2a4854308be15442af80630aba076415b828d02f622cc113847919690ade0db8579003a027c2a4854308be0f7c0418c9b067a388411382cf1dce0e2a0dbc579003a027c2a4854308be0f7c0418411036e0adc19e8e211c4e0b3c1c582291dcd0ade0db809f082204b41508579003a15242a1845f0aa2157c031855d03b20a340bd88b3045211e473041b7813e10442ae8063069a15442af81d90a86383c721822902f5027e2bc801d013e06dc1ca83010656151c2a981b508be0a841b1828d116622bc45a82b7051a0404041847907ca35e473082db0daa17021b1c09f065606d4132432b836e027c00c80e1052e099400c809f01c20884180808302020a34526830d85b60b746c3430183aa368a0dbc09f003215042a6854b01b6038412c8221036e05ec180833c82f704b4150808302020a3445a884d117a05ec52643018656063c11c41b78a820bb40db833d1a5a361c24a82db1cca13ac46541b78a82064c19e8cd505ba125446584e91af1027e04f81b70a82152c1808221047616e412d8125046e0cac18683630326359c24f8cd486c7392424f8d2c861b0c3419ece2f0326356a186c28d116a22f445487610c7e361a180c1b70a96027c2e0830d194a326c65d849f04520c02186c1b70a96170404f8227111a0fa47218e27093e0c0613282a1051a22120dbc09f0af200741ca8ca5044e06dc44683e91c8617042a28e4908be22442748e3c836f027c1ca8ca51c1e06dc1508d0d051a0c042a3884d0342359a180c579003a117c45a82b79c7a13a4724409f8af200740ea8049056e088411d85a1061a06dc19e83e7013e23a422f830108f2339a19ec1d518f90c3611d84730a8215342a585b904b608dc195830307ce1b2c42b88f3118a05ee31f817b1b0d0c0e661819318d506de11d83030aa606dc184c75f0b710c0671083010606067c2ab82db1af10c0671082a10602347a04fc3e704420124296808309b615142a384f7076e23cc14b885706321d543ae867b1e060a8476d8e770d3a1f8445780cb097e027c58a42b78af2007418482270452326c65d85c114f6152c2a282b71986117c62b82dd196a13a477d43098af2007444683e707ca32ec2e0854b0a8a330c22f889109d232d217cc579003a0be2183c579003a119c22d4303803a054c14b81590b820afc199829c86030a3445742f9899e132422d42c587f2074a15bc01d0032054c0ac8297057e038414e893119750a5e00e81531f4a056213dc579003a116c2a0845c84eb15e400e8491072a150c22f426583aa339a130c04f009a227c2c1886284bf089c114829684ab00740098019119605bc42842419ada06fa031c2ed00c5075e46a85a9110d018e03184690032018c41885170d82066e465819983aa3864130419389de0b84465406380c6007400981290332066c293852905f216720a0c421075e0fba074c5cb0b2d039e1d387b2811f0424137406383ae095428c82410af2018c07480e70bd60b1c2ad801d00260bb40a0808d032619f4181827b056e09d4132863d1076023c3fd82c502da216c0918aed0672034c068867504be17342de42c584aa14640c9827504ca18f412084ff1075099612a851905da00742bc899b11960f4c360426184ca098215bc845121223540b8863d04c109ee0c982550a320bb413a863b0c72232a13ac01d04aa1464176857913360754130826511960f4c59a426583aa0b6c6d2426183aa34fa0c9c24104aa1464176806303aa210c469890702e2064c48a863f1a7d064e03180e911ee095428c8907003a090417685791336234c42181710406112447f81d70282023c3ff808d01ce17ac2b385650ab6182c30b867305fa12a41a5815102ca) (ReplayFast.packedGroup 6 0xc0e44688ed0b4a23ca173c54505cd0bce031801d0026196c0908a3f0b2d0b96031801d00260b92173c45f05cb11c40934269803a05442a6815481f3007407c8b9709522d8c0da815081230634319801305960b340328ba1059a004c16580650156018c31a81d30c6206342bc801d00320b041a883490122036c173854d036a151c2be839505ca0f1422f838b04c222bc45588b3067a22d2130c4a905262eba048c0eb05823d2404882c101d63d2416782cd0596098400980650156018c31a81d3031a18cc15282690afa0bcc44280c116b10bce12781e51112130c361816284d30b3c2de82691126079445b42cf915e0794446426983aa09a444285a7171d09a600e81d503ca2e3c2d188990a96154c0aa830d09ca2122130c2cf1025063605580eb00c60b2c16082cd0c6a074c130818d1026206c3f18051103215f441082e71e920b3c13442e780320d641a480dd01b608e42a985b884d33d242de82690b4e0304644418d8156018c31a81d304c203ac00e82c1059a01341c687ef0fee18c42be87fd05ce152c2a6818d0b7220040a887e71e92168c098826903ca33ca173c04d0fde15e400e801903aa0e540aa87f9026a339c2fe88010a8a154c22f80db05aa3d240f2826884c30d64055804b01f20984075801d0026006416582c1059a0a941a8834906520b9c409881b084a0cac0708805047207142d087a504a20c5c1798efc85cf0d64055804b01f20ca42e1818d01d60944130863300c615e400e801903aa0b041a8834903920b9c2a9854701a20b941e2845f0cb60bfc1818b3511d623e444889090b4e1a0a173c5c3031a03ac128852d017618cc0318579003a006416082a506a20d641a480e1047216842dc85450cb60b9c1e2845f05fe0c0c0e48681003a004c00c868b10ae214421283171df90bfe17982ff11a50ca61ac80ab009603e400c82cb05820b341a483291026208419583cd01c10cae2bc801d003215342a380d1078a117c40f82cf15710ca631883590156012c07c80eb05960b041668053065215f419584a5026a04c446d854d10a512961c88579003a006425280e1111215340da854703ca236c22f82d4894b0d641a483cd8b9608e2194c579003a075445b818d072a055447d813519ce17f4486854508be0b541478cda84c3012c05580eb00c60b1c16082cd06b2204413080530fda227c07c84d503a60ca42be88a6865314b44508811113600741ac83490b860944212818d02aa228c09a8329110616f40f285a719e50ca605d823901a2168442585c7063e3de40d8418d80320d641a4854b0a9a16e411c80e08157063416583cd015611142c440ab859a0b1c165832901560f34160889b01d60d641a484a5073e08e21e6c2cd058e0b2c19480ab0582226c20f80eb088611043f688a7049e0f34252c7ed1142006444180dd03ca03045a743cd86b20d247a4823901761684343432980260194221806a831b00640c683291e920f34221844101b616e431882fc879b0634165839f8b9e1622194c3cb031909a6406804d0fd5063616682cb01d60d641a48239058209a40c6855f0c6600643188677079a0e5c221843b073e03741e08329094a20043f585a91bf50ca6026881b065220321e6c0190b120e44222843d071a03741e0881b101a1f8c194c0c11c6109a6409832b009a110c3f7418d859e0794029804d1112110c3f540ab8abe03ac3198349174202ac3188677079a07940c640ab815615b42af8633003a006416082cd069218c42e783cb1e223d242218d6301b502ae0ea8521031a02ac5c3418d86b20d241948899031a08e2055c01d058e0b34009856d0abe18cc16083510692182c33b85cf07963c447a4844301760b940ce808d0a4e09a446780ab0fe1149e45b80ab0fdd14863198ba10abe03ac1a4822103ca0f3430583cb0ced0f36160832911790f2e2e785bc865318cc0ea80eb05820d641a4818d04722e3c194888d115e07945d043298b52168c2e98892831b173c2dc40eb8c66018c00981d505960b1c16082cd06b20d2443183cb0c62164c290886d0652157c075818d05d208e433b886110ee16a45c743298596148443686310c66164c1e582cd100e0724160886500c6007400c81d5054a0d640e9852d079a15f44398681084a149c0aa886f065212e467381610bfa1b3405088770dd21e042a28553078a21c44238d1509c20c7c0d6452790e621b44038865003a07542a5854d10ee16e40a888470b4604c46808cf3051e339a1e6c52d100e2194009806b10d20f34261854b0a9a058c43b88470a4e1b3419081311e5a1ba405d81b08a43164c16582c1059a156c290459387960b2c00982c1059a132c26a806b0799156e21a852b886e1622293c7e900260194436880710ca007400c8151108e036c09884e5817e2d221e6c807003a07540aa832916c10f2e31882cb059a201c29384e510da157c31a82c710c60b04432863306b20d240c682390cee218443b85a907961624434844507990f2e430886d0032110c21d839f0fd203741e080c115ca32241478cba831b201c0e4886506a20d242d085cf10e63c4434084430fd20b9412984af10ce22fc0c640eb90da157c20f88070392219400e81d50692055443783290a6a12e467385fd10ee19dc2d085cf0b7a21cc7888f490d02110c21d80bb0fd221ac12984af0f32)) (q (ReplayFast.packedGroup 6 0x217e266885e90af08a463743bb80920eea0b8c0db082205c23fbc4330836030624581d2817b030442b87f7017a2232427c84f0fe202f444342e9845a223207ac1d3099a03dc07a826305d1217e263812290a7004c425c729024d12b630584ac8e531ca448d4849851a0a3c5114847860e074a422c33909b218346b147e3839607243f1480789ae1612282c01904663d921c6c505071912fe2fa84d910262042055c0ab0fd212fc403484381a63cb211bc5bb0b720ff419a8435046e095c2c4484181ae08ea409c3311f452046409881111f9204e40989010bf222ca3f5c3350fd504460268110907f0754131805d0401096e12d8238828305042838e8a9077012c237480587fa006406e84450b7914be00c81d504ae080429782368fd7095c11c47e7900a312a060c7eb109203043f347eb818a02fc3f5483999de0f9c625483783aa338a41accf7044e315a23dc01901b210e407042d585aa11ec6f284791bed11ee23d847d1bbd14a614782930a5120ce681828f1a5120b668f828f19fd20161148c5284b3006411c823b04b2036a3f6c7ed061a2012406c84902662032415c58b0882161a414c82b10523202415c227045a375a414c229192d208e663828f19a920861498e2a903323542fb88d0902717dc2fd88bc9023244c2fe88b886070e4c26a83029013136c7494803888a16e2400c09f1a2d1ffe09e82db119116a61c984d70605169e0148c0e83bb01ec0ee4577851a3652181c0630aed09561fa83f70475050e18181430b52169c486417187fa074a0b6c25502e205b442d47fd8032106c7b1823e835319940d4853710b11fe63e88c868f9f24ac3e747f386720382151c10505451fb60cf8473061a04f440947e58abe0f723e9c5190a82074a3e8cc5d1902018462547cf98a2314c625818d189d13e628c854309f11ece6868d1707ce315a2cdc5fd0b36199a1c7c497071d1e961cd8e8e8f3b27cc7c947998c1a2b72395c0790e551e0e319822d148a1c223c0c5db08bd02de043803303aa02dc010477f807a0e6c1f28fa88ee311847594745804e00a45b1874517d11d862e581f11f9d1d7e1408eb28e8b2eac66c473d810a03c44e0473b844e2c540208ef08e5b095c19782388e4f1c9c082810119a11c9e68080ff1aad17365e18e790b991c7614781ec8dff059437f471781b625c406e471186d63a6a382c4771da1199e2fe86668dff003c033450f8646143a37ec0ff17f1199e19086668b37166c23f46f38cf614dc2fe8f4a894f157c2b684a68dcb150c2a380e08da7128c2ed86d313d1079e02381e68dc710d422180da8dbf0fdc1e046d587263a241c846d39f663d54087857509c601cc50e893d09e60d6a0e3c16502a106060e381c503010b1620582c48d9b018c1c98fb313aa074a2e9c4390ba51b2e2eb862b0c39112e23b844a8d8712140e946bf86fa0dfc1d846a58a8213f2351c27d03a11a2e5aa8b4916a201845a54687850211ac2ec85ef059a049a341c2dd0e3919f6041807f15f119de2b68f308cab151c32584fb049a022406b85190781194e03e8a808c97151c7d540c980e200dc07280c90d1d18f60cf847302b1145e0088423892e117c1a2c45b072a3ecc2a18517162e074a171c72d05c5064612582fb068905be0b7819080bf017c211428b89aa18da095c4d10515024e09580928c6b0d1c1a982368c6701ec819463187ce25e2309c36917b117ce2ed845d08b613cc24381d28be301e40d084790bcd17961f585e3940225e22e9c0d51241173e12b8f47040117361148fb88b930fa41e48f5a8b8f00d47c7459b8eea1f6a2c9c2850e4d0c2e185812686b30d4c1ac82828ab73ec409143ab87561172297c0f301b5149e1ca8fb303b114863bf847d0e9a1eac52f442384b22bc2179c33905e50b9e29b82e68383051c0e0416b80be05aa172c42305c9143e29f80c50b523f92284cf030e2e08c2272c31f0a7a06c225ec543083112a619b8672894b165c791859a81d3195c074446f895e1a9416743438d7e1a8c0508783068605821f8c08b01063a9a182c5d908d629ba049c30501250f362f18636856712f4159438d889214bc4c3433d8a7a143a195c1d3069a127c1ca42cd859a136478a4329828e0bce2a981bc85d7147c21d81d285cf17f433142e58a6a0fc2167c4310be10b2e2ed849308bd0b1e284865484c31b1c643420d8212041c6a941b78212041c6ac418d87ca08a427b418b81063a420b1c02700522cda090cf8109320bbc20183ff08b220c41ad40eb8c92083432e82210b810246075855d0c6602442bc8549003a150c22f82cd058e0b9207cc4d5086a074a075c09100c60b2c31a855b03a502ae1c6846f0fc502460c680ab01d6018c00e801305960b1c16082cd054a0d6431a863103a6024413480f9031615f403580fb03e6204c45584c30242058c0c486d3036e0bac12581f483e7098478c8b6e831702ac16682c1058e18cc075818d0c6a03e403181d30af2007400982a506b20d240c585b90a960b9a0c5c239059e062c0f2889304a210942e481f4831722dc44282510e0a062a07cc18d01d618cc00982cb05820b341528359069203e44578ba100d615f445b8251084a07cc37f879d0b8e062c2d08239110903e604880ab00c618d40e98631031a18cc00982cb058e0b04166835106b203e4035857d05e5) (ReplayFast.packedGroup 6 0x162c2bc80131c6e07fc03381d101ea065c4304267813e066c031854109f6114400e82eb060617cc0e98489054212142bc8e3700320f0414f830104420bb400987fd15fe1f4c133858b093a034c19d88530e7a156a429c09f03360bac031854109f60c0400c83c1053e0c0c0e98579003a38dc2288852893b004c00c81d51382019c24e426780320d2c13389c08fa7027c0cd80630a8213ec175801907820a7c1808584860700641e084f107ea20a2180c54100c6006426581d30602254c27888288603018c2a084cb03a6088400c83b911f210f406e85bd10510bae04f801905d60c0c1e0830109960f4a180c19905da066c1758019013e0c0c1e088d1060224743e9430183360bac031854109f60bb40cc8887090e122425482a111aa22a42fc830086070bb40cc819b05d6018c2a084fb08a2231c43c829f11860db446042eb85da0664443819b013e018c2bc801d05d60c0c2a1825509f639bc0e9430385da066447888d505d6075446283030afa233c2dc85a31b3d0c0e0cc82ed118a23240cd82eb0606075446083851b3123c60cd82eb05da0664443809f00c615e400e80190a8a2c9427d83c108b6134449442eb85da0664443819b013e018c2bc801d003223c42a28b25123e16cc27d83c108b60bac2c248f185da066446485790c3220641804257802616142c585b50472095c0334831803210d4418419b85da23c40cd480789b2201a478c975013e18ec0ea88f11a612456268862d09b20c2a478c1d509da3672477c4ed119518ee2bc801d00320eae1d5845e8583018c48a427b80c6150c27e409f813e018c2bc801d04f60fec2a484fd1335027e04f827b849a266a04fc99b00c6075427e85450a8e150413a827b1b360bb404f81991191027e04f81d51102368204fc97505da027c4da88c511e618ec2fe85f711e222bc47782c1079926d60ea8d9903aa0f9423e8cdb1b3e0a5c2e0409f813e376a4cdc97505da075469881931b35261e2bc801d1c6e12244bec24102a525d60ea8da492e308b409c496b808625aa4b4c97b154a1c0a4b2c44103a517ce2ed85f309ea117246dc3f711b5255e1168229190909862d0822904c125560878ed892a70f041e183f5114525461478fb48d8f1b1c658494b8bb6149c30c451f8a32147c22c478783a6132c2688786928f03447d543bf8cbe1e7218dc31b05b60b84708431b9aa20b746b440fb8112228c1df831b01f52516019880a8dd7022438b8869072112761a48200818312740604129928e04a236fc2290c0903ee38b80fb1f3e0d2c7c84689925222fc36f83c08b230b843448f1b0b210f4e1e983cf0fa60d9236fc3f3114513c604486de85c712340e941ad808201f4113818b1d3211544f882f50df60c6474b869913da022c2998507035a13c4375810905c525060848a42927f0bdc25349159f6624541c94935820e01fc09c49338052009c599476989da041c17089d9138e1da432e870b146a1702498c545031d228e27a88a292530f4c1e781d2924f0b7408081828c0b0a4c76e8f7f0c0924861498894923701ec03f8c5a9227009c5c6461196a2089c5cb44018802267c0c785cb1226184425449158746074a308c401031e0da41778073003218442bd491390da01ca0b0c2b902c124460448205039e102428c80e1036a13ea487cd9b1a6a36cc0308cde906320c426781d2921b00fc485c07d0d31242614782db03b9241e1b5823c920b010c1f58a050c65240e1f3841c92030a3c16e845491ff00ac405470783e21c1a47ec54d029206f247dc4cd0fa523e626588f7887e1f4a379c4b50de50176164805d1e2923d629e81ac813b267c4bf83df013923b61eb820490170da440548e580f6089c74f868e91bf0fa411684f68e5703fc11686330e561c2245fcf81117e0f0a46ec03d00922e1246dc40703a5236600f8d9c917f0f4c0e948bb85c21e0a45cc07f00ea2fda1abc079007e0d5a455c8b9008a22aa45cc8b1189600ec5a448b1808200fc45848b793ea06ec2a88394916300dc5b148ab807e00e45a748a78e1618ca452c083144d228e27981d2815b18ac440861d066602b2450c5510481227e2e8858683ef09fc0fd81f703a1142661684ae89670c94284434383920d0a1c6c4b307190486087812081df0aac077446d88da24a244dc105176d22660808e72904703fc54e459b912e208a157c5370b350646157819081930094064456b80fe15aa44bc12d1d45225607f8ff68e93040c3a447b5820e1ed2392c1070e49060604081808a17020478b416f8a1605ba2bac10f0ae9224e0808b6a8d6b010435a448b864e122a05bc369016d220e0228ece9103175c79a41c18662070243fc07b1d8d0ca61988328879b13441e642e786420b9a43ec083041121e62a18aae8a2f176c28b42eb899e0baa43bc10513691036080840c8cb30404750427f84fe196413b4875810627ea2efc57b0bbe165a253c6210c3625a4253854d0996074a3f4c335065e05422e9c01300ce095c2da858480a7012c02780530ba6235c3f4472980ce1ca2439c10505b604e2438c0911cfd200e1fe880302e121be07a806690db15242a585b8891714fc0d8425781aa08ea11cc1d504ae08041a48238882715240e9848b082521ae0ea885718f121a6264844303a52196147829119e5218e42688af018a2212430c013003a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0e17688cb013e15e400e86651e0618e42fa828f0bf2234c55c88d1079a117205fc12d1e920bb424580bf0fe2017c399883f165d049600e801905da004c13a88510af2117c0c18159024a0d8c1754125860600742bc845f04ea060c0ac860d061208ec092812f113d0c26181806b05da2314464801d0af2117c465839515aa0e1446084d701ea018c443822905d216f43348964860701ac00e82750af2117c0c18159057e0064176801310a20a5c14e833305d509d617688c500d6027c2bc859f04ea03d418188b713ea06e44648331115224fc14685290f650c0e176859f119601ac13a8aed11aa23142bc8149028e0e54464862111522b542fe830906061b24732430998d60f9c6b84303832613b472742758af20074181814908bd01ae176801d00260064035827508e2156c18485c108562314428888703ae167c4658abb05d30bb411382e88b3f018c2a384fc8613007411d87e9061110ae13a855b00d610ac2e083b48ab7007457681530c2e0542238c27500d600740cf815302a20cb430b83630b820bac1da842b813e0b6c16e8d731a9e31b411483e911190ed604f82db05ba36021b1c23b0c6a3d241da85b885d70bb446288870b82075c06282e998ce32a40c98cbc84eb01ac1768063003a004c00c82eb088e0c0c1748817118a21441b188cb09fa0cb413a85451192235409984b90856221c2e080c50f9d10ae11d82b10b420f6615788a886c70bb4462801d00320c0c009885106c6221c062857909b6117c2158471115204c41ec849d83263142238c2ed118a007400c83030026214444380c50af2117c15086170f5217040eb892d032632a2215c8c5110e031462c8c8f026208a4454859f19790d8e26d801d00320bb4181801310a2075415888a902620f641b18ce887b3027c00e8ccd0b36311c1f387a919950d8e17681d50326337a174c2eb060601ac174830707b20ac400e857909b6117c22e84c7013e018c16d82dd1ae631b46a7828d115e21341d783e7017e22b418d87ef087e0d8a1ecc30709b60c0c04f801d05b60b746b98c6d1a9e0a341138863111a0a843d483e706350c1e04f82db013e0b7466b42e985d60c0c035830712560ba419688eb10b602fc3fd83d9018a22421ecc23b07b226845f743d99e9218d404f82ed03aa0ed421586e705050cb603186a485d324ac175844700d6027c0318579003a117c1ca84fd06361514174823b0c6a3d242d085b9076a1884196883907ce1ecc4808d18865b0074009801911d20f64479881b09720aba174c5c1065a0fac174432d85ba349a183c2eb00d6018c18384fd04ea1504196831a87732034447432d85d60c0c035809f05b60b746b98c6d1a9e089c1f3819b111a0ac61588124860f0bac181806b013e15e400e845f11d6207c42d8131116a0a8415886170f5204942e08891018a0b6c49643038af2007449789f508bd0bae035818313ea2bb40dc8331066a17040cc80f505da00740098019102e23244548887026a089c3f3418381ea093404f82ed003a004c00c81991196214407b812709de13b46888927194d049e09384eb196e06846904127995e068468c40f785da093446580f5013e03dc6bd8cd718da04240c140f781ee31944938cce81ef13a41068ccd0306318a07ac24d013e0bb455c88cb015b0b6c780406b813e0bb40318579003a00641e280f509f6257c2a28547072a054c056862100d60b5446488b305b6166a035c0ad00d6006407a895f003a0f1403184fb0a8e054c04f819b024d02b600c80f512be00741e2806309f6151c0a985450aba15e400981d505420ac430c81250122170414d8347015a03da093c01912be0e541e2806309f6151426d857903aa049c11d86351e9216e41da857d0c422044673412785da17040938229111a221c18d83eb1255049e04f82ed032e349c16e8227110d03de2388283024d02f604f8dff1a9237846f98cf305ba17c2035c0190782004c05e8067078a018c07a84fb0abe01ac13183d701ed066e186828d0fda25320a1c09f0ff232d40bf8c56817b01ac00c80f512be00741e2806309f6151c0a983950a8a157c26d809f002607542e785c117ca02f40cb81430afe235c7de832c832f328465e8cb118a6322416e8efa80d7004c03581970e6616220cbc01300d6006407a895f003a0f1403184fb0a8e054c055858900320f1403184fb0a8e172c11d80bd0d1503d600c83c5078213d449480190782018c00e801305f20c1c42f84670ab620942658197147e1ca204fc0630032027c0cd82eb044203d4181882907720f042de85c1087a15140e9830709f50ee61758303105203d40cd809f00c600642a1887909f60c1c4a9430381ea066c03182eb044207fc27d809f06060c1c46d430381ea066c03182eb044207fc27d809f00320f0406e8301887e211a0ffc0190dc903d617582210336027c031801d002600642a084fb01ea0ee40ff80e101ba23dc24481bd068e099e51f885e83ff027c0cd80f507720bac031854109f60c0422882210af200740ea88290b7a170421e88fb0be619cc1a3834912c20a0c2c785ea81eb027c0cd80630a8213ec2bc801d05d60c0c0e98e3700320f0414f830108a2004c42582ed013e066c031854109f6114400e82eb060617cc0e98489054208841338205037600641e0829f060216142d8833b0ba2) (ReplayFast.packedGroup 6 0xa5c15080f90336204413240f780be01ac031801d0232046c07a80f7026607064508152826715241718414823701ac0318579003a03141fd86c3082903de176806b00be046407b811b013e0a340cc801d0026006440b88a9054204942a48551024f23240998850824b018c2bc84150182186407c8392823701ac13d82ed060e221c465822718a2311c2778c5881ef0464035827b00be0bb40318579003a004c00c81d915da156c33b8b1708ba03d408d830710a2221c46580f7024e089c24e411b8af201ac13d801d00c604640ec8677162e117407a809f05da0a3408d8617033222a208dc06b0a9e0b0208cc06b04f6017c04f80630af200742af856d087210d408c811b0ab6049416281c10f32080c25683fb033603d2101c01300ce0bb400e8019060e0e2c40b88c1009e1fc20e0c97300d5049608d855f00d609ec00e823f024a1ea4337411b823201ac2198437087209ec04f82ed0af200742dd823f024a138c3d482a10236166c4548885025f02fc175412581ea01ac13d82ed0332221c11482e8823701ac13d809f05da0b6c46788cb04be230a08cc05f00d610e4009843500ce10dc2af81d5037e0d241a58aaa80bf01ac00e805f0aa22bb47d581bb038205243668119040608fc21b85ba8233017c576857900d615440dd8149038218847d5811900c60754092811b03a612fc69e411b80f6006421a84331f020fd426d811b1a92353c1758d4d045a2c4a08dc22711120dbc445405f8236017c0358063047609542da8405100e074a08dc05f023201ac092819905da018c443884f044e08b421c8d490306101431d88cb03a6351c26684d30235049608c806b013e0bb40318c6d18ba0b74443822918ce10141fa818303a618ec46584cd09a6319408dc8c90892231a02fc11900d60bb40318579003a004c00c827b00be066442888cb110e071429983230236318c63681af18ba2a2c27484df0dd208a45a28c67018a0fec0928203053e318420f8439086e230439b87f1119e0e74237411b80be0bb40cc888700d6213c113843901ea031410140bf85ba089c636405f823201ac1ef822104762c942da805f024a0c6c175811b0406152406280bf050a04bc7d389fc82370bac11d85a100d616d4592827b087210cc13087f511c2215447388e302360c64299850885d73c0404f426180d610d420f831b04761684592822107be027c00e826105d60a34183815908e60eec0f8839e85d7213445e88b513fa071418c85330cf618fc2838399143509860358435047604bc1cf412588160fe4101411b85ba027a036c08d0949017e176806b04f6232c00e8019002621440ea805f118610cc10180c51669017e176806b164a235419381c5047616d4467827b1196141c214805f02361fc202fcb2511aa08ec2d08f490c6a10e402f806d0406230445485490de6232208dc2ed047601ac2da88cf04f6232c28383c7164a235419385330b423d240318579003a046c1fd845d053e23043278509098218e446888d314123f441e6411b85da01ac13d86c111950466035809f05da0b6c130811904f6080c21a84331182230c092816d105e046c13ac36d118d097e3f8823b110e213c17583c909de097c647412580d6098408c8203086e00745768fab037607042dd81490d9a08fa08cc09f05b60bb4035806304c215e400e81191c6e074c21a88c10c7621e4092411984c2027c16d810500d60bb4031857909f6065c46581d30962133426984d709b2232446388c10726112420d85a104ea05b441781190bde32cc7318df506ea40b213ac261013e0b6c1768aed0376070446a812d07b1098604f82db00d60bb42a485430aa2031446488cb02da20bc13a84050476221c13084490613046c463426184c21b1a13ac2ed013e0b6c0358543119603142a78549020a15e407a8275032613b4653890903ba1e4c727427580d6031407a801d00320bb404f82db00261544428854311961524082812702b20a140ee8caf09d62d12101c06303a6105426684d70725060e2a18182832f018c00c855f09f63e020b7c8c1024b0dbc46140c58af20074542406b833201aa05fc09f05da15e400e862102b20c1c05f88b30b361ffc42c40bf813e11e416d820280d701ac00c80bf07820f1406283cf03050316176806b118a02fc00c83c1078a0494443816f11920e5426d809f003a004c27a85450a8e23542e081d710a203146508197196204b423b850e8307018c2bc801d09f638dc0e9416f803213341e94125803202fc1e283c100d608ec0b785b9024a10f447d416f803a018c2bc854509f638dc494412585da232400e8019002602fc1e2864b10a207542bc88d506c622a43108159027a140a05fc2ed118a01ac0318579003a004c00c827510a202fc27e832d0b52151446488d5024a0d8c454862102b204f42fe87b2824b02fc03184fd0a8a007400c82ed002609d442888c5110e1704062886a817f007400c82ed002609d442888c500d6018c4658125099a02fc2a581d302de221c06281830cde182c17583af123a230a175c9571951060e03184cd0796074a0b7c54b1e9212a419b860b0a5e20aa05fc06b05da232c462801d0032004c13a88510a7a018c2bc88d505d60c9c11d86351e920d8c2d085b911520c0c3ec87df1dfe1bc405f818308ba1b9c08f811b0cb6227441782ff02dd)) (q (ReplayFast.packedGroup 6 0x36c1a4832f1152029c0968131051a205407a805d02d60b2c2c586e710e1029e17680670a82232c2ae806300320d9405380f5092a331c67c84ef19dd029e17680670a96235402980bb003a0064009854d10a2122c37887df0dde1d943768f330a92017c4438259118a029c2d188cf065e22a433d8327038a1504465852d013e0a3c14386630c72234c2c788c30c4a10841d7850711a20fb419e857d07322302053c2ed00be221c03385490a9a096419788a90692152c46a801d0032004c42883270a82232c2ae806306ca14b402980bb013e0c0c55d87df051a1bc4245406785da017c443805300c6019c0e980a7088a110c07982390b11029e17680a7118a017c443891f11aa014c05d801d0026006438b80db0fe206cc3f5814904b6219c40b80c1919e01342d1846e814f018c03381d3083e0bb402f8887123e235433d805301760074009801911b60a7c21c84370866210427e88c10fe2233c46188511196072c1298507064e14fc0538815017a3dec34f86bb0dd206bc0b6882f09760c2205ec1d500d9029e0e584c3009e156436282ce80cf0bb402f8887099a132c264825705da004c00c801d099a205c02f8887123e235403388a9064201ac2bc84cb0c36131c02980630e2e29044a3845d04b213f41a382670781019e176805f110e0cbc0a780a704b1017e02980bb05da007400980190442017c30b814f11aa214403984b1099a132c40b88d10572019c150812d09161bb4050815e80cf017c02982210032053c0708073014e0d1c009801d099a131c2a480d908f6018c03340a78996018c14f80a702360a6a053c4cb00c60a7c2478b1d0b15019e243841309f60f0c51f812280bf088402982ed00c6019c40a84cd00be01cc2a688fd03a60ce4053407380c60064070847b0a92074a02fc2ed00ce2054454822100a6027c00c828d03ca017c4338149059220fc06c406785da22a418e822100a6027c031801d03aa056c033815104d206cc80e88d500d6074c03980a709fa0a3c46580ab09362cd2055c0ab045239a42778d7e815708a472a406b825a027c17680630962123424784890996132427d88d11182232c2fc806b0156359c72484ed1c7902ae155839b109101ae077839b1bc9019e17688a9013e018c00e8013003207540338131051a0a4442882f30a9a01ac05381d3090e3652053c2ed11aa0884029806300e613f44658abb03ae16944628437119d01ce00c84f107ee10fc06e406b85e6014c2bc80f51322129c255406783aa336402fc229106d014e176801d0026006402f806700e627d4053881710a202f4454813100a608ec44387e7045a089c54c405380be0bb40098019003a029c40b806700e627d442880bd115204c40358063053e23042a480ab0af20fd40e984cb0182221c7a48b250ba6014c30d81f316c5030617680a700e6018c035854901560fd40e984c7118e132c14f801300320bbc02f801d102e019c05e88c1018212ac31d887906da230a060c8d10b4215e42fa861b0b62233c1248132817b017c176801300320074053881700d6018c039829f1182130c03389f510a2185c15882a10c1e235444385f511a20c9429f82b9017a168478187db1e66189a05ec0a705da019c150806b00c601cc14f88c10a9202ac00c87f70786230c27d845104e9029e039847300ce02ac03583df013e018c00c830705b60494175828d12da0c6c17783f3018208ec348407380ce02ac02f806b00e61544202823b014e049c18340a780d602ac039840504760ffc062855100ce017c17680f7110e1f9c1168227017901ce055806b05da15e400e80730c76116c43c883102de007402f824100ce0c1c05382b1024f0ee4092c09f05b604ba07bc01d00260064093881680e7019c035805f00e6018c055819703a603dc08c841b0af2049430c85b10cd60a6c15e8586826710b43674125803a004c0ea809109a218b418541198af218bc30e40f780c613ec039801d00be0904033809f05da0a840538307119622a4464859b05aa20b414784ed1a59029e18687ed103901ce00e805f0482019c055806b05da018c2bc8013003201cc1f9839304760d6c07c845b14c219bc15088110286029c40b8887061a20d2053c23b00ce017c18383b5045a0ee2033c05f00d600740e0806b00c6019c14f852b00ce01ac2a4805f003a04640a881bf06960d24031829f03a6210c26580f680cf01ac2a4805f003a04640a881bf06960d24031829f0026075410080a700cd04660358063053e02ac02f8013023210e421b819700ce126c2c482bd1e760d2c58e411980d61524031829f03a6261c24784cb0232046e15e858a823302ac00c806b0a92018c27d83c303a6132c14f8013003a0a741a3834b04ce03de02f801312b102ae02f806b003a03dc08c855f1f5602ac0928152815701ac13d805f023210d4009843900ce03dc0ea85cf015604cc2af8fab013e0ac4101811b08e6066a099c2ed174a2dd40c98b9a824b3d2400e87e902a20a743078972823701ac07b823b02320fe421a8439044209ec02f83df013e0bb41588203051a22a44b6831a823303dc11d806b0b6a018c08c829f0a923eb40e94119823603d403580f7164a017c04f82ed0af2007408c855102a60ac40cd8621060e24944004119823603d403580f7164a017c04f8063003a105409282410726) (ReplayFast.packedGroup 6 0x13417e88d5064200740098019029201ac40b406585da013417e88d50642014c06b88c501a21fc421381cb0a76013c2dc867b0b4202ec00c8441087a23041e088c30b3e232c28381410de6130c46481491029017e176804d05fa235402780530af2007400c854d0a8e06d44648a4b08be0f142fe880105a90136027809f05da018c2bc801d00260064428804d11aa017c2db84a9066e15742a585450a4e2324079829708be0f1445482d5027a0a3c400405f85da013446a801d0032004c428804f00a6027c031888701c2036423d8409082216c40ec827b15ba19cc46784b1119622a41a4834b049214cc02e889702621ffc266881480bb0bb445488870646013c2d080530176027c00e8013003207540d886ed0dde028438a8231050e0794433883f0402148c40b404d803a0064176804f00a6018c32e805d00be22a4150804d01c211ec20881d300ca23240a984d910310196031804f00a610440e982ed081209ec46581d509122cd2026c01d00320bb4009885100a602ec02e805f11520a84096848b0dda028437883270cf6071402781d5065e0a5c119829d163a052c1a880910576219c40b88d1113a13140b081910b7e013443d882f0fe2029410f405f803a0064176801310a20c9c29f865d009e168402980bb013e018c14885fd0bf2122c46488d10de2132c04887df00e605c440180d503a615041e2830280bb007400c82ed00262144193853f009e168402980bb013e075478187df0de2122c09682a10aee22a2027c05305da00740ea805d1192017c0278065015619bc46a80bd014e22a40ac8502817b0bb403280ab0cde235402e88c9017a20642fe80910f6e22a205ec065015619bc02782ed118a014c0ea80bd0366371c46a81d70b46096c46740bd80ca02ac33782ed009e231402f8d25037a0cd40eb40ab80ca013c02f82ed00ba2324029809f0af2007405588a9017a23542fe80c10a8e06d422f88cb0b3634b42768d1e81830bb402e88c9009e02ac454805300ca02f446a85fd00be00740ea82b6817b00642a98671066e0382032c04f00ba014c2bc801900ca02ac31085530cda096407040ab80a6029c0da80ee80cb17d4176804f118a017402980bb0af20074009801900ca23543108619014e0cc40778147102e02ac4a3872d04b61fc4060886681570bb4029804f00ca235402e88c9118a14d405d80630032221c06e81d7064a3c0c3ee876505ca230422184d503a5019600c8675123e1fca027c05d00a6018c2bc804f00ca1884592854f15260ce423d811903a50196176804f1152017c02e88c900a6007403388d50bfa01942038551018a03d40ac880080cb0bb402e88c9009e22a403388d50bfa14dc33d806500a602ec03180f9118212d407688db03a609ec055841f087210dc21988cb110e1fc446788c3017a072c12985071ef503b617688a900be017404f80630af2007426c84d102aa116c2cd8d2d1a3e13ec47740678a9e19ba032c2ed009e2344032881500ba232445485fb00a6018c00e806702b2035c44380ab02ce236a055c05d05da15e400e827b07f603d405588ca80cf0bb402e88c9009e22a42fd805f04c90196176805d119222a42fd805f003a07540ad815519cd013e176805d1192014c00e80130032075403380d3066203bc3f88a93028e205c027829d163a02444338065103201345c9404f85da017446480130032007403380ef028e205c25c805301ae221c1988a9311aa0c9429b80d30fe2091c2a8805f0176018c2bc85f514ca03e4460842f009e03b435d83430faa1dcc331847f088e137427d88ca80cf0a141ef805f05da017446480530176027c0318579003a004c00c88510a72019c54988d5064e122c37686f10eea1f7c07985f514ca3c0c048829b02a6136446d834d04f60fec07a88cb15aa08a44fe80490dea12d4084847e81e7007459482a080cf0bb402e88c9003a006400988510a72017c02980bb0af20c541a3834906660cbc0d888d5110e11ec06c86e90de21f7c03382a102a6060c41f845f119603cc26b84d90b1503ce029806311b60d3407a8ad5015608a423b81a91aea13bc725406791aa19ec4648539038a018c2bc81d50bea299478185a5119e15fc44088670506196c122889d05fe28e202fc2ed00ba014c04f8579003a0754096805f051a22a403380ef014e09ec1fd8b35119503be150857905e60cc430c80910535029e00c80ef01c1019e176809f00be0a34454805300c6006403380a7078a13ec2a381ff01df0cbc12c40a7825a0bb404f805f051a22a4150805d00a6018c2bc88db14ca024426c829b066203da033c12d05da027c02f828d11520a8402e805300c615e400e845b00ce236c2688a6480cf00742bc845f09ea014c031801901e5017e09682ed00ba232402980630032017c03380a701de03ce1e083010e2d03be02e801d0af204b402f80a708b60bb4464805300c6004c00c88db1c6e134440b8a65026a0a8445440a780a6017417688c900ce004c00e899100c615e400c81d505aa13ec0cb83c503a62994048891480cf26442bc8019080e0f1427a85470a8a07fc16a8259065e188202fc2ed00ba232402980630af20074009801901ea0fec22f84fd0b3e07fc4288259027a0cbc454405d80a6027c1768063003a004c00c805f110e019c2ae85490a8215341b2885104b2))) (q (q (ReplayFast.packedGroup 6 0x333423988810c3a0ccc14c827f03ee07442ea8fce8157175c052406d88c201b2053c3510e7101ce02f8d711aa608346b78d4516f601cc6af8d35051e017c013803b003e35cc1b380131e6e40b438f8c630d323d8433e40739a6a017c1cd80730da1029600981148143004c2bd409f8026241a048c5470ac501ce0f885c680db0a047f3406b8bb22a3a032c041146d018e2ec810f068a194202fcd6b1a6a3db46b7405d8bb6108a029c27903f101460098720809f26040c786230f7d013600988fe803b2a943de40198932043c22c40138332014c17680630af2007400c804f009a017c03286690cd6014440281d30026233c2d880e105e6123c4228d6080270bb4026857900be018c02780650cd2014c028880503a604ac46384b11152221c18e85f50176027c00e80130032170c12485bd081209ec465845d01ea0a340f2886700d61fc4069826310a214cc0d8805d0dda02441618f3311a20acc44e406b85da017c454809f009e014c02885c30b7a10242bc804d00c60194334880503a604ac00e827b08ba03d414688cb0d02231c33585f50032038c0e5843113820e3424788c880a30bb402f804f00a608cc02680650cd619a42bc806b1ac202442d988cf00e603443f880bb0b4202844338063003a21140e981d5095e11bc3d180510d42230434f843b00d9028641d8f3a80e70bb402780650b6e231403588c90a6a0134334857900be19ac6b088a90b42014c05d8063003a004c00c8851063e04f40d886ef0eca0b9446084d50dc6074a035c2ed009e01942db88c50b66233c2128681009a19a402f88a90bea168402980bb00c6007400980190c162344156806b10a2036c0e2853d063e21a446081c309821ec43dd87630dd21e241f781af075a138427e88ca80d70bb402680650c16234402785b7118a16cc46784250cd617d42d0801d0026006405088fd0d9e205a032c2ed00be22a402685f5009e16840298579003a004c00c88d50c42186c33d8065064202444438233046a0744178806b01a223f406b87f1102e23142dc8f050afe219c3f182ab0fc2093c527406b85da2354032888700be15e4026861b0c42132c45483210bea013c2d080530176027c031801d002600644288171100614fc06a81d31e06231424987df12be1bc407a828d09c9017e02685f5009e168402980bb05da0074009801900e60cfc03588d1014a185c0a788d510a2019429f88871e0608d402f406b809a0bb4306806b11a90296039804d009e0bb42bc86230c32029459285b1110e092446740a5809a013c2bc86230c3219ac039805305da006405280ef0536038415e85b310ce094446740a585da2314026804f0af2188c30c8669119212dc03985f50b42014c05d8063003a006409680ab1182029405081530dc6135c0e940a5910e16f4122858110cd0286027805305da16cc06888cf04a61fc2039c04d0bea013c2d082ed003a004c00c807311aa185c30688c911a2028419482f3102e0a6405282b903920bcc096867f096e0134027866b0cd217d42d0805301760bb40318887100a074c05388c50a0a14d40e882f10156230417c84cf09f6244446388cb01ea112423f8225149e1dea055c535070a0b943bb8480814f0724179812d0cfe01342fa804f0b42014c17684090b62034c13d88cf0fe2232c2188133071a230426788c681430bb4026807311aa18344688617119212dc029804f0cd6007400c80a10536054c05380e101b216c441f8586814f01342fa804f0b42014c17680190b6e16cc46280db119e20fc21288670d4e1822050c01d00320bb40098851009a01cc46a860d11a2185c46485f5009e168402980bb054a0afc40b80f701420c8c44380a58b6e16cc46288cf084a1b3a050c53903621bb4050851280e701342fa804f0b42014c05d82ed0af2007400980190cba0194443823500d6234430c814f10a214fc1938f0300bf1f6c3ef8f330de2122c096829b057e017a035c04f00a60bb40328887046a01342fa85a10176007400980190122183c14d88c9025a14dc03581b510a20c9c7f2406b8cba013c02980630af2007400c806b08be116c27e84d111b60f04451843d0b7101ae029804f14960bb4464865d00c6006427d88cb039e2b5403581d307fa200c11b88c508820e14460406b8122013400e801303aa2452032c65d009a17d402785a100a60bb40318221064a20142e08409082209ec0e988cb0a623c0c3ed8f330c5e0bb4027805300c610440e9804d0bea15e400e80130032234430c84cd00bf139c40b404d809e014c1768579003a075402682fd00be1704204827b11960194454814f07f62cd2032c2ed009a0bf446a804f00be1704029840904f6232c298888700c629ec40281d309620c942dd85a1013e0194147828703ca3c0c43387db0afe3ccc31388d080cb0bb402682fd11aa013c02f85c100a6102413d88cb0a62221c06987f1048e201453d85a10176018c00e84b301ea17e43c388d080bf01340278053013e0bb42bc801d066a017c09682a1037a22a42a68547051a2324525845f05a9017e176804d00a6035c46280d10fe2109c05d801d0026006402f88130f6e2f6c40b809110ce2344127811080bf0bb4026805301ae231406882fd11aa013c2d080bb00c6007400c88a900be1c5c03281d313aa230403588c90cce3eec172406b85da) (ReplayFast.packedGroup 6 0x1f415c806304f20af60208227053109e60318279057a0b0407f8d588583010448586fb1c563f6471242bf934e06be56781ae84f30d9c13c85db054b3e5415c427985720d9c03182bd04f205b471542799f2a0a4c02085d9044e062c2e580350549078613c81e0857b018c020810112161bec1468e9885771eb437d80da85730d9c0a582b881af0fa411780d7132d0ae66d082b900c631ec1d685db0aea01f4672822711310ae61d682b9055a01ac6d080631eaa0eb424c8fb3083215444aa828507be31ec0828081008201947e2875d13f23722156cf55107a043c24c82ac857333946d082b900c631ec1468101075a01f403286591b920b7c03542b999ca0ae46d040db85263b7406d8882857331ec080806300fa243415bc6fb051a011431481ef03e2088440782b51246267c1d1863708160d2433942b38bb60292158cd0701fe3572155c6a303c5099e26b897c83bf0a4444a415389de27e416f87591d561f0c3c6409b8136077a08fc2dd11bd027601a868680c70eb4031809d01fa099c15582b109323ecc4b18f5501b2106458784bd0aa200640a98035023e28542c08e0707ba0c42158cceb020a331a155c09d01fa0aac24c8f55107a0364156c2c50a3e172c50485970a360062155c09d04ce05b467a42a5841e408a133c10101fe350204ec26700c6020c04e807319022e5c6ee8ceb006e3d5434d83df1a821d744fc4267825a02741338d40813b018c04e807311563d541ef86d3054a323c62e8c8d05ba13bc2b989f702c208844138c88854b00dc5d18f45174a2dd43c184ef0ae62e7c54f8160813b0d9c0548063013a020c15289631eaa03641ef83f110ea0f1c1e484db0032073460e42a58d261c2c34d875d19f2312c67b82dd150e2294101820b01ba2192132c3df13f10276031807306ce0274054c5db014101ce4ae8072813b020c09688ab0d261c2c34d875d013a0a445438c8f025a22ac01a80a8813b020c70282dd114a09941058221013a37f2054c083150e2b1c5d282731c0e078c0548c20853f0f24285407386ce00bc0398020817f0b6c05f412f821604ba090c1211ea90a6e1b5814a838f042c0e34181820e060214cc0350e250a5e03f88728507009c3bf427f85be13bc66c8d91077e365213dc10500d5018e13d8063075a01ac08284990f723d541ef8c6f1b2e2e14277803710e909ee03183ad00d60b6c6378d97074a336213ac09d0415099616e8083020225c454382911919018e132849900c63682132cc7119b636941328d3084d30f7c0754267990233ac6ee826585c20e92127c081020e093a131c10d03590986239830484bf1aac347425b86ce008212cc085004109560248f9d135a39d43aa839708e639dc12a41a9810a06a20b7c99f02de25fa12bc03b16a904be0978b2b074e1bfc1698b2e84ab2cbc2c98a20818b0f9c03e85cb044e084c38487550412031404542538516203a128c3e50ead093e34d875d0ead09261f48f5a848f041407f8c4c848b1a5c441423d820a01e4020823c833b1d3c318417d86a60d640ce41758932158a066c22702fa3b6c066817302ea13da0bec7090eaa05f4774423f850a18f20bec17d13d908f616d8b1e847335442008d56846f04240818cda84630424698421f851a11e44b6420d80f6010411386b6840701ec4b8420181120da40a141ff8bd2339a0fcc89b0bd200ec5c741f380c233720ecc04d171d075e0148bd283ab041403f82db0345072e639840118f1072660284011815071604483690359070e011812a838311cc0cf8562837f01045a64169875205a428040e387be038c2b44129820e1184224812882af067c0ab41bd80762d4a018c031029106be02088e4835b00b401041a98062050a0c9c6e703260c120cdc28f035906660418197845222620c9c473101106462e58598830713a44fd415f810a057a00ec01d13f502a61e4820f015105be107822110f9013e1ef8397009d05b62ec80a482d70a4401f8ac682c31d6c4f6415f806200820aac65d0c8101ae0aa806b088e093459a8d3b0bae34fc1768e19122d055603581411a6d053e1b580a0829b00c40984013802625120a5c0131ed10526009880a828f004c2ef414380263af20a0c0130e2104d600986128267004c7b0413180261552097c013029904ae0098a30824f004c7b341258026143208ec0130239048e00985e08237004c11e411980263ce2010c0130041045611483e501f10446139808e81f31e3c2d640f78cbe1b7a035c06b1a7903ce0c7899f072a21b4254406b80d6111c126805f1a5e34fc59a80f31a66107423b83e107ca34e41ef8d3f0b96267c0c782210cba0bf4254860510da020c1a08a47137e0b642e28f7911e903ce0798d3e81eb3a9c22940f39a620a3c08480831c32285c4808a4d08e6316c1148a4b1a7103be23980ed860a34ea06ec221013b083c04e406b80d634ea06dc22103e2248c15a865d0c46180206cc49900c501ae009806b1a6d035e4e786f6818b0f1c06240d59cee1c72069c4731441034624c84e3021e0d12067c04112150316107897e818311dc49d40bd804a1a6a02fc05f1a6a2de41408d6e80db0a3c563869904e61bec0368a1480e700bc0fe8b2b07423d7c1af80cf144901b60f8871c80bf35bc69a8d5300e62dec6a285d700be0424315806d0156357c1cd83d10712)) (q (ReplayFast.packedGroup 6 0xa440ef80db04ba0bf40dd81b9140e283c2ae83490bee0c1431b8a0a83bf018c04382db135606ec49783ff078905ae031840115fe04b44fa847307060054150823b0026077c0b582c99aba350411c8293044e197c4ef416b825a018c00a801308020a8423989f503be01ec162802905da2bfc11d833b092212140b5800f0d1105ae080816b04e628540f181fb04290b165f98bf5124e2ffa0efc03f01fe068406d80291372077c490870f1bae2c246ee40db85da09747a089aa80c7018c16280db056632b206dc2c500c6036c62880d91955036e162806319260a440808caf1e6e1c6473b87a7059232a406d8c8485930b14031889319090b1616282c9002a01cc03183670602249c0a58e1686032f0470d807b044e009c44c42c580c60b1467e80d91c2d0b16031801500e60b24020822706120c040028023004e0b145d34309802a01cc0318bc11c36009c180c29700bd0b2603182c919de03646f642c9802a018c6f88dd300e62e6c0138367062a0b246f74267804e00a459f422f8052304208ec2e10405005603180150802366c00a840100c631d400a840100c60c3400a840100c636344938dba802b0c0408e801518f1047600a822f0a2e008c0318db51b8e04740908ce2823b0c246e44015845e047463d85d900290476117832304ce0c8c0078063023a337a191c03f0202008c183816d1b99047624c83671f663d5420c84bd0239099e19281218022003c24c8fb312c63d541ff812104ce228a08ec0190aa2047218fc2e10df908be117830182da3682117c301070608bc0e58dc91b220c7c671810f00ba24046e3431f8706249c0e54309864634e2117c22f18de31fc4498c49021e017462d85e918f908be18f8309045e043c493832582da3392117c22f064a01744808d3c864b010408282df0dea0a3c0a4805d0b4e40b2184c10d06420c2466c805d1a5e3654175c2eb11750c8e080807905be05da190c0291e9a0134600431f9b2e043402e8d3f1376373a18cc07905be1962188c10506210c5608082dd00f605da188c2db04050c3666f80d91b6d05de01f817686173d5416e83df0f050c26080803f060f0b741014301821a01ac031805d06020c1c1ca83df1b6a36e463a88bb1b750c1e24c8cde860301740318db51b3636e416d830118e90c0e0138b8a86030a4439542ff89de15aa17cc97716550bce0138b7485e3009c5c742e996ae2d3c73e8b4a81af089c103406381ae125c3dc82e9075a035c2ed8497021a29bc234846707f60e3c4a58583032a035c031849705e10ba603180d7092e009c171c30517210b6652a82b9841e26da06bc2e90572018c06b8499060a0b6215cc2e300e60ae2162c2dd040d05d624c8175058a288215cc06301ae126415c8027060a2eb401382ef170624045c042f1860a009c0148b4285730b8c031802301ae0aec15c802716ea3c9474b82eb13f10b8e17482e285df089c002800300020b6c526828512aa067c2ab82eb87be3d52174c0d709321ee2171c063075a01ac7a682d305ab009c5c342d3804e26ec5c940d785a601cc06b82d500c6009c5a442d585a601cc16980d700c60b5417182e5804e2d42171c40d12650b660138b5885ab009c5a742d381ae018c00283ad00d631bc6388c7f18fa0b7c764837d0e3e3a5c2854279804e2d3206bc06301ae09e41698073004e2d92169c0d700e609e406b806305a60b540138b6e85ab008c0028001051e26dc1078ae885a709e43a2806284f3035c0398278859f00a461442b7804e2eba13cc0d7056e09e4086809d17590b2e013802916750aee0138b96856f035c03982b701ae018c15d840d0587009c0148b468577249c15bc0d7056e01cc15cc063004e2e92156c02705590ade06b8073056e09e45d142b780c6000c14880bf04f22dd2156c029167109e6013806281af035c66d8cd919d2240467340d781ae0a841d682791b4a368c149806b05da22dc0d082e1135509e61b3814b124e373205fc1a105be02fa06bcd89075a0a846cb8d9505ba0a4445b806b05da06844d540bf89de21da031c2b3055a176413c83ad0aea035c03180bf057231346298c5718b20a3c03988ab045239ec45242ad81ae02fc62a80d704f232646608cbf197231a4152cf5507be27da13cc0d7017e02942ec82ad18a9073637d870f1f1102fe152812d01ae02fc080824718bd04de09b89a2817f018c06b81cd008a02fc64d8c970526020c23140bf8106226405f8658839b0d9c15c8f950bb2018c06b81cd020232620e6c083008a1a640e680450d320ada0e6c2bb1935035e15983ad01ae09e403182c3039a035c7168e25059613bc6ac42cb845e010432986b50eaa067c73b893912a9073606b83ad04f2018c16182cb020a07343aa8d7d1b0639dc4cb42cb80c601f4020869b0eba073606b849905860ae41d68fb312c63d541ef84bd1eb600641e383c9039a31146208bfd13ee310a13cc5d90ae9035e161827900c60ae406b8d051a0e34041f4822f12f61e543cb8e971dc207a40f881950b922faa06bc2c304f2018c14d8d231a56035c69442c385720d9c16182c98bb63e52152c5db06ce0a92161c36702960b0c13c82ad1a050b0e1b3814b05850b1628a87b685870b0c0828279055a334a161c06304f2010448586fb055a260c6944279856609e2160c62903e22854139895a84f3) (ReplayFast.packedGroup 6 0x640b68e17002600fc087805d0932292c00c816d011602b672c85e91ca5022e00c816d1bd900660b680191ab20064009803f0932292c045810f00ba05b47168e2b05fe389200cc013007e043c02e816d0116126452580191afa360c6c2828f0151006601f8013093202b47aa83df1f6620f41958081006a11a400c84db20560eda056c16d002600fc087805d0932292c6e28dcb054a3732054c2290151022e0b68013007e043c02e84991496380c6ec8e011bf63d541ef89f71a9501960148c00807f0acc01f40638ae601aa01fc013015a00fc0328e2f1a0a376c7138063056e0c7c6ad406380e6368a01fc013015a0194031803f19fa33ac6808d0705fe3322031c013015a018c032803f0116386c70a82291dba1bdc385885d00bd022e03283670116052c712408b8106004c0328063008a0a4c1148edd03161bec37b86f9041e3a5c3c887ab011625a403182291dba1bec0328bb1056204ea045c7b9165611cc1ef870301160f1c1e4856f1855018e00980ad00ca375c03280630072030c5cb406380ca00fc6e98ddd01860aec6a080ff05c23f043e38062818701cc6c4406580260194056ca4b0922103c033c99f0952063a032c03f015a019c0328d251a2e08a469688a50e1e1c3474b8eab1a5a0b7401f8d1719aa0414277826f08a609cc5f68e0719cd019603380ad00ca35fc41180271b8e01cc5e640a981060b744528f9b1499019e00980ad0152019c01f828f054202ec06882ed01863344693872705b63c8430a8a0f0e3e1c6c11286610dba1f0404984ef1a25024e43b81b1030a024c32340c3851e17a466b82dd0cbe283a054c0ad008a0404147803f01a202a402f82db104617a452a8023057236d2054c0ad007e05b40548073018635f45e58027104502a60548dc4813b043404e40c381a2065c011828f0452030c05440ad815a353467b803f1bde04040418e0509de0b7400a8c1f01b22e8c09d827f00663c9206cc03f1bde01cc13f40ad815a33cc033803f19de33e432f8cc705b60bb403189f709de1f141ef8a3b1d2e0e54228850b06f228ca056c067052200fc15080ad05da283c06c8deb0cbe37c206cc0ad1f261c7c74b8101010604ec06c865f174a01cc6cb40d9875a2e7c55d82f880cf2bfc033839481a3020c03f805e8187040402289b7041e062a054c06b1cfa07fa032ce7d1126361a031c65f14cd00fe0098403143a121424886eb0ace2cac07d401581fe114c3ac875d0db63aac58d40138026018c24c883d1f6624f445181d308d20062009c2b3002a004c031840118ce00540098c5f188e31744498c6c802b004c0318401002a00fc64b8c81189a327403982e5063d00fe009824700c6100400a803f197632246298045197a0b7c7c9871f137210345ef403f8026091c15080a900ca0054039801300c6100417682e9007e224c646403f85be197c7c9803f0f3a1c7c0bc813a8153004c0328e7d191d019662b85e9189500fe148865f13560bf4507401386ce02a4009803f00ca030c0b68d588187018c00a8401018603440b68d8281a3260c48086f71b021c2c43f820f1f1a3612061cd4d1a9e0c2c6a4406599aa335c6648901198d004e0318401047600fc223838305da004c2fa84970bb6034403280c319d63404683822710ba0b844f289a508aa1c240d381a51cee120c0f4877b05521b8414a40c38bb6034424b80650bea01e40318401047600542238383020a0b6c0618041044e293414b89e5134a0a141438027034e1874241877b0dae05744a480730599030e3a28cf3062201cc458401380f2018c20080150186043c00980d901b630a46ed8e271c5e0104113885d05c21c2422a8edb050a255401a8175033e04845d740db81860364031801500f2100406d811d05d60af4712411d80c6100406c80c301b6089c00a810f00261264176823b1c5230ac08e813713ca11542fe893d0cde27ba09bc04100f205cc01a8175039a2ec435c812181ca031a08ec063002a043c0098c2b00521004714804102423f8206dcdd705d6377206cc0c300c60054087801309320bb4200823b007e111c1c1810505b6036408e822703ba2794142895505fa27bc29b84830e5e1f7c06d82e6823b37f460f822d00520a5c01b8073174503664dd811d05d6018c20080d91bf504760b68e0281870bb40318401047600fc00a82a1018633ac683822705c2275c0b68832818708ec08282db018633dc6968041044e40b4011820681870b6c08289bb19f21d14679865f040608b445d89ef01860bdc4d240db85de40b201fc2b3007d019657681b90662188201fc0630802019401f8d4d1afe361c4498d5a807f04340328063080200fc7138ddb1c5e0b8437e82cf009a0ada01fc0ff00f200fc031840101b61a6437d811d06322ad4734411d862237f206dc1a101fe04b415082ed00c6009c01480db051a077c12e81dc81b72e8c0268c1e80cb04341c18063080204b4150823b02d6036c08e81771a8208e41648293044e01ec17b89db026e01920bbc177044e01ec44c4177862a353a08ec02700520b1402682f31706249c5bb40db807e018c200807901fe036c34c86fb02ee04741138edc823b375c08e8ddc82ef03fc03c82db02ed036e0d0816b002a018c200812d054208ec17680270052036c0398bb10576184414982e113ad036e09682a105da)))) (q (q (q (ReplayFast.packedGroup 6 0x2e2c4e5812700d631d40e082db1b3503e603c836b0046037c014813f009a075c6018bf103620b6c60780f9045d04fe1b5802301be009c16a827916e63d34169849b05c5037e04480208187030c6cd80c300d6363402481d48187030c09f8079047206c40d180df030106c60b2849b0492158c27a82408347368c69e831118f9037e70c85f501f2037c63885e918b506066d28d3f18fe010c188413f818601e41b581b081db365c024813e81bf34bc63781971b29030e03c80df01da38640618b871a6231c46c4839b0bca2172061c91b11ba03bc0828d2f18b608a41f580c30c6503be1838857027103b66d288dd027d037e1b581a9037603b45c38da51a62362442e87091d02037c3d240ed91ba04fc70c8181020a03bc69e849b01d9060634d869902721f1c387871f045208ac111828904163cdc1378ad1180208441538f26827f365c0ea8d3e81f30fac3c140ef8cbe2dcc077893b0e961f0469d8e870c91037e1308da0818703e43844079818601e46de8d9101be1afc69c40df809206e203cc0c31b6a030c03c804d181601d401483691b7a367c0848d910092077c6e3811b1b89030e06f80c319c2367407bc2931b1d030e06f829500f203dc04183e50316030c2f68745045203e41be87551f3903de09f8d9b19b6362423c8da501ee097a09fc13f031606042f68029034504fe037807b00ea068c23c81f51b1a31d46038229051a04fc078821f033e382a0fac36902fe31bc0938c008347337c0268be68303077c2f68ce519be014467340df81be01e46ce8d3700fe06046d983e51b1e01241148abd04aa0a5c38483710ac1060608282db00fe01343be81a31b1d037e06f83e5075a020c118806b04a213ac3aa87590eba39dc3c786db0d3a060412382db0f9a25040c3c23f030d071603d807517a506c6044812481bf01e411880df01a2366c03582db036200046c682290dea0a141bb837f144211cc1c441b180f206c40248d8c81bf08c403c804d0376037c601802904be0da40ef804303ea31c206fc0790462037c11c81c500f107d604481ac81bf01340dd80df0052070c5f88bd305b60fac319870906ee158206fc1ff01bd06ee03f81ba83830fac1168557038224120d1c049034506c656f8ae300961a4c347870b1cee363411481b117863afc09c8317050e092c0fa82f50e6907fe02586930d1e1c2c3c88e77055208a475f81b1178616ac09c82f5062e0a1c12582dd03ea2bd439a40df83be365411480df1b9d077e34d875108ee263c1b98ef4837334e402ec05d0e4901e603c8b8f05e236f46cf8d39073600f40848fc10ea2263c6e38dc50bae1dbc03f869505b6372427681b880f301e41d6806b010607fc5c68b8703be2e120ffc02707ca00f4141824f056d05ce1f280c381063ea41b783f080f301e40618db31716034466f802702e5030e061891319c234dc6c7831f1b8505ce1cd8748818706940618173170e01845b04173818601fc11b8027073609fc2fa82a481873314698817f1a5d01e603c8db3171601ac068803d004e2f1c3878d8d0186366a03cc2a103fe246c1598b8d18ee244c69b839b07d608b44bc89b300f21d2c0b988a6856707fc11882b3170e2d345b982db07d60c4431983770bc50ace1cd80271236266423b82a485430a845c68d3705660ade0828d9c85670da404480210046367403f803d0d261c2c55e8d8e85430a84118c10704610a861b480890042008c1508b8716e6237414b822917090a861b480890042008c01e82a108e611dc152807f1a5e34c469e82291a7e386437a8d3b050a1b2a152c6930e160a946988d8910ba3692152c6930e160a941548229157a34fc158ce1902710aa60288d92854b365455e8d3c85430e6c01e899900fe01d40d48bf0852b08dc6ce810119c10a4e4498dc285232e1c5ca8b8511262d8213fc74912de266212fcda100a2368a12ec4db0493126c3c0424781060f9456c8d89009208a40c681b11786217475f8e930b5e0b4416b82a904963cac173416185c2058211ec4e911bd032e78680ca8477010c0238c488473010c0248c6e83ff010c01e8b4c83d336ec4808db8815f009405741df85b613ac0c641dd80ea301a0ddc07517e106e675d8a0c836308a473541a788fa03da0d2c03d008e2d820d0c0ff12cd065e1f588ba831701244d8417987d63f1a0bbcecb089505d66028127171105b626d818682d73ba473c8ae080f30fac03c8fa882bb0124011825e826f022446d8929078104be01b890a8243172c68d897e823b0eb400c801300d62e346c7802700260eb400c8b8d007608f4411889b052e31dc6708dc104522cb46de40fb80821a5c4c140f585ba035a073c02901e9035e02080d681b70b7406d402d805a004c3dc83a7165604bc2a486d50ada039a00cc01900e601aa073c4cd0aca21ba06cc2991c2d006600c80d900e6366a069c28501a5036600c80d9023a03ec03980190026039c487411d8bd226ec0398db51e1e31d207dc0731b71036e146804505b1036600c80731b19030e55e8db4817f09240208e970399006655f807300323c3c59583df0026363c6de82290ae6370a045c0410d7e191202ec3790f6900660398019157e004c6ce4019957e004c6c78c771b86006467089bb01ce370201fd01b105a33c200cc081051a02fa009c03f0932004c50e801900be) (ReplayFast.packedGroup 6 0x7c0148027180a01345c440559b6e013c6d6810903f2373405285dd02fe339425180550f72021c0b1902c80ab10041b48109008204b40d88dc500ae0c1a027c1f900aa013c6c78d9d000601640628db280b3370c02889011b81013e0278d971b1201641f3804f120636547f48109077a11cc0a98d2e80b3013c6c4804f00aa01c46ca8d8d0086042403d81df00b21c8c66c407180a23632027c04f018a000a027c05500e201e46cd800306d202846d185cb009e3b8434e8ae1162a07c41078919056901e60f481090086000c1b485cb00f21f5c1eb86bd1f7a03a40a384db0a860f7c0e985850e0a0ea46e7898d205901e60848043000601ec03c869b009e40b46e74079845e24042d3407180aa01c40288d9a80e3000c0288dbb05ba1d840b540659a5e018466c40599e9a04d4032405583f236fc6c981ff1b42042400181f906d2373405081ab0bba01ec108802302c6249c16e805519ca05ac00b816502f9015e0b18055805204945f3400d88e60a14021800d0d521a4c78480e500aa0e1402c805703ca056c0ab80c680ab0a140388025001a1aa40728079019207940cf874100a9084602180b10df608441ef818f133e181c110879b0569084634785cb1f520e5c10989810442181c49141ff9b26000c0628db6819701c4021898501ca032a0d5c5cb07ae06ac35e41f982820a6c6d08d931b9a24046e541f599c2004c66e40eb85c203aa0bbc0ff1f810006002800102ee263a0eec75d01b9070e2ed81c283b311f44f08f92830b3b3423b83df0ed1045e16d8185022e09ba0bec17d0e0d013e3a887af009d029e2e5897f0b3228b44ff8313014d013e021847712d6013c4c741ab92fe165c10e81aa83870da405041c187d626120dfc39b16f9044e0098112830f1b6c75581868377020c4c441879d86042416f84ed13b2061c13841b988e61e2a0d8c10b006104a6506812913b1044e0898030834b004c0894121841e04820d1c101021234220cdc0751f2d03ae04084ef01d5065e0018daa8327000c6cc418d810609d2075c26501d5060603f81051dca26520b6c24d119905860018da881870f94061415d89da0b8403f8b12829f11f430181e6827f13ec044855f080e3e8209ec08303b904de07b81be823f00dc101411d821e092207cc03b008a2d8207bc037007631ba077c11d1b6503b6114803b126901e601b807881c300dc18340cd8792273205dc36b021e037a057c10700d501e603880ae8007000c086800300f2000c46c8003003e03dc049c01f13cd01e600f8dbc8007000c6e480791b3e024c63c80cd1b6a0f9c05d8dc71b220b74493822719c6097427b40bb98f202ec6e440cd81da012c06680e10052076460540ed85e20334070d02d1b2103360828d38817724046c840938006024c0248d908127000c6e48d9f00f20dac0498db5010602ec2fa827b019a049c60580290d361d7457d8452819b2b9c57582f1171e020c16e8a870d361a6409c831d0ea21f1c387871f130a082c13783e304860a9c17d87311e7e1f547b78f030c920b1c32140bb800601e46e48d9f012636d41b58dc70176049c605802904f62a1c1478d908177000c6e380791b92367c0498db501060e0c1788b8f073603840018b8f07360bc403c8dc91b3e024c223827b025a36d40418dc905ba2a1c34d89990f8e11d41578afb0c91024e076808906d606b406682dd05e22e3c0498ce30cb23642049c39b01760b741b5812d01be092469c84db1b220a5c0828fc11f960574112869313321f1c29a81e50db2024a076c07f1a710336044836b035a03346e340e199c62a340808998819b0bc469c81f91b21027e45f84f3026d018e1be85948007027c031823b0006020c03c80ed02e603bc070822d07ca033416e837d06b903360a78ce880c7000c04f807900c608e4041819318f6070470c8dcc80c704b41f280630492136c4f687551d0226145a68b95023e2e1a031c06305aa3d3413c8027172a24045c940638472020c1f283ad02e603340c98c7b045a018a066c08318fe36946e78d97019a066a04fc00300f2027c09e818b06d6049c04183ad01f205cc0148193181903e603580f9020a336a09ec1a5010603b4141829081db020c0c98da10202339205ac02304b2058a04fc07906d602d4093800307ca0eb4035809f1b4a29446c4409f875a01ac1f2813d01da15cc1148d93013e3652076c22f01d904f62f480c31b2d02d600180b500f103860c98da0816b020c1f283ad06d603840358e19016a13bc0c687551d0226145c240e1972a00f41cd89ad079206a460840c38cbe13bc0b040038186000c66f8d9b1b76224c6c64003818601e407081c3000a000c00080ef07d608b409f814f1c3224142ab89af027a2934698414f9a7e2aa46d2413f99d233140cb8ce5013e339a077cc4918fe31c44498c6e81c3030c070823b0302246c70c813f01f2080c0778c70827f336c6628c49020a0c1a07cc0ff020234c2070c0790112030c1b581ad01c2336c6d28d311c321bf46c440e18112038470c80f9029e176c09f40f9834a197c0b684db0756176407c83c482db1e743248cc50f8e04147e040e1834a33a45ca8d3f02020e6c03f829705b61a4c7d4899904421b641ef847308fa03846e7819f02da1e0209fcce71126365207cc3df0a423392061c07906d6030c000802701f2)) (q (ReplayFast.packedGroup 6 0x1d7474b8b770d5e1f0c34e803b0132082407784ff0442055449140e389d2020c16e81090a22082c387876d00f10256047801b05022de4161809518562ec41e4803b0f6a357204ac08f05022de4161801b1f1a013c01a810902da020c5ff8b83079200ec0ab83f11b02038c10a401b811e3e3410780951866384c728802900ea0b7432c820b14061c2473b85c703e23e341078281006a2de45dd803b0b9a1c747258e4f0bae09dc3158fe703ee11b409189811392006c08c4095811e3e34107828116f2099c0ac809518462e9c03a8110812b007c16e803500be3c9475486dd012905661408b791f1a083c13385c7006a30dc70d8bc100ea042401d8b6d02ae01b46578e571cba07dc094c66b02c5033e0c3805e812b0344094805e811f023c70f80950366033c2068d1d05ba00d412682ed1aee13bc07988cd035232ca067ce4d011f06cc04780951c0e09cc0678035003e06dc6ac81511c1a0064098819d175905460248056819f13a416e810904de119438f8e9706f2033a047c01f036602540ac80350436381c0ca8aa104e607c470b82dd0212023c38c871b1cee1c2c7748cab026238cc0248eaf0f0a1c7420682851ca6396468a8151177e07420d9ce631cb600d47168d8502db05b479284eb06f20d3a0acc03504fa085c0f14151810a06cc1ea815102b2196c0b384a106aa16720ccc2e109de1442088c03b00be02f60838966812b025405e8e2d1c1a387c70b8c2709d20064041802908a62eb43ae803b036e1a6a05ec0950092387c70b80571ab1025601a80950222398c7268c3b1c7600645e280bd024304146bb40bd807600a404182dd02ae02f47cb813903ba397a088c1090242020c0888c45185e13a400c8b430076009c00e4111821200d41e4819905ba13a406785110eb2083c755811103c5066601a8e4700322f446c2803b02a726e47924121803e042401a8e33186a00640cc8029177a00ec34c8f2500bd025601a80951cc6393461d82dd022a0f2472f80c51966056c4cf83df07fa04844a74095809200d40a9805717fa012402b810902fa0f243ae80951d39054e08480491cb630d416e802900ea054c7cb8e5303a7083c0f185cb14590736419828d1041072e086846b0ebd072671281151c2d02b606880ad022a35f473380fb1c4902b6056805e81f70a3c07d4041808a01044e2812b192907162e581fd04a6161a0dec22903770a6470f41b580e62eb20cec027057e326205fc083009232640628e25017e07341b7819c8363203c14582b4835f32646138bad1c4a089c065c3eb0195036611380d88157285405581e28357010412b404d809a00620d0c029004e2d020ccc06f04b502f601d80bc82fb01d40148fb682f70424226416d9d521f2a0b5c7011b0505962c681fd026a2c9a0b1c92302b7013c01a82350466085415541578076009c7bb4115809204541f280830eaa0ecc0e6836f1dd9054e01480751eed051e020803b16b504de0d78b6c822f08a4135411380fe03ee16d810500920b6207bc28f1d921cfc13640f3820a0b6c06b40ef839a355a056c0ad1c2d02be02080ae81d304ac5ae40e589d239b2071c3df1391033e2748e9c819306d42e5886d082205644e4829c818f38fc69086851cc902be02481bc810f0b7404340ab841e07c439d408b80fe0682043c04703b101f600980ee80bb01ec0dd4059821a355202ac3ad0031013e0fd81e0805b013c0168055053631da02bc6bf00b901560168c6f00ae31d4638810902fe312402c891b009e00b402a8c730472077c0288c7c80b3075c09a827880af00b463f805718de015463984e900b231f420b8c7080b300b463f84e9009e015c223811b075a0bb40b64057805a0b746384055805a31fc1c18c6f009e015463a81cb045231c408482dd02fe31240d881c5149a029414785d718f901560168c7f18de0eb404184e918e200640848279026e0072027cc7b005b07e40168d8f009e36fc6e18da91b3a24040558dc0805b01546cb804f1b16016403e8d8d0802364402b8d89003e0c8418380f700622e14055802c80af015402b407d9b2e01ec56883ad09d2015c6c4801905ba3d345c28037025e1a547cb8139150e1c7c3e28ec3011e191c0ed8f5280b301546c94057820e34ba02ac04f00aa01646d58db100823664084830705ba3ba43878e970eda01f402b8da680b3366408485a11b6240b416e8ee90e1e3a5c3b6807d00b2369a03ec10909d23a741bd8f5280f30de47a9405580aa01e4118807d010e008c04580af0082089c70c8ee90e123b6c73b81eb03e22cac071835e815f0b540b1817f03622ab2045c0190605021e02a8079046201f4020807b044e0ac203ecdbb1b4a01ec089822f01f601446e7407980f20eb400c8087046201f2043c2d514ea0b74045407d80fa010434d875d010e13a4329902d1b3d021e6e480871b49022e53a823d05e101e6200807b008207e403c8dbb044e01ac59a8107203e0b842c889350e1e1c3401186dd0eda3aac506846113a2045c6cd4079880201e2043c3e9044e01f402082030332033c07d820d0f2a05ec2d74079803201f4020806b046213ac00e808b05a9015602780551b5901c62e580f280ab01546e683ad015e01f4020806b09d21afc00e405580aa368202cc10900ae10046e4801f205a008c01481490391015e0848db1205a) (ReplayFast.packedGroup 6 0x73c10289110a32195409f408f80922d9a043c2dd00bb02e451e8f9680b71a64387869b0f8e0b7427482690305014e1e489ac80831024033403f830e1a52006c13500bd002e0068bab0082002c009805b1c1a00d4006800b021a00fc095805b008216347168e17184e3564107804f8792066201fc0410092002c02d8035009e017401f404f8092002c02d8041001a013c681858d1c5a309c6ac820f0052022a027c165001900fe05f803e808301045d5800c8083002c0098035009e010402d8c2f1a1600a406b40418016004c020804f001a014c02f805b1c8e38cc72281c5051e02a4720404f8016016c0068053008200d402781c5015901b609281fd0135017e08e89e9093602447d74041816e00d4006800b021a04ac02d805f001600d4020405f809e0034029858d038a083c0e68ae9197231544498cc0809f05040054041821a02f2006c00b00be0274009804f1c1a01b4005805f013a013c0868035001a086c05381c8801b01b4005805f013a004c027800d008200d45d68e17184e0e6c08a8083079238944e6815b1c6901b6020800b00be0274027808f028238b47128d03034e38aa02fc04100160dac0d4804f0026016c706804900160dac02081a9006a016c05d80d1009e017c0ad899f175a385c61383df0736033202fc00b06d601040d4803500b602ec0e4804f8082002c009836b009e06a404e805f081a342a02fc00b06d6010402781a9013a017a027c00b0026016c027808700da342c4118d64810f002c02d804f00bf002c01a8141039a044c5bf839b1b0a360c0438cd280b73e3437381cb043229aa027c041006a002c05d80130282013c0368d651c8e2ed47198e45020a00ec1478a86809f010401a800b01760504068804f021a012405680950736016c082805f17fa03241e4806707be273204acb7f01f62f3a02dc0270092002c01a86990df61c3c38f80f7028205aa02cc02707363f2a020c0590016004c7b68e0d00163db402c8c9900f6089c02c800b002602bc14c8d5900f6002c00980af044e0a640278035017e38b470b82e1016e3bcc0d7814100810166005810d006a01647c686e7060a072c187854114d614740a484fc80b3002c009803500b2020c02d8d6501e6328a02dc00b006a016c63480fb028232fa02dc11501e603146be405980b6016405b8caa80b7002c00980af006a01646348be1020a054a02cc00b006a03cc6c289010282360a020c1f1036100fe06c8c92803701141468eb4801b01240228cfa8017016c00d80350016100400680411c3a00fc64a812b00b201fc0de403f9c3a01ec0de400d80b6006c0058073006a06940958401022e06ac0068281015619e416e8cb6801b06940958401022e06ac0a481a1052e35da005c05b003600d40058041001a04ac02c807f037a387410281cf081224c43d0400d80b6002c01a801b0082003464a400b8016016c00d8369006a00fc044814302562ee407e8e631a3a35dc03f80da807f002c5dc805b007e32cc73189271a3900fe0b2801a8017016c00d8369006a002c0208e091752003464a8089028633fc70f85c703e22cc40288e20801b01ec11381ba8017016c00d8369006a00340448143001638fc5d98d0903460b74449803b040e38e411087788017006c1b480350112050c04a8f8d0b8e083c0f8804900a200fc0f686f70df21c2c755800b17920e6c063400b85ba3cdc005820a812b006c1b480350112050c73182dd011e02540808d1c812b1e1472f400d80b606ac0068c9f00f6089c14c8e3a801b016c00d8035001a3e342e38281041e07c405b81ab01562f7465b807505ba082c028870901aa32d2006c01b016e016c0d58cb300b6068401a807b05822f141cd8121044e01ec058902d13321bec61f8d21001a07ba036c029004e2cf202dc0950b8e006c03681fd0502381c02d85c703e20a0401a82cb00a202ac0718369003e00d406f40e3915631345eb8c9b020601d4122405b8502381c02882cb003e00d4095812d0b8e07c47c6820f050202ac5a88bd7193600ec03a82990b9a088464b840119223df423b80c10e8e1d3449186a90f56197402d81450bfd01b604a85c703fa0254140801b1c0e007c01a812b02123e34107828106d202ac499805101c601b401d814701d2254459940e380de0082036c06d19862f8c16e819a81af01d416040958036025406b80e3006a007c095804b1a06326403d81b50bda3832071c035003e02f206bc035003e006c095810902fe035c69580f518a9035e01a801f0036025405ec12b02c9025600d8095003e00d40958bad036e067204ac01b012a02dc00d4095803e0da401a80df021200d404a82dd188a2f4466082c3026d025606b893317c22d6403a803b02ae3e5c0e98cb8811f056c3bc401b811e3e3410d80950036023c7c6820f017a038c61283c903323552071c08f012a006c05e8f8d041e020c16e820b0e1239dc2e381f10e760a040278b79034218a40718b4117ba00ec10a871d178630f40948c3881c70a045bc8f8d041e020c105870f1d2e1d0c35983c908a606644a7809913860f7c0c48eb308c20e041cb81bf072230c205ec095011e3e341078281187e00a47118b79179200ec0c08d7a812b006c047828116f23e341078035012a038c165808301de2fd459d803b017903be27480830792114c0cc87530eb2))) (q (q (ReplayFast.packedGroup 6 0x1c3c1ef80ab02de019c29287e4806300f402b8d4e803f020c1cd803d00a630846cb899d0011005e00b8c2109d6041c04080e7003e379c01e8d9700432ee45d2401f802e30841e4876b08e60ec423084eb020e020407387b9107a02f41b083951b2e0d3414085c70cae3cba00bc007020e005c55f814d174a2c0c00780bd004e292200bcde700ae010c00b8085001d0046003803300e6004409880bc802f001c01e8021174900460038011001e01345d28ddd004e001c0098df91a9e3f1401880a88023001c1b381331b2d001e00f810d000d00162ec8004800f023400b8a2b1b1e03f400882db00fe3e647928007012601744a181fd004e2e7200bc08d000e0a34005801101fa005c04a802d034a208c03f82db02c2244c3be8a5501e2083c059816901ad02560058d3681270694046cdd50016367202ecda900ab002c6ef40078216001a00ec03b0039001e049800b198e025405f80930016015400880fd011a1d1404082db000e017205fccdb001633aa02ac0551326002c663405580aa025600f80bf012a002c0fa40bf99fe004c67d4055817e001e02480070706004407e805519d6062c0fe82db1f3102fe00f80bf000600b40208ce0817f004407e800b19d61d1403f8ec481532c0c066409b9bc626746c5408f80ea2fca045c00917720ab2037c037004a2a5202fc109010d015604780471d59013e05c8dd0801b3a5c3b6844e801300146fa80cf1bb2364c01a800d009e378c02a8ba1004e0024007812f1e4a352a004cd93006a013c6f180051bea376400680091bf6292c23984571a95013e6ec800d000a37d46c980091bf6013c701809d017e02a2027cd930052009c60e8bab174100367018dd905ba00146fa8109001237ec06684011bc6364c0068ba1004e00f40278c1d00ea00d402e404f816e364a006c0051bea042400f8d93005e04ac007807b00dd00166c9800d0052307400280b701990016701800d004e2e846c98dd9000a0272006cd4b0026378c6c98e03001a33d4087805f008600f40078ba1013600bc2c68c1d0256083c02780cc80bf352c7018d931bb2041401a80e8801b380c6a580131bc6364c023817701161d44107858d17420e6c0f381411c0100266c9800d1bea00240078e0300be03340448035017633d406280131bc6009c0238d4b01fe03a46ec405f81060eb40068df50026378c004800f1c06043406f8283174200ac6a58c1d09de030c0738e01008e017c67a40df9a9604146ec400d803e00d4701800d019a13a4004800f01be378c0988c1d1a96114c74b8f251bb1037e07283e50eaa3a046ec8985021202745d0400d8012003c1b48089006a050c67a801f035a096c5d08de3004e0e6c3a4807f1a95002600680091bea033e0838d4a8013004c6f183eb001a002470180cf0c661c24740878f03820e1c0bc8ba1072e170c0fe8588801b08b403d8e0301be37d40098de300860fac06781390c661e0c01380290e1238045d08c1d1db600346a5835719e9037e1168e0301be03341f48aa71bb1037e70180df174202dc60e80290b1a083c063804300e6378a06fc037004e080c067c2e11a9503160628ba0819b3634046c0cd182e02346f640cd933a37b2046c08d0ae2037c6f48bb9003e2e6c6f88f8d019a083c1058dd30e1e1c34084813b019e33ba01fc107007d034e069819f038e158c14281b881a7179c069887681bf0a6c6f640cd85ba374a037c1fd1f3100ae0378126804300ac010806f975601bc1b4806b06d609341768ab9119a0b6c6c440998006362a037c0b906d60da4126806b05da0b6c59088cc801f323c0078c85013200b2007cc8101c60144646802d01de2d3c06680df190e007c2008c8901e6003c0378c5d0fa2323c16d865f09da061c324870d1d4a1f1a04cc0e301be321c00f84e901ea2f547f580290792114c3a987590d5e3b0c1408f8d041e026464081890ee205ea07ac99d01c503be07780e2819b009c06f8c870212007c64180cd01820e6c3a3874d005a1aa476180e3006a171c140844b03e211843e440f381be321c00f836913c600b2077cbb9005903a603f808680ef01dc07340e39916002c63d40df8536322a04ecb790b1a09cc107809c81b7002c671817f1b79036627c84fb0a8a16e2066c03d019901060e181cf09ea010206bc08507b60d540b884110aa6063a065c22d019503560058401005a02e400c8b950026370c0848dbb0106292c23980d5004e2cd43de40d58016100401d801917290346005802c819b00dc641400183be0ddc1bf80008193032408281091a8d03266a081071ba9025666c8ced012a33bc0398cf916c61004679801319e21d1408482dd023e2644625409599b21d146768cf519f2020c02a801319e2042416e80c907922fa401980951156021a064c4e91d19031e03d8aca818b0dac13140bf807a2e8205ed029191d02e600580ad005a264400580ad0026367400f802d029a300c0148d9b00320f245c3803b0f6a34c2058c991005902b600580ad1b3102be0168027005205d2056c0490016000c05680af1b360da40508da5023617646d18d9d030a34c2057c0ad00160124698805705363672056c00b1b4102ae0c88a97133d02a604181830d361a641ef875d0e1e05bc1e380a2814f002c035409f8112027a04ec0830d05026e1b5810f026502560d281308123) (ReplayFast.packedGroup 6 0x3c00a8007002500560058991001e01ec0398401002e00545cf8035021200fa00bc00b1322003c0398021000a08b400d80c9023e2e8c0ae8b74802700146ea8b9d01c237ca006c00100160042003c00500160322000c0850002001c066802d1322009404c8047040a172c002851901b1001e002802d1b1e0194697807f05b60eb42758d9705da093403888cd0eb20a7c02e8c008007020c3878e970eda01e40514001800a02e40008007000a000c6d9800d18121df405c807d004a01240b0817d0eba34dc0c080dd052d003600280b9000601f401280491b66020c0b0802d0056244c5c6800d00b20f7c4cf8221052e34da006c005000f041469b40038162009400980050162058405c8dc305ba00b404483690efa302403a865919c204940484001800a00340038025002e02e40018109009201fc0008db905b62c8412682ed119a046c6db4003800a000c02480b9005a011c20482050a3213ec2a285c104420a5c011804a802f02e405380471a7e136c16e84171a76014469e4007817204240168007014e05fc20084031a7e331469c82dd13a608a469e898b051e187a003c005017200b400c804b0802100c0118b2b000e007c0ea80da800f0d9c4e98007171e005c5c9400780fe02e416d802d007603b40038dc88033001405c82db005a0d9c006890f00322e2c02b803b01da00cc6da8b2d1b71003605c802d075a003400e80a700c205440128a4b0032103c5b08b2d093e019a003c057000d00761d680a7001a00ec04180b902120544013802500b60352006c3ad0172003416d80a6801b000c0128367005a0eb400c8057014e13ac00683ad0006009400c80830172042400e8b8e801b13ac04180b9021239c4006870e804b00946c580251b62001401b8025017236a401c802f00ea0b74274803d008a00ec66e8b8901a634ca01ec005004a00e401780371b5213a405c810900ed00e60128db1000a009401c80b9007a36a201cc0251b1500de01280411b4d00be6028025805e00940058c14804b013c005801100160094066803700120f2427482dd1d1900de0028054805f002c04d4025809e0eb4017800b00722e646a18005001e01ec01b8ddf006a3c945e38025016e305201cc0891b160da401c4041805e002c0688b890076001405c800b1b620b746d4810902fe33746d680511b5e0a3c37a8221045224440cb402f80820134007807b009e00146ef81091b1600bc0fe8f9905b6350a026c0d10083010402680cc808301040058da6809b012c0178d8a808302241b48052807f00dc043403d801600b40158d33171207cc03f803b004e001a00dc2dd05c2350200ac0b91bad004e05b808c800b024c002836b0026052c6d64005807e0dac00a801b005a002c00240298016022a00ac093007e0dac00a8005800a028200ac015005a0dac0d48049000601ac1b5813d007a00a40be86990eba1f1c38780a10bb237340208db6807b0dac05085d91819006e00a803d0036073a01fc013015a00fa020c0eb014d006e020808109b6006c0268013032501360208081007a0dac02e80130636122445c8167143e1a34142819f10ee34ca01ec0a5002a0dac001804d007a008c05d80b700d900f61b58015000600f4026806300d2003c040c035040101a60358043060e0042031cb9f005e163409a804b041e01b46a4800f00860602026c00300c6010c01e80cd00d200d41b5800f009a02040478b3916ea0f248158f9c811f01ac04e801080d32e7c2c68b79041e09cc1518d4880c700f400180cd010201ac1b5808f08e6018c007804d01161a4c0b989990d622e7c60d8397005e16340fe83c900d2083c04b406380c61932036c06d055900f6013806b007a000c040839b133211cc047c305001102061b5807b00fe003c026808e8063022401c4015812a00fc00a800b00260dac69980810061011e01681cf0005005601f80470029023601688ed0005011e005808c803713d404f4015812a004c00d8047019a02a46a1801305b6305400a84ef1bcd02a600d80130136011e005801b00260dac04080130016006c6d38095008a0a340358a871b61006e04a803f0536002c6e6800b00060a34023806b05ba3cdc37a801b0e321c7c38d822103e23a043d38e970e16053c0c681411b7102960058002812b024c14d8ce480d701ac049c29b00160022035c105002634cc082806b011b000c020802c810b02e46c4403f85360022003c007007d020600380ae80e3001c0c3405d800e057a02bc0070169014e00381ac809b001c099404b800e04aa015c007005500e600389e28067226c05c4031904602e2010c3670ecd007e00580f8802f17a405c40119b2e002401080311bfe365c01980cd003e379c00b80111841005e01980cd079200c46ff801f1bce004c6fc80270012012c01c8cf9002e353a025c0131bf21ed46a74033800e365c01980a51bce02dc61080311bfe032c0078035025500ce0048d97004e012c0188dff0bb237e46ee81090066379c4c8800f017a24dc0634033801217646fc8ddd021201447028d97016e00cc61040318012365c14d8df90062033402880b7080238146108de71bba04245dc8ba50067030401e8751137a353a018c0091b2e37e401080091b2e012c01380311bce0d9c3b38ddd0022042461083c9006602f420780708067020c1d6869907e2)) (q (ReplayFast.packedGroup 2 0xa006c00b1a82002c008810705c2000e00189370f3d001e000800d0016002405b8029000e00941b4800b0012046c0098015001e01ec02180350b8e017c0f881fd18262e5c6ed839b00de1ab4060401586d200c2009c0050016306403a8f8d0b8e083c0fe8dd513520b740648f96800f002c200899100e6) (ReplayFast.packedGroup 1 0x40038005001603340048003133a3e3460c820f079200440cc8d468007002c066800d0212002c066801105ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29522 : (runProg 6 (evenMask 217) (s29522,get4 s29522 0) p29522).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h34 h50 h67 h74 h77 h83 h85 h89 h98 h115 h116 h117 h118 h125
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s29522 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4046,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u83 83),Z5597,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2015,(R (R Z6946 u18 18) u83 83),Z2015,Z2015⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7630 u58 58) u83 83),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u1 Z212 1),Z4362,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u74 Z1353 74),Z6096,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2214,(R (R Z7096 u83 83) u89 89),Z2214,Z2214⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u1 Z420 1),Z4690,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u32 Z1533 32),(R (R Z6438 u58 58) u83 83),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z2347 u77 77) u125 125),(R Z7349 u89 89),(R (R Z2347 u77 77) u125 125),(R (R Z2347 u77 77) u125 125)⟩,Z3512⟩,⟨⟨Z640,Z5139,Z640,Z640⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6791 u77 77),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u116 Z2673 116),(R (R Z7485 u77 77) u125 125),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3758⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4106,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1148,Z5707,Z1148,Z1148⟩,⟨(R u48 Z2032 48),(R (R Z6970 u83 83) u125 125),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3051 u115 115),(R Z7716 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z282,Z4438,Z282,Z282⟩,⟨(R (R Z1410 u83 83) u89 89),Z6260,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2234,Z7141,Z2234,Z2234⟩,Z3333⟩,⟨⟨(R u74 Z506 74),Z4779,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u32 Z1579 32),(R Z6642 u58 58),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2386 112),(R Z7382 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3561⟩,⟨⟨Z735,Z5217,Z735,Z735⟩,⟨Z1851,(R (R Z6815 u58 58) u83 83),Z1851,Z1851⟩,⟨Z2787,(R (R (R Z7519 u18 18) u58 58) u89 89),Z2787,Z2787⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4178,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,Z5785,Z1201,Z1201⟩,⟨(R u112 Z2073 112),(R Z7031 u58 58),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7791 u58 58),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z310,Z4514,Z310,Z310⟩,⟨(R u96 Z1446 96),(R Z6324 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),(R (R Z7171 u58 58) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3395⟩,⟨⟨Z539,Z4916,Z539,Z539⟩,⟨(R u32 Z1636 32),Z6724,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),(R (R (R Z7412 u77 77) u83 83) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3633⟩,⟨⟨Z775,Z5303,Z775,Z775⟩,⟨(R Z1920 u117 117),(R Z6862 u125 125),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7550 u18 18),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3869⟩⟩,⟨⟨⟨Z186,Z4258,Z186,Z186⟩,⟨(R u96 Z1242 96),Z6016,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,(R Z7073 u77 77),Z2136,Z2136⟩,⟨Z3223,Z7828,Z3223,Z3223⟩⟩,⟨⟨(R Z352 u67 67),Z4602,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u21 Z1486 21),(R Z6370 u18 18),(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2304,(R Z7313 u18 18),Z2304,Z2304⟩,Z3452⟩,⟨⟨Z590,Z5062,Z590,Z590⟩,⟨(R u96 Z1656 96),(R Z6765 u18 18),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2475 112),(R Z7454 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3675⟩,⟨⟨(R Z933 u114 114),Z5534,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1978,(R Z6898 u58 58),Z1978,Z1978⟩,⟨Z2978,(R Z7601 u83 83),Z2978,Z2978⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4062,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z5658,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z2019,(R Z6952 u18 18),Z2019,Z2019⟩,⟨Z3028,(R Z7698 u89 89),Z3028,Z3028⟩⟩,⟨⟨(R u65 Z233 65),Z4382,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1363,(R Z6110 u77 77),Z1363,Z1363⟩,⟨Z2219,(R Z7103 u83 83),Z2219,Z2219⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u1 Z426 1),Z4706,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u96 Z1556 96),(R Z6520 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z7363,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3519⟩,⟨⟨Z671,Z5146,Z671,Z671⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6797 u18 18),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R (R Z7490 u18 18) u83 83) u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4130,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u21 Z1161 21),Z5723,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u48 Z2044 48),(R Z6990 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3078 u52 52) u58 58),(R (R Z7729 u89 89) u125 125),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z289,Z4470,Z289,Z289⟩,⟨(R u32 Z1418 32),(R Z6282 u58 58),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2238,Z7148,Z2238,Z2238⟩,Z3351⟩,⟨⟨(R u74 Z510 74),Z4850,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1599 96),Z6696,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),(R Z7395 u58 58),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3572⟩,⟨⟨Z740,Z5242,Z740,Z740⟩,⟨(R u116 Z1864 116),(R Z6832 u89 89),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2807,(R Z7532 u18 18),Z2807,Z2807⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4198,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u32 Z1210 32),Z5859,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,(R Z7054 u18 18),Z2084,Z2084⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7796 u125 125),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z322,Z4530,Z322,Z322⟩,⟨(R u96 Z1456 96),(R Z6342 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2273 112),(R (R Z7296 u77 77) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3427⟩,⟨⟨Z545,Z4968,Z545,Z545⟩,⟨(R u96 Z1644 96),Z6732,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),(R (R Z7419 u77 77) u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3644⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5309,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u34 Z1931 34),(R Z6868 u125 125),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7563 u18 18) u125 125),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,Z3873⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4274,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1255,Z6030,Z1255,Z1255⟩,⟨(R u74 Z2169 74),(R (R Z7079 u58 58) u77 77),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3254,(R Z7851 u125 125),Z3254,Z3254⟩⟩,⟨⟨Z360,Z4626,Z360,Z360⟩,⟨(R (R (R Z1515 u77 77) u89 89) u125 125),(R Z6386 u18 18),(R (R (R Z1515 u77 77) u89 89) u125 125),(R (R (R Z1515 u77 77) u89 89) u125 125)⟩,⟨Z2312,(R (R Z7319 u18 18) u125 125),Z2312,Z2312⟩,Z3460⟩,⟨⟨(R u74 Z606 74),Z5070,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6771,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2479 112),(R (R Z7460 u77 77) u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3701⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5538,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1993,(R Z6919 u83 83),Z1993,Z1993⟩,⟨Z2991,(R Z7605 u83 83),Z2991,Z2991⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4070,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 Z1103 21),Z5663,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2023,(R (R Z6958 u18 18) u125 125),Z2023,Z2023⟩,⟨Z3037,(R (R Z7704 u89 89) u125 125),Z3037,Z3037⟩⟩,⟨⟨Z262,Z4402,Z262,Z262⟩,⟨Z1376,(R Z6120 u83 83),Z1376,Z1376⟩,⟨Z2226,(R Z7119 u89 89),Z2226,Z2226⟩,Z3320⟩,⟨⟨(R u74 Z486 74),Z4722,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1560 96),(R (R Z6530 u89 89) u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2362 48),Z7370,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3525⟩,⟨⟨(R Z694 u10 10),Z5183,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1814 u67 67) u115 115),(R (R Z6803 u18 18) u58 58),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u118 Z2775 118),(R (R Z7497 u18 18) u83 83),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3821⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4148,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1173,Z5733,Z1173,Z1173⟩,⟨(R u48 Z2050 48),Z7007,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z3087 116),Z7769,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z295,Z4484,Z295,Z295⟩,⟨(R u32 Z1425 32),(R (R Z6294 u18 18) u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z7154,Z2242,Z2242⟩,Z3375⟩,⟨⟨Z518,Z4857,Z518,Z518⟩,⟨(R u96 Z1604 96),(R Z6712 u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7400 u18 18) u77 77) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3614⟩,⟨⟨Z749,Z5263,Z749,Z749⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6838 u89 89) u125 125),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2821,(R (R Z7538 u18 18) u125 125),Z2821,Z2821⟩,Z3858⟩⟩,⟨⟨⟨Z160,Z4212,Z160,Z160⟩,⟨(R u32 Z1219 32),(R Z5895 u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2110,Z7060,Z2110,Z2110⟩,⟨(R Z3181 u58 58),(R Z7802 u125 125),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z334,Z4542,Z334,Z334⟩,⟨(R u21 Z1474 21),(R (R Z6349 u18 18) u83 83),(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2280 112),(R Z7303 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3434⟩,⟨⟨(R Z559 u67 67),Z5003,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1648 96),(R Z6737 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),(R (R Z7435 u77 77) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3651⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5459,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1954,(R (R Z6882 u58 58) u125 125),Z1954,Z1954⟩,⟨(R u116 Z2873 116),(R (R Z7579 u83 83) u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4294,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1280 u17 17) u57 57),(R Z6046 u18 18),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R Z2183 u98 98),(R (R Z7084 u18 18) u89 89),(R Z2183 u98 98),(R Z2183 u98 98)⟩,(R Z3259 u125 125)⟩,⟨⟨Z380,Z4642,Z380,Z380⟩,⟨Z1519,(R (R Z6392 u18 18) u58 58),Z1519,Z1519⟩,⟨Z2318,(R Z7325 u83 83),Z2318,Z2318⟩,Z3465⟩,⟨⟨Z628,Z5083,Z628,Z628⟩,⟨(R u34 Z1725 34),(R Z6778 u125 125),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2483 112),(R Z7466 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3710⟩,⟨⟨Z989,Z5564,Z989,Z989⟩,⟨Z2002,(R (R Z6932 u18 18) u77 77),Z2002,Z2002⟩,⟨(R Z2997 u114 114),(R (R Z7611 u83 83) u125 125),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4082,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u118 Z1139 118),Z5697,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2027,(R Z6964 u83 83),Z2027,Z2027⟩,⟨(R Z3046 u115 115),(R Z7710 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z272,Z4418,Z272,Z272⟩,⟨Z1396,(R Z6234 u77 77),Z1396,Z1396⟩,⟨Z2230,(R (R Z7125 u58 58) u89 89),Z2230,Z2230⟩,Z3326⟩,⟨⟨(R u74 Z497 74),Z4751,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1575 32),Z6594,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2376 112),(R Z7376 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3555⟩,⟨⟨(R u74 Z715 74),Z5189,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u34 Z1820 34),(R Z6809 u83 83),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z7513 u18 18) u89 89),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4166,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1196 u83 83) u85 85),Z5745,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u112 Z2065 112),Z7018,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3108,Z7778,Z3108,Z3108⟩⟩,⟨⟨Z299,Z4502,Z299,Z299⟩,⟨(R u32 Z1432 32),(R (R Z6308 u77 77) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),(R Z7167 u58 58),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3388⟩,⟨⟨Z529,Z4900,Z529,Z529⟩,⟨(R u96 Z1608 96),(R Z6718 u83 83),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),(R (R Z7407 u18 18) u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3618⟩,⟨⟨(R Z771 u77 77),Z5267,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1899,(R Z6855 u125 125),Z1899,Z1899⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7544 u18 18),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z3862⟩⟩,⟨⟨⟨Z164,Z4230,Z164,Z164⟩,⟨(R u96 Z1235 96),(R Z5974 u18 18),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2131,(R Z7067 u125 125),Z2131,Z2131⟩,⟨(R u118 Z3202 118),(R Z7815 u58 58),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z347 u67 67),Z4558,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 Z1481 21),(R (R Z6359 u18 18) u89 89),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2287 112),(R (R Z7307 u18 18) u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3445⟩,⟨⟨(R Z564 u67 67),Z5015,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1652 96),(R Z6745 u58 58),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z7441 u58 58) u77 77) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3666⟩,⟨⟨Z921,Z5524,Z921,Z921⟩,⟨(R u118 Z1966 118),Z6892,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u113 Z2927 113),(R (R (R Z7585 u58 58) u83 83) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4322,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u74 Z1347 74),Z6066,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2204,(R Z7091 u18 18),Z2204,Z2204⟩,Z3264⟩,⟨⟨Z404,Z4674,Z404,Z404⟩,⟨(R u32 Z1523 32),(R (R Z6400 u18 18) u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2343 u77 77),(R (R Z7331 u83 83) u125 125),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3503⟩,⟨⟨Z633,Z5104,Z633,Z633⟩,⟨(R u50 (R u34 Z1729 34) 50),(R Z6784 u77 77),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u113 Z2519 113),(R Z7472 u77 77),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3722⟩,⟨⟨Z1029,Z5580,Z1029,Z1029⟩,⟨Z2009,(R Z6938 u77 77),Z2009,Z2009⟩,⟨Z3006,(R (R Z7617 u83 83) u125 125),Z3006,Z3006⟩,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4050,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u21 Z1044 21),Z5603,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2016,(R (R Z6948 u18 18) u89 89),Z2016,Z2016⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7631 u58 58) u83 83) u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z4370,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R Z1355 u89 89),(R Z6098 u125 125),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2215,(R Z7098 u83 83),Z2215,Z2215⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u1 Z421 1),Z4694,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u32 Z1534 32),(R Z6444 u83 83),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,(R (R Z7350 u58 58) u89 89),Z2348,Z2348⟩,Z3514⟩,⟨⟨Z641,Z5143,Z641,Z641⟩,⟨Z1765,(R (R Z6792 u77 77) u125 125),Z1765,Z1765⟩,⟨(R u116 Z2674 116),(R (R Z7486 u58 58) u77 77),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3759⟩⟩,⟨⟨⟨Z35,Z4114,Z35,Z35⟩,⟨(R u21 Z1152 21),Z5712,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u48 Z2035 48),(R Z6984 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3052,(R (R Z7717 u89 89) u125 125),Z3052,Z3052⟩⟩,⟨⟨Z283,Z4446,Z283,Z283⟩,⟨(R (R Z1412 u83 83) u89 89),Z6266,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2235,(R Z7142 u58 58),Z2235,Z2235⟩,Z3335⟩,⟨⟨(R u74 Z507 74),Z4802,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u32 Z1580 32),Z6648,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R Z7392 u58 58),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3563⟩,⟨⟨Z737,Z5223,Z737,Z737⟩,⟨(R u116 Z1852 116),(R Z6816 u83 83),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2795,(R (R Z7520 u18 18) u89 89),Z2795,Z2795⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4182,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u32 Z1203 32),Z5834,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),(R Z7034 u58 58),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7792,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z318,Z4518,Z318,Z318⟩,⟨(R u96 Z1450 96),(R Z6334 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2260 48),(R Z7172 u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3397⟩,⟨⟨Z541,Z4926,Z541,Z541⟩,⟨(R u32 Z1638 32),(R Z6728 u58 58),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2429 112),(R (R Z7414 u77 77) u83 83),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3639⟩,⟨⟨Z777,Z5304,Z777,Z777⟩,⟨(R Z1922 u117 117),Z6865,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2840,(R (R Z7551 u18 18) u125 125),Z2840,Z2840⟩,Z3870⟩⟩,⟨⟨⟨Z187,Z4262,Z187,Z187⟩,⟨(R u96 Z1244 96),Z6022,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u34 Z2138 34),(R Z7074 u77 77),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3234,(R (R Z7831 u58 58) u125 125),Z3234,Z3234⟩⟩,⟨⟨Z353,Z4606,Z353,Z353⟩,⟨Z1489,(R Z6371 u18 18),Z1489,Z1489⟩,⟨Z2305,(R Z7316 u18 18),Z2305,Z2305⟩,Z3454⟩,⟨⟨(R Z591 u10 10),Z5064,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1657 96),(R Z6766 u83 83),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2476 112),(R Z7457 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3680⟩,⟨⟨(R Z934 u114 114),Z5535,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1988,Z6899,Z1988,Z1988⟩,⟨Z2984,(R (R Z7602 u58 58) u83 83),Z2984,Z2984⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4064,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z5660,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z2020,(R Z6955 u18 18),Z2020,Z2020⟩,⟨Z3031,(R Z7701 u89 89),Z3031,Z3031⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z4386,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1372,(R Z6111 u77 77),Z1372,Z1372⟩,⟨Z2223,(R (R Z7104 u58 58) u83 83),Z2223,Z2223⟩,Z3317⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4714,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u96 Z1557 96),(R (R Z6522 u58 58) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),(R Z7367 u58 58),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3521⟩,⟨⟨Z679,Z5147,Z679,Z679⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6798 u18 18),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7492 u18 18) u83 83),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4134,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 Z1163 21),Z5727,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u48 Z2045 48),(R (R Z6991 u89 89) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z3080 116),(R (R Z7730 u58 58) u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z292,Z4474,Z292,Z292⟩,⟨(R u32 Z1419 32),(R Z6284 u58 58),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2239,(R Z7149 u58 58),Z2239,Z2239⟩,Z3352⟩,⟨⟨(R u74 Z511 74),Z4852,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1600 96),(R Z6700 u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2399,(R (R Z7396 u58 58) u125 125),Z2399,Z2399⟩,Z3579⟩,⟨⟨Z744,Z5247,Z744,Z744⟩,⟨(R Z1866 u98 98),(R Z6835 u89 89),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7535 u18 18),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3855⟩⟩,⟨⟨⟨Z141,Z4202,Z141,Z141⟩,⟨(R u32 Z1212 32),Z5865,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7055 u83 83),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3158,Z7799,Z3158,Z3158⟩⟩,⟨⟨Z323,Z4534,Z323,Z323⟩,⟨(R u96 Z1457 96),(R Z6344 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2274 112),(R Z7298 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3428⟩,⟨⟨Z548,Z4992,Z548,Z548⟩,⟨(R u96 Z1645 96),(R Z6733 u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7420 u58 58) u77 77) u83 83),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3645⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5362,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1933,(R Z6878 u58 58),Z1933,Z1933⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z7564 u18 18) u58 58),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,Z3874⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4278,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1275 u17 17),Z6032,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨(R u74 Z2172 74),(R Z7080 u77 77),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3255⟩,⟨⟨Z377,Z4630,Z377,Z377⟩,⟨(R (R (R Z1516 u77 77) u85 85) u125 125),(R Z6387 u18 18),(R (R (R Z1516 u77 77) u85 85) u125 125),(R (R (R Z1516 u77 77) u85 85) u125 125)⟩,⟨Z2313,(R (R Z7321 u83 83) u89 89),Z2313,Z2313⟩,Z3462⟩,⟨⟨Z616,Z5071,Z616,Z616⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6772,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2480 112),(R Z7461 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3703⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5539,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1996,(R Z6921 u89 89),Z1996,Z1996⟩,⟨(R Z2993 u114 114),(R Z7608 u83 83),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4074,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1121 u18 18) u54 54),Z5666,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2024,(R (R Z6960 u83 83) u89 89),Z2024,Z2024⟩,⟨Z3038,(R Z7705 u89 89),Z3038,Z3038⟩⟩,⟨⟨Z263,Z4406,Z263,Z263⟩,⟨Z1380,Z6140,Z1380,Z1380⟩,⟨Z2227,(R Z7120 u89 89),Z2227,Z2227⟩,Z3321⟩,⟨⟨(R u74 Z488 74),Z4726,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1561 96),(R (R Z6532 u89 89) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2363 48),Z7373,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3531⟩,⟨⟨Z695,Z5184,Z695,Z695⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6804 u18 18),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u118 Z2776 118),(R (R (R Z7498 u18 18) u58 58) u83 83),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4150,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,Z5737,Z1184,Z1184⟩,⟨(R u112 Z2058 112),Z7009,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u116 Z3093 116),(R Z7773 u58 58),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z296,Z4490,Z296,Z296⟩,⟨(R u32 Z1426 32),(R (R Z6298 u77 77) u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),(R Z7155 u58 58),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3378⟩,⟨⟨Z519,Z4858,Z519,Z519⟩,⟨(R u96 Z1605 96),Z6713,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),(R (R Z7402 u18 18) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3615⟩,⟨⟨Z767,Z5264,Z767,Z767⟩,⟨(R (R Z1894 u33 33) u53 53),Z6849,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2822,(R Z7539 u18 18),Z2822,Z2822⟩,Z3859⟩⟩,⟨⟨⟨Z161,Z4214,Z161,Z161⟩,⟨(R u32 Z1221 32),Z5954,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2116,Z7064,Z2116,Z2116⟩,⟨(R Z3182 u54 54),(R Z7812 u58 58),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z335,Z4546,Z335,Z335⟩,⟨Z1476,(R (R Z6350 u18 18) u83 83),Z1476,Z1476⟩,⟨(R u112 Z2281 112),(R (R Z7304 u58 58) u77 77),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3436⟩,⟨⟨(R Z560 u67 67),Z5005,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1649 96),Z6739,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),(R (R Z7436 u77 77) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3661⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5505,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u118 Z1958 118),(R Z6887 u18 18),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z7580 u83 83) u89 89),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4298,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1307,(R Z6048 u18 18),Z1307,Z1307⟩,⟨Z2189,(R Z7086 u18 18),Z2189,Z2189⟩,(R Z3260 u125 125)⟩,⟨⟨Z386,Z4646,Z386,Z386⟩,⟨(R u32 Z1520 32),(R Z6394 u18 18),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,(R Z7328 u83 83),Z2326,Z2326⟩,Z3467⟩,⟨⟨Z630,Z5091,Z630,Z630⟩,⟨(R u50 (R u34 Z1726 34) 50),(R (R Z6779 u18 18) u77 77),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2484 112),(R (R Z7467 u77 77) u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3716⟩,⟨⟨(R Z1014 u52 52),Z5565,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2004,(R (R Z6933 u77 77) u83 83),Z2004,Z2004⟩,⟨(R Z2998 u114 114),(R Z7614 u83 83),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4090,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 Z1140 118),Z5700,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2028,(R Z6967 u83 83),Z2028,Z2028⟩,⟨(R Z3047 u115 115),(R (R Z7711 u89 89) u125 125),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z276,Z4422,Z276,Z276⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6238 u18 18),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2231,(R Z7126 u89 89),Z2231,Z2231⟩,Z3327⟩,⟨⟨(R u74 Z498 74),Z4757,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1576 32),Z6616,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2377 112),Z7379,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3557⟩,⟨⟨(R u74 Z716 74),Z5192,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u34 Z1822 34),(R Z6810 u83 83),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R (R Z7514 u18 18) u89 89),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4170,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1197 u83 83) u85 85),Z5746,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u112 Z2067 112),(R Z7019 u58 58),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3109,(R Z7779 u58 58),Z3109,Z3109⟩⟩,⟨⟨Z300,Z4506,Z300,Z300⟩,⟨(R u96 Z1440 96),(R Z6314 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z7168,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3392⟩,⟨⟨Z530,Z4903,Z530,Z530⟩,⟨Z1624,(R Z6720 u89 89),Z1624,Z1624⟩,⟨(R u48 Z2409 48),(R (R (R Z7408 u18 18) u58 58) u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3619⟩,⟨⟨(R Z772 u77 77),Z5271,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1901,Z6856,Z1901,Z1901⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7545 u18 18) u125 125),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3863⟩⟩,⟨⟨⟨Z165,Z4234,Z165,Z165⟩,⟨(R u96 Z1236 96),(R Z5978 u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2133,(R (R Z7068 u18 18) u77 77),Z2133,Z2133⟩,⟨(R Z3207 u125 125),(R (R Z7816 u58 58) u125 125),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R Z348 u67 67),Z4566,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u21 Z1483 21),(R Z6366 u18 18),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2295,(R (R Z7309 u18 18) u89 89),Z2295,Z2295⟩,Z3446⟩,⟨⟨Z565,Z5053,Z565,Z565⟩,⟨(R u96 Z1653 96),Z6746,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2472 112),(R (R Z7442 u77 77) u89 89),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3668⟩,⟨⟨Z926,Z5526,Z926,Z926⟩,⟨(R u118 Z1970 118),Z6893,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2933 113),(R (R Z7586 u83 83) u89 89),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4326,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u74 Z1349 74),Z6088,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2205,(R (R Z7092 u18 18) u58 58),Z2205,Z2205⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z405,Z4678,Z405,Z405⟩,⟨(R u32 Z1530 32),(R (R Z6408 u83 83) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R (R Z2344 u77 77) u125 125),(R Z7344 u89 89),(R (R Z2344 u77 77) u125 125),(R (R Z2344 u77 77) u125 125)⟩,Z3505⟩,⟨⟨Z634,Z5114,Z634,Z634⟩,⟨(R u34 Z1730 34),(R Z6785 u77 77),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R Z7473 u77 77) u125 125),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,Z3724⟩,⟨⟨(R u116 Z1030 116),Z5583,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2010,(R Z6942 u77 77),Z2010,Z2010⟩,⟨Z3009,(R (R Z7627 u58 58) u83 83),Z3009,Z3009⟩,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4054,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1056 21),Z5649,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z2017,(R Z6950 u18 18),Z2017,Z2017⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z7632 u83 83) u125 125),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z221 65),Z4374,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,(R Z6100 u125 125),Z1360,Z1360⟩,⟨Z2217,(R Z7099 u83 83),Z2217,Z2217⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u1 Z423 1),Z4698,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1535 32),(R (R Z6448 u83 83) u125 125),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R Z7351 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3515⟩,⟨⟨Z643,Z5144,Z643,Z643⟩,⟨Z1770,(R (R Z6793 u18 18) u83 83),Z1770,Z1770⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R (R Z7487 u58 58) u77 77) u125 125),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4122,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1159 21),Z5718,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2038 48),(R Z6985 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3074 u52 52) u58 58),(R (R Z7727 u58 58) u89 89),(R (R Z3074 u52 52) u58 58),(R (R Z3074 u52 52) u58 58)⟩⟩,⟨⟨Z287,Z4450,Z287,Z287⟩,⟨Z1413,Z6280,Z1413,Z1413⟩,⟨Z2236,Z7143,Z2236,Z2236⟩,Z3337⟩,⟨⟨(R u74 Z508 74),Z4827,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u32 Z1581 32),(R Z6652 u125 125),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),Z7393,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3564⟩,⟨⟨Z738,Z5224,Z738,Z738⟩,⟨Z1853,(R (R Z6817 u83 83) u125 125),Z1853,Z1853⟩,⟨Z2796,(R (R (R Z7521 u18 18) u89 89) u125 125),Z2796,Z2796⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4186,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u32 Z1206 32),Z5849,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2076 112),(R (R Z7035 u58 58) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3128 u57 57),(R Z7794 u58 58),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z320,Z4522,Z320,Z320⟩,⟨(R u96 Z1451 96),(R (R Z6338 u58 58) u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2261 48),(R (R Z7293 u18 18) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3399⟩,⟨⟨Z542,Z4927,Z542,Z542⟩,⟨(R u32 Z1642 32),Z6729,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),(R (R Z7415 u77 77) u83 83),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3641⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5305,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1923 u117 117),(R Z6866 u58 58),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2861 u52 52) u54 54),(R (R Z7561 u18 18) u58 58),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩,Z3871⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4266,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1245 96),(R Z6026 u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2159 u10 10) u58 58),(R Z7075 u77 77),(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨Z3235,(R Z7832 u125 125),Z3235,Z3235⟩⟩,⟨⟨Z354,Z4614,Z354,Z354⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z6372 u18 18),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2307,(R (R Z7317 u18 18) u58 58),Z2307,Z2307⟩,Z3455⟩,⟨⟨(R u74 Z593 74),Z5068,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1658 96),(R Z6768 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2477 112),(R (R Z7458 u58 58) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3684⟩,⟨⟨Z941,Z5536,Z941,Z941⟩,⟨Z1989,(R Z6900 u125 125),Z1989,Z1989⟩,⟨Z2985,(R Z7603 u83 83),Z2985,Z2985⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4066,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z5661,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z2021,(R (R Z6956 u18 18) u58 58),Z2021,Z2021⟩,⟨Z3032,(R (R Z7702 u58 58) u89 89),Z3032,Z3032⟩⟩,⟨⟨Z247,Z4390,Z247,Z247⟩,⟨Z1374,(R Z6112 u77 77),Z1374,Z1374⟩,⟨Z2224,(R Z7105 u83 83),Z2224,Z2224⟩,Z3318⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4718,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1558 96),(R (R Z6524 u58 58) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),Z7368,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3522⟩,⟨⟨Z680,Z5160,Z680,Z680⟩,⟨Z1796,(R Z6799 u18 18),Z1796,Z1796⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7493 u18 18) u83 83),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4142,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 Z1164 21),Z5728,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2047 48),Z7001,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3081,(R (R (R Z7731 u58 58) u89 89) u125 125),Z3081,Z3081⟩⟩,⟨⟨Z293,Z4478,Z293,Z293⟩,⟨(R u32 Z1420 32),Z6288,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2240,Z7150,Z2240,Z2240⟩,Z3359⟩,⟨⟨Z512,Z4854,Z512,Z512⟩,⟨(R u96 Z1601 96),(R (R Z6706 u58 58) u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,(R Z7397 u125 125),Z2401,Z2401⟩,Z3591⟩,⟨⟨Z747,Z5248,Z747,Z747⟩,⟨Z1871,(R (R Z6836 u58 58) u89 89),Z1871,Z1871⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7536 u18 18) u58 58),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3856⟩⟩,⟨⟨⟨Z158,Z4206,Z158,Z158⟩,⟨(R u32 Z1215 32),Z5870,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7057 u89 89),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7800 u58 58),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z326,Z4536,Z326,Z326⟩,⟨(R u96 Z1458 96),(R (R Z6346 u77 77) u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2275 112),(R Z7299 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3432⟩,⟨⟨Z550,Z4996,Z550,Z550⟩,⟨(R u96 Z1646 96),(R Z6734 u18 18),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),(R (R Z7421 u77 77) u83 83),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3647⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5368,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1948 u54 54),Z6879,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2870 118),(R (R (R Z7565 u18 18) u58 58) u125 125),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3875⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4282,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R (R Z1278 u17 17) u57 57),(R Z6042 u77 77),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u74 Z2178 74),(R (R Z7081 u77 77) u125 125),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3256⟩,⟨⟨Z378,Z4634,Z378,Z378⟩,⟨(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),(R Z6388 u18 18),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125)⟩,⟨Z2314,(R Z7323 u83 83),Z2314,Z2314⟩,Z3463⟩,⟨⟨Z621,Z5072,Z621,Z621⟩,⟨(R u34 Z1723 34),(R Z6776 u58 58),(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2481 112),(R Z7464 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3704⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5540,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1999,Z6930,Z1999,Z1999⟩,⟨(R Z2994 u114 114),(R (R Z7609 u58 58) u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4078,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1134 118),Z5671,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2025,(R Z6962 u83 83),Z2025,Z2025⟩,⟨Z3041,(R Z7708 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z267,Z4410,Z267,Z267⟩,⟨Z1383,Z6156,Z1383,Z1383⟩,⟨Z2228,(R Z7121 u89 89),Z2228,Z2228⟩,Z3323⟩,⟨⟨(R u74 Z489 74),Z4730,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1572,Z6572,Z1572,Z1572⟩,⟨(R u48 Z2364 48),(R Z7374 u58 58),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3540⟩,⟨⟨(R Z697 u10 10),Z5185,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1817 u67 67) u115 115),(R (R Z6805 u18 18) u125 125),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u118 Z2780 118),(R (R Z7499 u18 18) u83 83),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3824⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4154,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1194,Z5743,Z1194,Z1194⟩,⟨(R u112 Z2061 112),(R Z7013 u58 58),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u116 Z3098 116),Z7774,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z297,Z4494,Z297,Z297⟩,⟨(R u32 Z1430 32),(R (R Z6300 u77 77) u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z7156,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3384⟩,⟨⟨Z522,Z4863,Z522,Z522⟩,⟨(R u96 Z1606 96),(R Z6716 u77 77),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),(R (R Z7403 u18 18) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3616⟩,⟨⟨Z768,Z5265,Z768,Z768⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6853 u58 58),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2823,(R Z7542 u18 18),Z2823,Z2823⟩,Z3860⟩⟩,⟨⟨⟨Z162,Z4218,Z162,Z162⟩,⟨(R u96 Z1229 96),Z5956,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2121,(R Z7065 u58 58),Z2121,Z2121⟩,⟨(R (R Z3184 u54 54) u58 58),Z7813,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z336,Z4550,Z336,Z336⟩,⟨(R u21 Z1477 21),(R (R Z6352 u18 18) u83 83),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2285 112),(R Z7305 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3437⟩,⟨⟨(R Z562 u67 67),Z5006,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1650 96),Z6741,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2461 48),(R (R Z7437 u77 77) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3663⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5510,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1959,(R Z6888 u83 83),Z1959,Z1959⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R Z7581 u83 83) u89 89),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩,Z3880⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4306,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R Z1330 u10 10) u58 58),(R Z6052 u83 83),(R (R Z1330 u10 10) u58 58),(R (R Z1330 u10 10) u58 58)⟩,⟨Z2197,(R Z7087 u18 18),Z2197,Z2197⟩,(R Z3261 u125 125)⟩,⟨⟨Z401,Z4654,Z401,Z401⟩,⟨(R u32 Z1521 32),(R (R Z6397 u18 18) u125 125),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2332,(R (R Z7329 u58 58) u83 83),Z2332,Z2332⟩,Z3500⟩,⟨⟨Z631,Z5097,Z631,Z631⟩,⟨(R u34 Z1727 34),(R (R Z6780 u77 77) u83 83),(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u112 Z2485 112),(R Z7470 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3719⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5574,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z2006,(R (R Z6935 u77 77) u89 89),Z2006,Z2006⟩,⟨Z2999,(R (R Z7615 u58 58) u83 83),Z2999,Z2999⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u118 Z1141 118),Z5704,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2029,(R (R Z6968 u58 58) u83 83),Z2029,Z2029⟩,⟨(R Z3049 u115 115),(R Z7714 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z277,Z4426,Z277,Z277⟩,⟨(R (R Z1408 u83 83) u89 89),(R Z6244 u83 83),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2232,(R (R Z7127 u89 89) u125 125),Z2232,Z2232⟩,Z3328⟩,⟨⟨(R u74 Z500 74),Z4763,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1577 32),(R Z6618 u58 58),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2378 112),(R Z7380 u58 58),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3559⟩,⟨⟨(R Z721 u77 77),Z5203,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1827,(R Z6811 u83 83),Z1827,Z1827⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z7515 u18 18) u89 89),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4172,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u85 85),Z5749,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2070 112),Z7020,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3115,Z7780,Z3115,Z3115⟩⟩,⟨⟨Z308,Z4510,Z308,Z308⟩,⟨(R u96 Z1444 96),(R Z6318 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2254 48),(R Z7169 u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3393⟩,⟨⟨Z531,Z4904,Z531,Z531⟩,⟨(R u32 Z1628 32),Z6722,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2410 48),(R (R Z7409 u18 18) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3620⟩,⟨⟨(R Z773 u77 77),Z5280,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1906,(R Z6860 u58 58),Z1906,Z1906⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7548 u18 18),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3866⟩⟩,⟨⟨⟨Z184,Z4236,Z184,Z184⟩,⟨(R u96 Z1238 96),(R Z5986 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2134,(R (R Z7069 u77 77) u83 83),Z2134,Z2134⟩,⟨Z3211,(R Z7817 u125 125),Z3211,Z3211⟩⟩,⟨⟨(R Z349 u67 67),Z4570,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u21 Z1484 21),(R Z6368 u18 18),(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2301,(R Z7311 u18 18),Z2301,Z2301⟩,Z3447⟩,⟨⟨(R Z586 u10 10),Z5057,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1654 96),(R Z6747 u125 125),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7443 u77 77) u89 89) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3670⟩,⟨⟨Z930,Z5529,Z930,Z930⟩,⟨(R Z1972 u98 98),Z6894,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2942 u89 89) u125 125),(R (R (R Z7587 u83 83) u89 89) u125 125),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4350,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u74 Z1350 74),(R Z6090 u58 58),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2209,(R Z7093 u18 18),Z2209,Z2209⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z406,Z4682,Z406,Z406⟩,⟨(R u32 Z1531 32),(R Z6414 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z2345 u77 77) u125 125),(R Z7345 u89 89),(R (R Z2345 u77 77) u125 125),(R (R Z2345 u77 77) u125 125)⟩,Z3506⟩,⟨⟨Z637,Z5122,Z637,Z637⟩,⟨(R u50 (R u34 Z1731 34) 50),(R Z6786 u77 77),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u116 Z2671 116),(R (R Z7483 u58 58) u77 77),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3741⟩,⟨⟨(R u116 Z1031 116),Z5585,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2013,(R (R Z6943 u58 58) u77 77),Z2013,Z2013⟩,⟨Z3018,(R Z7628 u83 83),Z3018,Z3018⟩,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4058,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5657,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z2018,(R Z6951 u18 18),Z2018,Z2018⟩,⟨Z3026,(R Z7697 u89 89),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z227 65),Z4378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1362,Z6108,Z1362,Z1362⟩,⟨Z2218,(R Z7100 u83 83),Z2218,Z2218⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u1 Z424 1),Z4702,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1546 96),(R Z6506 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),(R (R Z7352 u89 89) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3517⟩,⟨⟨Z644,Z5145,Z644,Z644⟩,⟨(R (R Z1788 u33 33) u51 51),(R (R Z6795 u18 18) u89 89),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7488 u77 77) u125 125),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3761⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4124,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u21 Z1160 21),Z5720,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2039 48),(R (R Z6989 u58 58) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3075 u58 58),(R Z7728 u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z288,Z4454,Z288,Z288⟩,⟨(R u32 Z1414 32),(R Z6281 u58 58),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2237,Z7145,Z2237,Z2237⟩,Z3339⟩,⟨⟨(R u74 Z509 74),Z4848,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u32 Z1582 32),(R Z6692 u58 58),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),(R Z7394 u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3566⟩,⟨⟨Z739,Z5236,Z739,Z739⟩,⟨(R u116 Z1854 116),(R Z6831 u89 89),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2797,(R Z7531 u18 18),Z2797,Z2797⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4190,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u32 Z1209 32),Z5853,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,(R Z7053 u77 77),Z2083,Z2083⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7795 u58 58) u125 125),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z321,Z4526,Z321,Z321⟩,⟨(R u96 Z1452 96),(R (R Z6340 u58 58) u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2269 112),(R (R Z7294 u77 77) u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3424⟩,⟨⟨Z544,Z4932,Z544,Z544⟩,⟨(R u96 Z1643 96),(R Z6730 u125 125),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),(R (R Z7416 u77 77) u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3642⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5306,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,Z6867,Z1924,Z1924⟩,⟨(R Z2865 u52 52),(R Z7562 u18 18),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3872⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4270,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1247 96),(R Z6028 u125 125),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u74 Z2166 74),(R Z7078 u77 77),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3236,(R Z7849 u58 58),Z3236,Z3236⟩⟩,⟨⟨Z357,Z4618,Z357,Z357⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R Z6385 u18 18),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨Z2311,(R Z7318 u18 18),Z2311,Z2311⟩,Z3456⟩,⟨⟨(R u74 Z595 74),Z5069,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6770,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2478 112),(R Z7459 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3699⟩,⟨⟨Z953,Z5537,Z953,Z953⟩,⟨Z1990,(R Z6918 u18 18),Z1990,Z1990⟩,⟨Z2988,(R (R Z7604 u83 83) u125 125),Z2988,Z2988⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z5662,Z1095,Z1095⟩,⟨Z2022,(R Z6957 u18 18),Z2022,Z2022⟩,⟨Z3035,(R Z7703 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z261,Z4398,Z261,Z261⟩,⟨Z1375,(R Z6114 u18 18),Z1375,Z1375⟩,⟨Z2225,(R (R Z7106 u83 83) u125 125),Z2225,Z2225⟩,Z3319⟩,⟨⟨(R u65 Z447 65),Z4720,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1559 96),(R Z6528 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R Z7369 u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3524⟩,⟨⟨(R Z693 u10 10),Z5173,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1812 u115 115),(R Z6802 u18 18),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u118 Z2774 118),(R (R Z7494 u18 18) u83 83),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4146,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,Z5731,Z1167,Z1167⟩,⟨(R u48 Z2048 48),(R Z7006 u58 58),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z3086 116),(R (R Z7732 u89 89) u125 125),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z294,Z4482,Z294,Z294⟩,⟨(R u32 Z1424 32),(R Z6292 u125 125),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2241,(R Z7151 u125 125),Z2241,Z2241⟩,Z3372⟩,⟨⟨Z513,Z4855,Z513,Z513⟩,⟨(R u96 Z1603 96),(R (R Z6708 u58 58) u125 125),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R (R (R Z7398 u18 18) u77 77) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3613⟩,⟨⟨Z748,Z5259,Z748,Z748⟩,⟨Z1873,(R Z6837 u89 89),Z1873,Z1873⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7537 u18 18),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3857⟩⟩,⟨⟨⟨Z159,Z4210,Z159,Z159⟩,⟨(R u32 Z1218 32),Z5871,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2109 u33 33) u57 57),Z7059,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R (R Z3180 u54 54) u58 58),Z7801,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z330,Z4538,Z330,Z330⟩,⟨Z1466,(R (R Z6348 u77 77) u125 125),Z1466,Z1466⟩,⟨(R u112 Z2279 112),(R Z7300 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3433⟩,⟨⟨Z557,Z5001,Z557,Z557⟩,⟨(R u96 Z1647 96),(R Z6735 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7422 u77 77) u83 83) u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3649⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5414,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u118 Z1953 118),(R Z6881 u58 58),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 Z2872 116),(R (R Z7566 u18 18) u125 125),(R u116 Z2872 116),(R u116 Z2872 116)⟩,Z3876⟩⟩,⟨⟨⟨Z194,Z4290,Z194,Z194⟩,⟨(R (R Z1279 u17 17) u57 57),(R Z6044 u77 77),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u74 Z2181 74),(R (R Z7082 u18 18) u83 83),(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R Z3258 u125 125)⟩,⟨⟨Z379,Z4638,Z379,Z379⟩,⟨(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),(R (R Z6390 u18 18) u58 58),(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125)⟩,⟨Z2315,(R Z7324 u83 83),Z2315,Z2315⟩,Z3464⟩,⟨⟨Z622,Z5077,Z622,Z622⟩,⟨(R u50 (R u34 Z1724 34) 50),Z6777,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2482 112),(R (R Z7465 u58 58) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3706⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5541,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z2001,(R Z6931 u125 125),Z2001,Z2001⟩,⟨(R Z2996 u114 114),(R Z7610 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,Z5692,Z1138,Z1138⟩,⟨Z2026,(R Z6963 u83 83),Z2026,Z2026⟩,⟨Z3044,(R (R Z7709 u58 58) u89 89),Z3044,Z3044⟩⟩,⟨⟨Z270,Z4414,Z270,Z270⟩,⟨Z1385,(R Z6168 u125 125),Z1385,Z1385⟩,⟨Z2229,(R Z7124 u89 89),Z2229,Z2229⟩,Z3325⟩,⟨⟨(R u74 Z491 74),Z4740,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u32 Z1573 32),Z6588,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2375 112),Z7375,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3543⟩,⟨⟨(R u74 Z714 74),Z5186,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1818,(R (R Z6807 u83 83) u89 89),Z1818,Z1818⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R (R (R Z7500 u18 18) u83 83) u125 125),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4162,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5744,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),(R Z7015 u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3101,(R Z7775 u125 125),Z3101,Z3101⟩⟩,⟨⟨Z298,Z4498,Z298,Z298⟩,⟨(R u32 Z1431 32),(R (R Z6306 u77 77) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),(R Z7157 u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3385⟩,⟨⟨Z525,Z4875,Z525,Z525⟩,⟨(R u96 Z1607 96),(R Z6717 u18 18),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),(R (R Z7404 u18 18) u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3617⟩,⟨⟨Z769,Z5266,Z769,Z769⟩,⟨(R (R Z1897 u33 33) u53 53),Z6854,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2833,(R (R Z7543 u18 18) u58 58),Z2833,Z2833⟩,Z3861⟩⟩,⟨⟨⟨Z163,Z4222,Z163,Z163⟩,⟨(R u96 Z1232 96),Z5958,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2125,Z7066,Z2125,Z2125⟩,⟨(R u118 Z3201 118),(R Z7814 u125 125),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z346,Z4554,Z346,Z346⟩,⟨(R u21 Z1480 21),(R (R Z6358 u18 18) u89 89),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2286 112),(R (R Z7306 u77 77) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3439⟩,⟨⟨(R Z563 u67 67),Z5007,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1651 96),Z6744,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),(R (R Z7440 u77 77) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3665⟩,⟨⟨Z920,Z5521,Z920,Z920⟩,⟨(R u118 Z1960 118),(R Z6890 u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u113 Z2921 113),(R (R Z7584 u83 83) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4310,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1333 u10 10) u18 18) u58 58),(R Z6058 u89 89),(R (R (R Z1333 u10 10) u18 18) u58 58),(R (R (R Z1333 u10 10) u18 18) u58 58)⟩,⟨Z2203,(R Z7088 u18 18),Z2203,Z2203⟩,Z3262⟩,⟨⟨Z403,Z4666,Z403,Z403⟩,⟨(R u32 Z1522 32),(R (R Z6398 u18 18) u125 125),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2342 u125 125),(R Z7330 u83 83),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3501⟩,⟨⟨Z632,Z5100,Z632,Z632⟩,⟨(R u50 (R u34 Z1728 34) 50),(R (R Z6782 u77 77) u89 89),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2487 112),(R (R Z7471 u58 58) u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3721⟩,⟨⟨(R u116 Z1028 116),Z5576,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2007,(R Z6937 u77 77),Z2007,Z2007⟩,⟨Z3005,(R Z7616 u83 83),Z3005,Z3005⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1142 u85 85),Z5706,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2030,(R Z6969 u83 83),Z2030,Z2030⟩,⟨(R Z3050 u115 115),(R (R Z7715 u58 58) u89 89),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z281,Z4430,Z281,Z281⟩,⟨(R Z1409 u89 89),(R Z6252 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2233,Z7138,Z2233,Z2233⟩,Z3331⟩,⟨⟨(R u74 Z501 74),Z4773,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1578 32),Z6640,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2385 112),Z7381,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3560⟩,⟨⟨Z724,Z5211,Z724,Z724⟩,⟨(R u116 Z1850 116),(R Z6814 u83 83),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7518 u18 18) u89 89),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4174,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1200 u83 83) u85 85),Z5752,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u112 Z2071 112),(R Z7021 u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3121,(R Z7781 u125 125),Z3121,Z3121⟩⟩,⟨⟨Z309,Z4512,Z309,Z309⟩,⟨(R u96 Z1445 96),(R Z6322 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2255 48),(R Z7170 u58 58),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3394⟩,⟨⟨Z538,Z4910,Z538,Z538⟩,⟨(R u32 Z1629 32),Z6723,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2411 48),(R (R (R Z7410 u18 18) u77 77) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3632⟩,⟨⟨(R Z774 u77 77),Z5298,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1919,Z6861,Z1919,Z1919⟩,⟨(R Z2838 u115 115),(R (R Z7549 u18 18) u58 58),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3868⟩⟩,⟨⟨⟨Z185,Z4246,Z185,Z185⟩,⟨(R u96 Z1241 96),Z6014,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2135,(R (R Z7071 u77 77) u89 89),Z2135,Z2135⟩,⟨Z3222,(R Z7827 u58 58),Z3222,Z3222⟩⟩,⟨⟨(R Z351 u67 67),Z4582,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1485,(R Z6369 u18 18),Z1485,Z1485⟩,⟨Z2303,(R Z7312 u18 18),Z2303,Z2303⟩,Z3451⟩,⟨⟨(R Z588 u10 10),Z5058,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1655 96),(R Z6764 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2474 112),(R Z7453 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3672⟩,⟨⟨(R Z932 u114 114),Z5531,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1977,Z6897,Z1977,Z1977⟩,⟨Z2973,(R Z7598 u83 83),Z2973,Z2973⟩,Z3885⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4358,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1351,Z6094,Z1351,Z1351⟩,⟨Z2212,(R (R Z7094 u18 18) u125 125),Z2212,Z2212⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u1 Z417 1),Z4686,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u32 Z1532 32),(R Z6436 u83 83),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2346 u77 77) u125 125),(R Z7346 u89 89),(R (R Z2346 u77 77) u125 125),(R (R Z2346 u77 77) u125 125)⟩,Z3510⟩,⟨⟨Z638,Z5137,Z638,Z638⟩,⟨(R u50 (R u34 Z1732 34) 50),(R (R Z6790 u58 58) u77 77),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u116 Z2672 116),(R Z7484 u77 77),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3756⟩,⟨⟨(R u116 Z1035 116),Z5586,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2014,(R (R Z6945 u77 77) u125 125),Z2014,Z2014⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z7629 u83 83) u125 125),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4042⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29522 ok29522)
