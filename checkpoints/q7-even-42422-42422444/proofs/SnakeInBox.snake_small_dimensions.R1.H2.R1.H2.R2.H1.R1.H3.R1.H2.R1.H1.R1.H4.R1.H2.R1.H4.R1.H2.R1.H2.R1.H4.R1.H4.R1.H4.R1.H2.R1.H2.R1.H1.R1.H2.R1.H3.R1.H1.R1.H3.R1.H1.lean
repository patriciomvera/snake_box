import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s34857 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7896134291938117009438) (lf 1106053) (lf 1106053)) (node (lf 1035927981128999046) (lf 9372063002007264231514) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6040420427) (lf 6272532573176966791180) (lf 6040420427) (lf 6040420427)) (node (lf 925745) (lf 7305649328194964455450) (lf 925745) (lf 925745))) (node (node (lf 41784394874893) (lf 9297942734051098345516) (lf 41784394874893) (lf 41784394874893)) (node (lf 3154436111) (lf 1157540562485264398) (lf 3154436111) (lf 3154436111)) (node (lf 7583965257) (lf 9076689873965052117004) (lf 7583965257) (lf 7583965257)) (node (lf 1024117) (lf 9076897053841562697766) (lf 1024117) (lf 1024117))) (node (node (lf 7674638256168252833928) (lf 9371909855430677545006) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622825) (lf 141298250874916) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951430) (lf 9076689875064563744782) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3514795)) (node (node (lf 121508719730843) (lf 8043708267617806041160) (lf 121508719730843) (lf 121508719730843)) (node (lf 5100863557) (lf 7748272096877392019464) (lf 5100863557) (lf 5100863557)) (node (lf 17114587343) (lf 111057654333460) (lf 17114587343) (lf 17114587343)) (lf 7526974227183351070744))) (node (node (node (lf 13355786375) (lf 7895990182247599030312) (lf 13355786375) (lf 13355786375)) (node (lf 6789194545579406164104) (lf 1157518571849728008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535388921925) (lf 1098955282677137420) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135043461982748884) (lf 9002776804577094483994) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 7526974222789667537028) (lf 8043699245025388494892) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288670225) (lf 141300398063636) (lf 3288670225) (lf 3288670225)) (node (lf 120410953392339) (lf 1107963581577723918) (lf 120410953392339) (lf 120410953392339)) (node (lf 140754602934462) (lf 945849387216158762) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 5838675991) (lf 8855419039062914973748) (lf 5838675991) (lf 5838675991)) (node (lf 12685107381) (lf 1157536166317735978) (lf 12685107381) (lf 12685107381)) (node (lf 6241869899) (lf 115454224023572) (lf 6241869899) (lf 6241869899)) (lf 1144026468625399884)) (node (node (lf 855771900802187406) (lf 9372062992111659581512) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 8412670172895966150788) (lf 738665108095549448) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2105561) (lf 1098962979258581014) (lf 2105561) (lf 2105561)) (lf 7896134288639582126104))) (node (node (node (lf 84122371432581) (lf 7527172394363048755240) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167055019) (lf 88520081457164) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724033677) (lf 7231817308207136849932) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905775440087) (lf 1098962979259219994) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 113811198713999) (lf 9298276000423524368428) (lf 113811198713999) (lf 113811198713999)) (node (lf 1491124) (lf 141298384551958) (lf 1491124) (lf 1491124)) (node (lf 121510330785989) (lf 7305604285601620901902) (lf 121510330785989) (lf 121510330785989)) (node (lf 3490065) (lf 9076897070334237114436) (lf 3490065) (lf 3490065))) (node (node (lf 972878685320454280) (lf 9372026953419035902006) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325087) (lf 108862456528966) (lf 12819325087) (lf 12819325087)) (node (lf 999919527894007962) (lf 882795691481792532) (lf 999919527894007962) (lf 999919527894007962)) (lf 5829873768000938803216)) (node (node (lf 3490021413) (lf 8855392031758801862734) (lf 3490021413) (lf 3490021413)) (node (lf 127008023044231) (lf 9002704737087451774984) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 1098969576328445974) (lf 16577781959) (lf 16577781959)) (lf 8855401011470265925660))) (node (node (node (lf 11476770955) (lf 8855401018067335692328) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 1157559254048997388) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858300559) (lf 9076545758776975998988) (lf 114912858300559) (lf 114912858300559)) (node (lf 113643749955257345633878072) (lf 909817291662245924) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 44531361882121) (lf 9150485876150976970798) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292327) (lf 1157516374034399258) (lf 12819292327) (lf 12819292327)) (node (lf 47834326425623) (lf 9076545759876487626766) (lf 47834326425623) (lf 47834326425623)) (lf 3359035)) (node (node (lf 120409073901723) (lf 8043744288718243676218) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548449) (lf 5239505895649074839560) (lf 1548449) (lf 1548449)) (node (lf 14832738461) (lf 909820588183601172) (lf 14832738461) (lf 14832738461)) (lf 7600959357463881646096)) (node (node (lf 1368103) (lf 9298239993616737894484) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 9076563770976462258184) (lf 114912455614661) (lf 114912455614661)) (node (lf 7583932461) (lf 945864778902454294) (lf 7583932461) (lf 7583932461)) (lf 7600842271570151194654)))) (node (node (node (node (lf 1597575) (lf 8855419026968287068190) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 9372081032898448162936) (lf 57727112241189) (lf 57727112241189)) (node (lf 113813212455051) (lf 7748272099076415275020) (lf 113813212455051) (lf 113813212455051)) (node (lf 2007157) (lf 9076536759274302636058) (lf 2007157) (lf 2007157))) (node (node (lf 112710479093899) (lf 9297969755648862617644) (lf 112710479093899) (lf 112710479093899)) (node (lf 105015105904807) (lf 1157560353694859278) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448521) (lf 945832894541742092) (lf 14027448521) (lf 14027448521)) (node (lf 140754468896988) (lf 882798992432857130) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 221207) (lf 9150666020136072118318) (lf 221207) (lf 221207)) (node (lf 11584834534455803985946) (lf 1157518573862993958) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 8120901657) (lf 9076707889463073259534) (lf 8120901657) (lf 8120901657)) (lf 3408249)) (node (node (lf 8117414157133615939724) (lf 9371873840927309676616) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840344261) (lf 693629111150739464) (lf 125907840344261) (lf 125907840344261)) (node (lf 778321) (lf 1098993765584617492) (lf 778321) (lf 778321)) (lf 7600770210677578252312))) (node (node (node (lf 891803995215036551) (lf 9297942731852075089960) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 828759099802173576) (lf 1157533965012746248) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 42336231399437) (lf 747674506507763724) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135041811574325428) (lf 7748515301152875118618) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7527046286980976582788) (lf 8855364991469339918380) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702697) (lf 141300800765972) (lf 11879702697) (lf 11879702697)) (node (lf 119861130453186) (lf 765690004797308942) (lf 119861130453186) (lf 119861130453186)) (node (lf 2105597) (lf 9076897056040585953322) (lf 2105597) (lf 2105597))) (node (node (lf 3691241495) (lf 8855337975369133785142) (lf 3691241495) (lf 3691241495)) (node (lf 12685058221) (lf 1157560355573907498) (lf 12685058221) (lf 12685058221)) (node (lf 6107521051) (lf 738675003700232212) (lf 6107521051) (lf 6107521051)) (lf 1144034165206794330)) (node (node (lf 270367) (lf 9298086866831360507980) (lf 270367) (lf 270367)) (node (lf 5235081287) (lf 909801896485765128) (lf 5235081287) (lf 5235081287)) (node (lf 9445732885817342951584) (lf 882795691481792534) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9372080980121890029592))) (node (node (node (lf 92919001391241) (lf 9298059825442386935848) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053944579064422538) (lf 738678858970333196) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 936861435992506508) (lf 9002704739286475030540) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1144050661371723990) (lf 7231871364596804927524) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 96217938911367) (lf 7896026214343152943150) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 108862456250390) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 9002704740385986658318) (lf 134705007206597) (lf 134705007206597)) (node (lf 3424537) (lf 9076707920249398837318) (lf 3424537) (lf 3424537))) (node (node (lf 50029859676187) (lf 8855337977568157040698) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325175) (lf 1157540566511796298) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 90166933094420) (lf 6241820701) (lf 6241820701)) (lf 7379409277394614468624)) (node (node (lf 99517145063557) (lf 9298122896727891165262) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 7453223270889304653832) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642313) (lf 909820588183601174) (lf 66528037642313) (lf 66528037642313)) (lf 9298239962830412316700))) (node (node (node (lf 13624270987) (lf 9150566937645734903848) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 88520215674894) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439694991) (lf 7748398199865981878284) (lf 122609439694991) (lf 122609439694991)) (node (lf 9445854497302812229816) (lf 7231889380094826070054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 79724190736521) (lf 9298077843139431333934) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120639543) (lf 1157536165243994138) (lf 8120639543) (lf 8120639543)) (node (lf 65426780905495) (lf 7748398200965493506062) (lf 65426780905495) (lf 65426780905495)) (lf 3547567)) (node (node (lf 981886983952629915) (lf 9371909862027747311674) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105529) (lf 6272523563778688778248) (lf 2105529) (lf 2105529)) (node (lf 8523604059) (lf 1107978974740693012) (lf 8523604059) (lf 8523604059)) (lf 9371864802941729341456)) (node (node (lf 3624206375) (lf 9150566962934502342742) (lf 3624206375) (lf 3624206375)) (node (lf 119310502125705) (lf 7453376393276635529224) (lf 119310502125705) (lf 119310502125705)) (node (lf 7516815404) (lf 945866977925742614) (lf 7516815404) (lf 7516815404)) (lf 9371729702649489375262)))) (node (node (node (node (lf 11074084997) (lf 9298239963929923944478) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678565896) (lf 17247830049) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410416439435) (lf 693631310173995020) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727329169461) (lf 7748380193164053757978) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293082253) (lf 8043618180232095678508) (lf 95118293082253) (lf 95118293082253)) (node (lf 855780697969082534) (lf 141297579147284) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14027432081) (lf 747675606019375118) (lf 14027432081) (lf 14027432081)) (node (lf 1040503) (lf 7748524317148222898218) (lf 1040503) (lf 1040503))) (node (node (lf 1946361877) (lf 9372062977818008420398) (lf 1946361877) (lf 1946361877)) (node (lf 12819325099) (lf 1157536166049300518) (lf 12819325099) (lf 12819325099)) (node (lf 14564384921) (lf 1107963581578412046) (lf 14564384921) (lf 14564384921)) (lf 3506553)) (node (node (lf 52228882915343) (lf 9298122893429356281928) (lf 52228882915343) (lf 52228882915343)) (node (lf 125907571875973) (lf 882780298318872584) (lf 125907571875973) (lf 125907571875973)) (node (lf 1827025) (lf 738675003700232214) (lf 1827025) (lf 1827025)) (lf 7527046284777389129752))) (node (node (node (lf 40134926016521) (lf 7896026211044618059816) (lf 40134926016521) (lf 40134926016521)) (node (lf 31888924573739) (lf 88519813693448) (lf 31888924573739) (lf 31888924573739)) (node (lf 6241755205) (lf 909804095509020684) (lf 6241755205) (lf 6241755205)) (node (lf 69827109511223) (lf 7453376403172240179226) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43433863553039) (lf 9298113870836938735660) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686289) (lf 141301337702420) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158293) (lf 945833992576483342) (lf 64327135158293) (lf 64327135158293)) (node (lf 3449251) (lf 9076689904751377694788) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 7896134305132256542774) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 1157540566109143108) (lf 16980091053) (lf 16980091053)) (node (lf 122610245066955) (lf 891797393312530452) (lf 122610245066955) (lf 122610245066955)) (lf 1144052856904466556)) (node (node (lf 1319071) (lf 8855419052257054507084) (lf 1319071) (lf 1319071)) (node (lf 127007486189767) (lf 1107960283042856968) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 90166933094422) (lf 1925351) (lf 1925351)) (lf 8043492070646436053020))) (node (node (node (lf 6198790635083801870468) (lf 9371864816135868874792) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 24741897609229) (lf 882794047046451212) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 7231862344203410636812) (lf 1695823) (lf 1695823)) (node (lf 1144050110474928310) (lf 747687705076613156) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 6420178585566483398790) (lf 7600896323561772761134) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443220149) (lf 115459526115350) (lf 16443220149) (lf 16443220149)) (node (lf 1098997070630109380) (lf 7231862345302922264590) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3391773) (lf 945866979402203210) (lf 3391773) (lf 3391773))) (node (node (lf 3959676955) (lf 9298077849736501100602) (lf 3959676955) (lf 3959676955)) (node (lf 96718788214909369626001440) (lf 1107996569813041226) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 891803990382395412) (lf 14832853205) (lf 14832853205)) (lf 7379481334988652527632)) (node (node (lf 125906229502117) (lf 9298140911126400680014) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 747672311913824264) (lf 48933166964805) (lf 48933166964805)) (node (lf 65978214719560) (lf 1107978974740693014) (lf 65978214719560) (lf 65978214719560)) (lf 6715371534432717832222))) (node (node (node (lf 1155085) (lf 9372026945722454507560) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 1157516373229092878) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 936862535504150670) (lf 7305793435686459179020) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523849787) (lf 9076563787469136674854) (lf 8523849787) (lf 8523849787))) (node (node (lf 114910844559503) (lf 8043708253324154880046) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639157) (lf 1157560354500165658) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631495) (lf 7453367389375915655182) (lf 122609976631495) (lf 122609976631495)) (lf 3391829)) (node (node (lf 15944730714125) (lf 9150666026733141884986) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445588753034933305504) (lf 639585915219591176) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 107759119400980) (lf 8523603999) (lf 8523603999)) (lf 9371873810140984098832)) (node (node (lf 127005338443943) (lf 9298239994716249522262) (lf 127005338443943) (lf 127005338443943)) (node (lf 7969930299079227113608) (lf 9002920909869565952008) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7583948847) (lf 115455700910102) (lf 7583948847) (lf 7583948847)) (lf 8043618172535514284062)))) (node (node (node (node (lf 13221798021) (lf 8855211866882985787432) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824393) (lf 1157503178686709768) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634004080183119200394) (lf 891789696731086860) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68177573347380) (lf 7231889373497756303386) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 112710479093893) (lf 7527172396562072010796) (lf 112710479093893) (lf 112710479093893)) (node (lf 855780147877691534) (lf 141298384551956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 909805195020632078) (lf 1728595) (lf 1728595)) (node (lf 8523800639) (lf 7748542331546732412970) (lf 8523800639) (lf 8523800639))) (node (node (lf 46731190542357) (lf 7527172400960118521908) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 1157560355305472038) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 93461307113492) (lf 16711885001) (lf 16711885001)) (lf 878297596391964716)) (node (node (lf 86441664369572614550798358) (lf 9371927884122838220872) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412670172896167502018) (lf 74773770174472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1810641) (lf 891797393312530454) (lf 1810641) (lf 1810641)) (lf 9371765728147973521432))) (node (node (node (lf 39585103151113) (lf 7379535391378320605224) (lf 39585103151113) (lf 39585103151113)) (node (lf 102816082665643) (lf 725157614727577612) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082829) (lf 1107962482066112524) (lf 114912724082829) (lf 114912724082829)) (node (lf 69277286588470) (lf 9076689881661633511450) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 113809185431691) (lf 9371927868729675431980) (lf 113809185431691) (lf 113809185431691)) (node (lf 16174686353) (lf 141303753916436) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632852) (lf 6051225688587089690638) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3383707) (lf 9076707919149887209540) (lf 3383707) (lf 3383707))) (node (node (lf 84628054252200188107194376) (lf 8855401025763917086774) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 1157560357318737988) (lf 8523341871) (lf 8523341871)) (node (lf 999920078253867210) (lf 1098962979258581012) (lf 999920078253867210) (lf 999920078253867210)) (lf 6420151563962208682000)) (node (node (lf 1351717) (lf 9372026965513663807564) (lf 1351717) (lf 1351717)) (node (lf 127007083520135) (lf 7231817306008113594376) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547845) (lf 891803990382395414) (lf 16443547845) (lf 16443547845)) (lf 9371765730346996776988))) (node (node (node (lf 7379454317793767399558) (lf 9298086847040151207976) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4094009381) (lf 1157536164304470028) (lf 4094009381) (lf 4094009381)) (node (lf 5302214671) (lf 7231871351402665394188) (lf 5302214671) (lf 5302214671)) (node (lf 66528306077753) (lf 765702103586127908) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600842271574581174406) (lf 9297996778346138517550) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65424633159703) (lf 141303619682326) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587159) (lf 6272640660667535507470) (lf 48934106587159) (lf 48934106587159)) (node (lf 3440927) (lf 1098993765584797778) (lf 3440927) (lf 3440927))) (node (node (lf 102815008792731) (lf 8855364999165921312826) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564833) (lf 1157560358258262098) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 1098969576328445972) (lf 14832804045) (lf 14832804045)) (lf 9371729694952907980816)) (node (node (lf 1026919682631073957) (lf 9372026966613175435342) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259970569) (lf 7453250292487068925960) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772246187) (lf 107759119400982) (lf 15772246187) (lf 15772246187)) (lf 7527046288075924013086))) (node (node (node (lf 42334217805837) (lf 6862972516317008347180) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 891801246435426318) (lf 1433647) (lf 1433647)) (node (lf 5436465169) (lf 7453376395475658784780) (lf 5436465169) (lf 5436465169)) (node (lf 8456732730) (lf 7748542329347709157414) (lf 8456732730) (lf 8456732730))) (node (node (lf 6493974569610265067656) (lf 9371873826633658515502) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416622761) (lf 1157532867380150308) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176198) (lf 9076680867865308987406) (lf 999917878962176198) (lf 999917878962176198)) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 8855355999663247949896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 6272532570977943535624) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 108858631045140) (lf 14967070879) (lf 14967070879)) (lf 9372026932528314974224)) (node (node (lf 127005875364007) (lf 9372081014206750490710) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211803272) (lf 9076743914961557405704) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7516831790) (lf 135247849914390) (lf 7516831790) (lf 7516831790)) (lf 9150485867354883948574))))) (node (node (node (node (node (lf 1138821) (lf 8855364983772758523934) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 9298276037806919712880) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6040436811) (lf 7231763265011608305676) (lf 6040436811) (lf 6040436811)) (node (lf 17181843664) (lf 7748371185964799000602) (lf 17181843664) (lf 17181843664))) (node (node (lf 95117487743115) (lf 9371729710346070769708) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510375) (lf 88520216346638) (lf 97318524510375) (lf 97318524510375)) (node (lf 5436416017) (lf 7748542315054057996300) (lf 5436416017) (lf 5436416017)) (node (lf 1024093) (lf 7305793452179133595690) (lf 1024093) (lf 1024093))) (node (node (lf 188437) (lf 8855419035764380090414) (lf 188437) (lf 188437)) (node (lf 16711622809) (lf 1157559255659610148) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 7748542316153569624078) (lf 8120901719) (lf 8120901719)) (lf 3539297)) (node (node (lf 846764701413228684) (lf 8855365006862502707272) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 5637734469) (lf 639585920856735752) (lf 5637734469) (lf 5637734469)) (node (lf 14966972575) (lf 1098989367538040852) (lf 14966972575) (lf 14966972575)) (lf 6198817661073102192664))) (node (node (node (lf 11208351879) (lf 8043564134837543878696) (lf 11208351879) (lf 11208351879)) (node (lf 828759099802173604) (lf 882794046778015752) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436448843) (lf 1107962482066096140) (lf 5436448843) (lf 5436448843)) (node (lf 1135043461982748852) (lf 9076563780872066908186) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 7527046280383705464964) (lf 8855355984270085161004) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703081) (lf 108862456250388) (lf 7583703081) (lf 7583703081)) (node (lf 981902380739748034) (lf 693632409685639182) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2105473) (lf 9076743933653255077930) (lf 2105473) (lf 2105473))) (node (node (lf 30238650343447) (lf 9371927873127721943092) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 1157540564364312618) (lf 12685107373) (lf 12685107373)) (node (lf 6107586635) (lf 6979502100) (lf 6107586635) (lf 6107586635)) (lf 981897981551394894)) (node (node (lf 999903581619609754) (lf 9372081006510169096264) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1630279) (lf 765686706262425608) (lf 1630279) (lf 1630279)) (node (lf 1777825) (lf 1107970178647539734) (lf 1777825) (lf 1777825)) (lf 9298113859841822457880))) (node (node (node (lf 92918464454789) (lf 7600959370658021179432) (lf 92918464454789) (lf 92918464454789)) (node (lf 837765199746654346) (lf 141296639590412) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 121509793800333) (lf 7305604284502109274124) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905775440055) (lf 1107970178648178714) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 96217938911371) (lf 9372080991117006307372) (lf 96217938911371) (lf 96217938911371)) (node (lf 1523892) (lf 93469293232150) (lf 1523892) (lf 1523892)) (node (lf 134705007206611) (lf 7453178238191565750286) (lf 134705007206611) (lf 134705007206611)) (node (lf 3522833) (lf 7748542346939895201862) (lf 3522833) (lf 3522833))) (node (node (lf 1269787) (lf 9372062982216054931510) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 141300532576326) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 891802890870751252) (lf 6241869901) (lf 6241869901)) (lf 7822122127965194256400)) (node (node (lf 99517413531813) (lf 8043744299713359953998) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 9076491713382424199176) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 1107976775717404694) (lf 16577781927) (lf 16577781927)) (lf 8855419025868775440412))) (node (node (node (lf 13624254603) (lf 9298122875837170237480) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059301) (lf 1157560353560641548) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858267791) (lf 7231889365801174908940) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905775554777) (lf 9076707901557701165092) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82209907429036952849072140) (lf 9298059828740921819182) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577454263) (lf 1157518573057687578) (lf 16577454263) (lf 16577454263)) (node (lf 65426781003799) (lf 7231889366900686536718) (lf 65426781003799) (lf 65426781003799)) (lf 3473729)) (node (node (lf 120409073868939) (lf 8855401027962940342330) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105533) (lf 630578715964833800) (lf 2105533) (lf 2105533)) (node (lf 16980353181) (lf 945849385739436052) (lf 16980353181) (lf 16980353181)) (lf 9150485859658302554128)) (node (node (lf 30239724216359) (lf 9372026969911710318676) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 7453367386077380771848) (lf 119310502125765) (lf 119310502125765)) (node (lf 8389238829) (lf 108858631045142) (lf 8389238829) (lf 8389238829)) (lf 7822203200455068467230)))) (node (node (node (node (lf 1597579) (lf 9298140884738121613342) (lf 1597579) (lf 1597579)) (node (lf 57727112241161) (lf 141298653020193) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314784459) (lf 639588119879991308) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727597867093) (lf 6272640667264605274138) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720901) (lf 9371765739143089799212) (lf 86321394720901) (lf 86321394720901)) (node (lf 96218744414351) (lf 10804707348) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948559) (lf 9076743917160580661260) (lf 16174948559) (lf 16174948559)) (node (lf 140754468896956) (lf 9002893906963499352106) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 679959) (lf 9298239972726016966702) (lf 679959) (lf 679959)) (node (lf 12685107371) (lf 1157532867514368038) (lf 12685107371) (lf 12685107371)) (node (lf 14564384981) (lf 945833994053369870) (lf 14564384981) (lf 14564384981)) (lf 3424633)) (node (node (lf 990895282853224588) (lf 9298113886230101524552) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 112713432342661) (lf 738665108095533064) (lf 112713432342661) (lf 112713432342661)) (node (lf 106390194915959185433296928) (lf 1108000964973576212) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 7895918115857467949080))) (node (node (node (lf 1122313) (lf 9371729708147047514152) (lf 1122313) (lf 1122313)) (node (lf 828759099802157192) (lf 909815644542287880) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 6241755211) (lf 765688905285681164) (lf 6241755211) (lf 6241755211)) (node (lf 9298276040562678857908) (lf 882790196339834906) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1171471) (lf 9298086849239174463532) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 115454224113684) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 882783596853772302) (lf 1744981) (lf 1744981)) (node (lf 2105593) (lf 7453376426261984362564) (lf 2105593) (lf 2105593))) (node (node (lf 5838725143) (lf 9150485880549023481910) (lf 5838725143) (lf 5838725143)) (node (lf 12685058205) (lf 891820489163980868) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 747682203089190932) (lf 121510733439179) (lf 121510733439179)) (lf 1117024662070427760)) (node (node (lf 270365) (lf 8855392030659290234956) (lf 270365) (lf 270365)) (node (lf 5771952199) (lf 945830694041600008) (lf 5771952199) (lf 5771952199)) (node (lf 1892581) (lf 891802890870751254) (lf 1892581) (lf 1892581)) (lf 6346391615862070296604))) (node (node (node (lf 110511187435657) (lf 9371846801737359360040) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 1157515273583230988) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 9076491715581447454732) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144050661371723958) (lf 7305658340891777351716) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 113810124955783) (lf 9150404811357684154414) (lf 113810124955783) (lf 113810124955783)) (node (lf 12416622757) (lf 141300532297750) (lf 12416622757) (lf 12416622757)) (node (lf 9003002018649834406084) (lf 9076491716680959082510) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3473689) (lf 945864780378947654) (lf 3473689) (lf 3473689))) (node (node (lf 3959660571) (lf 9150485882748046737466) (lf 3959660571) (lf 3959660571)) (node (lf 12819226783) (lf 111061479784522) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 1107975676205760532) (lf 8389369933) (lf 8389369933)) (lf 7526983229984559317008)) (node (node (lf 125906229469349) (lf 9371909873022863589454) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 9076536749378697986056) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 945849385739436054) (lf 66528037642281) (lf 66528037642281)) (lf 9372026939125384740892))) (node (node (node (lf 11476885643) (lf 9371927866530652176424) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 141296773808142) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439662223) (lf 765688909446594572) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153058410315055288) (lf 7305676356389798494246) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 97316511015053) (lf 9371864819434403758126) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639541) (lf 1157540563290570778) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 765690008958222350) (lf 119311441748167) (lf 119311441748167)) (lf 3457353)) (node (node (lf 981886983818403978) (lf 8855419042361449857082) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1450145) (lf 7231754255613330292744) (lf 1450145) (lf 1450145)) (node (lf 6376087583) (lf 891820483057057812) (lf 6376087583) (lf 6376087583)) (lf 7822347307946563190800)) (node (node (lf 3624255527) (lf 9298140915524447191126) (lf 3624255527) (lf 3624255527)) (node (lf 114912455598217) (lf 7748524298456525225992) (lf 114912455598217) (lf 114912455598217)) (node (lf 8322121772) (lf 111057654333462) (lf 8322121772) (lf 8322121772)) (lf 7896026205547059920926)))) (node (node (node (node (lf 13221568645) (lf 9372026940224896368670) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 141303619682337) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314768011) (lf 747674506507747340) (lf 129207314768011) (lf 129207314768011)) (node (lf 68177774944340) (lf 747682207518474266) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 112710479126669) (lf 8855274919476792344620) (lf 112710479126669) (lf 112710479126669)) (node (lf 792729753094504590) (lf 90170758299668) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16174948553) (lf 765690004797292558) (lf 16174948553) (lf 16174948553)) (node (lf 8523800671) (lf 891806191687614506) (lf 8523800671) (lf 8523800671))) (node (node (lf 5704458261) (lf 9372080992216517935150) (lf 5704458261) (lf 5704458261)) (node (lf 12819325083) (lf 1157540564095877158) (lf 12819325083) (lf 12819325083)) (node (lf 14564368585) (lf 84664140349460) (lf 14564368585) (lf 14564368585)) (lf 3539321)) (node (node (lf 34636696838159) (lf 9371909869724328706120) (lf 34636696838159) (lf 34636696838159)) (node (lf 125908377247941) (lf 891787497707831304) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105567) (lf 747682203089190934) (lf 2105567) (lf 2105567)) (lf 9371720692151699734552))) (node (node (node (lf 40134926082057) (lf 8855256902879259574312) (lf 40134926082057) (lf 40134926082057)) (node (lf 3087368235) (lf 141296371826696) (lf 3087368235) (lf 3087368235)) (node (lf 5167947789) (lf 945832893064855564) (lf 5167947789) (lf 5167947789)) (node (lf 66528440148023) (lf 7748524308352129875994) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43433863667727) (lf 8855401020266358947884) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686381) (lf 17247830036) (lf 16174686381) (lf 16174686381)) (node (lf 51132995510293) (lf 78072305074190) (lf 51132995510293) (lf 51132995510293)) (node (lf 3482023) (lf 7748542345840383574084) (lf 3482023) (lf 3482023))) (node (node (lf 13745439023113) (lf 8855364996966898057270) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091037) (lf 107762944901188) (lf 16980091037) (lf 16980091037)) (node (lf 122610245066907) (lf 909811792090447892) (lf 122610245066907) (lf 122610245066907)) (lf 5756068777307456864272)) (node (node (lf 1319069) (lf 9298140910026889052236) (lf 1319069) (lf 1319069)) (node (lf 113812943986823) (lf 6051225685288554807304) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892547) (lf 1107975676205760534) (lf 1892547) (lf 1892547)) (lf 9371657643955939688476))) (node (node (node (lf 7379382255801213173892) (lf 7896134297435675148328) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3020251173) (lf 1157532865769537548) (lf 3020251173) (lf 3020251173)) (node (lf 5436465227) (lf 7305649320498383061004) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 9076545771971115532324) (lf 2039929) (lf 2039929))) (node (node (lf 7600770206283894702214) (lf 8043618181331607306286) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443154597) (lf 141301337702422) (lf 16443154597) (lf 16443154597)) (node (lf 1098999269653364932) (lf 7453223274187839537166) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3440925) (lf 9076743951245441122378) (lf 3440925) (lf 3440925))) (node (node (lf 6107160603) (lf 9371864826031473524794) (lf 6107160603) (lf 6107160603)) (node (lf 1564861) (lf 1157560357721391178) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 909818389160312852) (lf 14832853197) (lf 14832853197)) (lf 7600842263873569800208)) (node (node (lf 125905692565637) (lf 9371927887421373104206) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 9002758780282980319240) (lf 57729259987013) (lf 57729259987013)) (node (lf 65978214719528) (lf 891820483057057814) (lf 65978214719528) (lf 65978214719528)) (lf 7895963155152276619294))) (node (node (node (lf 24740957921293) (lf 9298275998224501112872) (lf 24740957921293) (lf 24740957921293)) (node (lf 846773498580123788) (lf 1157518572252381198) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 999913480378728590) (lf 7748515293456293724172) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8389353531) (lf 7453367402570055188518) (lf 8389353531) (lf 8389353531))) (node (node (lf 97316510998665) (lf 8855364992568851546158) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639145) (lf 1157516374705487908) (lf 12416639145) (lf 12416639145)) (node (lf 135804653068499) (lf 7748515294555805351950) (lf 135804653068499) (lf 135804653068499)) (lf 3424597)) (node (node (lf 51129237020685) (lf 9298239979323086733370) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 639585915353808904) (lf 1614019) (lf 1614019)) (node (lf 14967070935) (lf 1107993268392067092) (lf 14967070935) (lf 14967070935)) (lf 9298113855443775946768)) (node (node (lf 127005875314855) (lf 9372026971011221946454) (lf 127005875314855) (lf 127005875314855)) (node (lf 936859236700815496) (lf 9076707886164538376200) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523472943) (lf 1098993765584617494) (lf 8523472943) (lf 8523472943)) (lf 8855274911780210950174)))) (node (node (node (node (lf 882795696314450053) (lf 6862972514117985091624) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101716168335497) (lf 141296371138568) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634058123378647646346) (lf 909804095509004300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905641205941) (lf 7305676349792728727578) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 112711552835717) (lf 8855337969871575646252) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719401) (lf 93469293232148) (lf 3288719401) (lf 3288719401)) (node (lf 6107603027) (lf 945833992576466958) (lf 6107603027) (lf 6107603027)) (node (lf 140754603131102) (lf 909820590197129258) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 46732801155093) (lf 8855355988668131672116) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094009373) (lf 1157532867782803498) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 107756703105044) (lf 14564270233) (lf 14564270233)) (lf 927848737299611694)) (node (node (lf 86441664369572614550798350) (lf 9298239987019668127816) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 7822338331541218279556) (lf 1098953083653881864) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2105565) (lf 909811792090447894) (lf 2105565) (lf 2105565)) (lf 8855274908481676066840))) (node (node (node (lf 92918464454791) (lf 8855274917277769089064) (lf 92918464454791) (lf 92918464454791)) (node (lf 102815948431499) (lf 1157503178955145228) (lf 102815948431499) (lf 102815948431499)) (node (lf 121509793849541) (lf 6051225687487578062860) (lf 121509793849541) (lf 121509793849541)) (node (lf 65978684325942) (lf 945840591123136538) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 96216999387271) (lf 9150666019036560490540) (lf 96216999387271) (lf 96216999387271)) (node (lf 8855234388183685070992) (lf 88521021014038) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 102762974726248130400518164) (lf 6125012664882062114830) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3408145) (lf 945863680867319876) (lf 3408145) (lf 3408145))) (node (node (lf 101165808427144) (lf 9150548930943806783542) (lf 101165808427144) (lf 101165808427144)) (node (lf 8523341855) (lf 909835987185123398) (lf 8523341855) (lf 8523341855)) (node (lf 999920078253867162) (lf 1107970178647539732) (lf 999920078253867162) (lf 999920078253867162)) (lf 7526956208386795044880)) (node (node (lf 29140078370853) (lf 9298276018015710412876) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 7305604282303086018568) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 909818389160312854) (lf 16443547813) (lf 16443547813)) (lf 8043618171436002656284))) (node (node (node (lf 7379454317793767399556) (lf 9371873823335123632168) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3020201997) (lf 945844441829752844) (lf 3020201997) (lf 3020201997)) (node (lf 6375989319) (lf 7453232280287582666764) (lf 6375989319) (lf 6375989319)) (node (lf 113643749955258445950943288) (lf 7453367401470543560740) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7600842271574514024582) (lf 9371783754641110941742) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416639143) (lf 135250735710230) (lf 12416639143) (lf 12416639143)) (node (lf 65426915254295) (lf 7231871352502177021966) (lf 65426915254295) (lf 65426915254295)) (node (lf 3457321) (lf 1108000964973756498) (lf 3457321) (lf 3457321))) (node (node (lf 120407194837147) (lf 9298086856935755857978) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105535) (lf 141303619682408) (lf 2105535) (lf 2105535)) (node (lf 16980353237) (lf 1107976775717404692) (lf 16980353237) (lf 16980353237)) (lf 7896026197850478526480)) (node (node (lf 1026915284316102788) (lf 9298276019115222040654) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 99135754527527676485877828) (lf 7748398197666958622728) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772237994) (lf 1098986069003108374) (lf 15772237994) (lf 15772237994)) (lf 8043555122140730982430))) (node (node (node (lf 24191134990349) (lf 7527055302971760164908) (lf 24191134990349) (lf 24191134990349)) (node (lf 25841409253391) (lf 1157533965415399438) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 7748524300655548481548) (lf 5436448841) (lf 5436448841)) (node (lf 8322236474) (lf 909818391173873702) (lf 8322236474) (lf 8322236474))) (node (node (lf 7674566190327676371080) (lf 8043744282121173909550) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416622745) (lf 1157533966891794468) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568621101266) (lf 7453376396575170412558) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3440993)) (node (node (lf 85837127663781805736230924) (lf 9150503904843137646664) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 7231763262812585050120) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 1098987168514752532) (lf 14967038159) (lf 14967038159)) (lf 9298275985030361579536)) (node (node (lf 819750800968704134) (lf 9150666044325327929434) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1663051) (lf 1107960283043528712) (lf 1663051) (lf 1663051)) (node (lf 8456355886) (lf 1108019656671526934) (lf 8456355886) (lf 8456355886)) (lf 9298077834343338311710))))) (node (node (node (node (node (lf 1597573) (lf 9150512888952648220702) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 9372063014101892137072) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 7305550241306580729868) (lf 120410416455883) (lf 120410416455883)) (node (lf 17181843632) (lf 738675008263716890) (lf 17181843632) (lf 17181843632))) (node (node (lf 112709673787531) (lf 7822230229749414133804) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524510351) (lf 141296774479886) (lf 97318524510351) (lf 97318524510351)) (node (lf 7583965201) (lf 909804097522712588) (lf 7583965201) (lf 7583965201)) (node (lf 1024061) (lf 7453367404769078444074) (lf 1024061) (lf 1024061))) (node (node (lf 221205) (lf 9298140893534214635566) (lf 221205) (lf 221205)) (node (lf 1531963) (lf 1157560355171254308) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 909805197034340366) (lf 8120901717) (lf 8120901717)) (lf 3482023)) (node (node (lf 990879889489084556) (lf 9150512912042392404040) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5637767237) (lf 9076437670186895654920) (lf 5637767237) (lf 5637767237)) (node (lf 17114587295) (lf 1107996566926999572) (lf 17114587295) (lf 17114587295)) (lf 6420178589958019465240))) (node (node (node (lf 13355835527) (lf 8855220874082240544808) (lf 13355835527) (lf 13355835527)) (node (lf 792726454291169416) (lf 1157532865501102088) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 51132458688581) (lf 693631310174011404) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135043461982617780) (lf 7305793443383040573466) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 7527046286980976582794) (lf 9371864818334892130348) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703057) (lf 141300532297748) (lf 7583703057) (lf 7583703057)) (node (lf 117661972979906) (lf 738668406630432782) (lf 117661972979906) (lf 117661972979906)) (node (lf 1056889) (lf 1098971775352242218) (lf 1056889) (lf 1056889))) (node (node (lf 47830836387863) (lf 9372026952319524274228) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 141298653528106) (lf 12685107357) (lf 12685107357)) (node (lf 50033349713947) (lf 134148203397140) (lf 50033349713947) (lf 50033349713947)) (lf 981902379597906006)) (node (node (lf 8191210140627843104910) (lf 8043708269816829296716) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 882780298318888968) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105553) (lf 747687700647411734) (lf 2105553) (lf 2105553)) (lf 9150666008041444212760))) (node (node (node (lf 110510650499205) (lf 8043681228427855724584) (lf 110510650499205) (lf 110510650499205)) (node (lf 1053937981860438154) (lf 725164211797442572) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 990906280989769924) (lf 7748326142271943819276) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905775308983) (lf 9076897047244492931098) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113810124955787) (lf 7600869301964008489006) (lf 113810124955787) (lf 113810124955787)) (node (lf 1523894) (lf 141298653020182) (lf 1523894) (lf 1523894)) (node (lf 134704470319301) (lf 7748326143371455447054) (lf 134704470319301) (lf 134704470319301)) (node (lf 3424531) (lf 909835983359918150) (lf 3424531) (lf 3424531))) (node (node (lf 2080612379) (lf 9372080996614564446262) (lf 2080612379) (lf 2080612379)) (node (lf 12819292335) (lf 1157559257941311558) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 909817289648668692) (lf 6241820749) (lf 6241820749)) (lf 6198817656675055681552)) (node (node (lf 95119098552453) (lf 8855401038958056620110) (lf 95119098552453) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 6125057697579801018376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 882798990016725014) (lf 15503777959) (lf 15503777959)) (lf 9371927859933582409756))) (node (node (node (lf 10403045515) (lf 9371909852132142661672) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 88520215658510) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439695047) (lf 7305676342096147333132) (lf 122609439695047) (lf 122609439695047)) (node (lf 1153058410315284696) (lf 1107975676206317604) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 82209907429036952849072136) (lf 9371846805035894243374) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577388711) (lf 1157532866709061658) (lf 16577388711) (lf 16577388711)) (node (lf 52232641372183) (lf 7305676343195658960910) (lf 52232641372183) (lf 52232641372183)) (lf 3506497)) (node (node (lf 837756402579759242) (lf 9150548933142830039098) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1515697) (lf 630578716099051528) (lf 1515697) (lf 1515697)) (node (lf 6376087639) (lf 93465468026900) (lf 6376087639) (lf 6376087639)) (lf 7822338300747308433424)) (node (node (lf 29689901285415) (lf 9372081013107238862932) (lf 29689901285415) (lf 29689901285415)) (node (lf 110514274869385) (lf 7748515291257270468616) (lf 110514274869385) (lf 110514274869385)) (node (lf 8322416716) (lf 1098987168514752534) (lf 8322416716) (lf 8322416716)) (lf 8855220868584682405918)))) (node (node (node (node (lf 106661890015364) (lf 9371927861033094037534) (lf 106661890015364) (lf 106661890015364)) (node (lf 57727649128485) (lf 141300398063649) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410282221707) (lf 9076437672385918910476) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727597867061) (lf 7231871359099246788634) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 95117487743109) (lf 7527109346167288709164) (lf 95117487743109) (lf 95117487743109)) (node (lf 105015105904783) (lf 17247158292) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027448465) (lf 78066802130958) (lf 14027448465) (lf 14027448465)) (node (lf 1153060609204125884) (lf 9076680883258471776298) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 679963) (lf 9372026949020989390894) (lf 679963) (lf 679963)) (node (lf 12685107355) (lf 1157533967026012198) (lf 12685107355) (lf 12685107355)) (node (lf 14564384969) (lf 9002956941965119864846) (lf 14564384969) (lf 14564384969)) (lf 3449251)) (node (node (lf 1302559) (lf 8043744296414825070664) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 747672307484491784) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827037) (lf 134148204068884) (lf 1827037) (lf 1827037)) (lf 6715371531134182948888))) (node (node (node (lf 22541666230281) (lf 7379517376979811090472) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 1157536164036034568) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 882782497342144524) (lf 5167996941) (lf 5167996941)) (node (lf 2023543) (lf 9002893898167406329882) (lf 2023543) (lf 2023543))) (node (node (lf 25840603766799) (lf 9371873825534146887724) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686383) (lf 115459526115348) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158341) (lf 891790796242731022) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105585) (lf 7748524331441874059332) (lf 2105585) (lf 2105585))) (node (node (lf 5838921751) (lf 9371846809433940754486) (lf 5838921751) (lf 5838921751)) (node (lf 16980091061) (lf 1157533969039278148) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439131) (lf 765696601867108372) (lf 121510733439131) (lf 121510733439131)) (lf 1135039060579942512)) (node (node (lf 270361) (lf 8855401037858544992332) (lf 270361) (lf 270361)) (node (lf 5772001351) (lf 74773770190856) (lf 5772001351) (lf 5772001351)) (node (lf 1925349) (lf 909817289648668694) (lf 1925349) (lf 1925349)) (lf 6862900449926877265948))) (node (node (node (lf 110512261177481) (lf 8855355982071061905448) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131685) (lf 1157516373094875148) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 6125057699778824273932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144050661371592886) (lf 7453232293481722200100) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 113811198697607) (lf 9371765740242601426990) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443187381) (lf 111061479538710) (lf 16443187381) (lf 16443187381)) (node (lf 990910679573217476) (lf 6125057700878335901710) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3490073) (lf 9076743949046417866822) (lf 3490073) (lf 3490073))) (node (node (lf 6107144219) (lf 9371846811632964010042) (lf 6107144219) (lf 6107144219)) (node (lf 17114325167) (lf 141300801011786) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 765703198936973332) (lf 6241755165) (lf 6241755165)) (lf 8855148803294062952464)) (node (node (lf 125905424130181) (lf 8855419053356566134862) (lf 125905424130181) (lf 125905424130181)) (node (lf 1646665) (lf 6272640657369000624136) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 93465468026902) (lf 62129453998121) (lf 62129453998121)) (lf 9298275991627431346204))) (node (node (node (lf 13624369291) (lf 9150666016837537234984) (lf 13624369291) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 1157509776159227918) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999913480378728646) (lf 9002776796880513089548) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1153058410180837560) (lf 7453250308979743342630) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 114908697059469) (lf 7822347324439237607470) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639529) (lf 141297579786266) (lf 8120639529) (lf 8120639529)) (node (lf 135804250415315) (lf 9076563774274997141518) (lf 135804250415315) (lf 135804250415315)) (lf 3539273)) (node (node (lf 981886983952621706) (lf 9298140900131284402234) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 2105521) (lf 7305541231908302716936) (lf 2105521) (lf 2105521)) (node (lf 8523604055) (lf 909834881834975252) (lf 8523604055) (lf 8523604055)) (lf 8855364976076177129488)) (node (node (lf 100617059377319) (lf 9371927891819419615318) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502109321) (lf 7748542312855034740744) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523751503) (lf 1098989367538040854) (lf 8523751503) (lf 8523751503)) (lf 9150404802561591132190)))) (node (node (node (node (lf 11074117765) (lf 9372080983420424912926) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335525) (lf 1157502079175065608) (lf 101716168335525) (lf 101716168335525)) (node (lf 8634058124478226456770) (lf 765688905285664780) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68177774944308) (lf 9002758790178584969242) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 112711552868493) (lf 9297996777246626889772) (lf 112711552868493) (lf 112711552868493)) (node (lf 855780697969082510) (lf 141298250317844) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 14027399313) (lf 882783596853755918) (lf 14027399313) (lf 14027399313)) (node (lf 1040479) (lf 9002902914162754109482) (lf 1040479) (lf 1040479))) (node (node (lf 5704491029) (lf 9371765743541136310324) (lf 5704491029) (lf 5704491029)) (node (lf 12550758555) (lf 141298385092646) (lf 12550758555) (lf 12550758555)) (node (lf 16711885013) (lf 90162369576980) (lf 16711885013) (lf 16711885013)) (lf 3416479)) (node (node (lf 52228882882575) (lf 8855419050058031251528) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747289221) (lf 909801896485748744) (lf 117111747289221) (lf 117111747289221)) (node (lf 1826977) (lf 765696601867108374) (lf 1826977) (lf 1826977)) (lf 7600842268271616311320))) (node (node (node (lf 21991843299337) (lf 9150404808059149271080) (lf 21991843299337) (lf 21991843299337)) (node (lf 3892674603) (lf 1157559253780561928) (lf 3892674603) (lf 3892674603)) (node (lf 100344237589254090412032012) (lf 76972793446412) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826975031351) (lf 891797395594592282) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42884040736783) (lf 8855419034664868462636) (lf 42884040736783) (lf 42884040736783)) (node (lf 11879653521) (lf 141303619682324) (lf 11879653521) (lf 11879653521)) (node (lf 64327672045589) (lf 1098956382188781582) (lf 64327672045589) (lf 64327672045589)) (node (lf 3514795) (lf 909834883848290372) (lf 3514795) (lf 3514795))) (node (node (lf 84628054252200188107210772) (lf 9150512902146787754038) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341791) (lf 141300398358596) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 945840589646282772) (lf 122610245001371) (lf 122610245001371)) (lf 5829855753602429288464)) (node (node (lf 1319065) (lf 9150666036628746534988) (lf 1319065) (lf 1319065)) (node (lf 127008023060679) (lf 6125012661583527231496) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 765703198936973334) (lf 1925315) (lf 1925315)) (lf 9371720694350722990108))) (node (node (node (lf 7379454313395251101828) (lf 8855364989270316662824) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 4094009387) (lf 1157533965281181708) (lf 4094009387) (lf 4094009387)) (node (lf 5302214727) (lf 7748371178268217606156) (lf 5302214727) (lf 5302214727)) (node (lf 66528440393833) (lf 7231889378995314442276) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7600842263877932630150) (lf 8855274920576303972398) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520925860) (lf 10805379094) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269854716100) (lf 738668411193950222) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3522845) (lf 1107996566927245386) (lf 3522845) (lf 3522845))) (node (node (lf 50031738740763) (lf 7896134307331279798330) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 141301337882706) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 945847186716147732) (lf 16980353243) (lf 16980353243)) (lf 7822203192758487072784)) (node (node (lf 125906229436549) (lf 9150666037728258162766) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 7231889363602151653384) (lf 40136939708425) (lf 40136939708425)) (node (lf 61579698176040) (lf 909834881834975254) (lf 61579698176040) (lf 61579698176040)) (lf 8855193846986918133790))) (node (node (node (lf 42333143965709) (lf 9372062974519473537064) (lf 42333143965709) (lf 42333143965709)) (node (lf 846771849111306380) (lf 882794047180668942) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 999913480378695822) (lf 882782499758440460) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8523571259) (lf 882796793409601574) (lf 8523571259) (lf 8523571259))) (node (node (lf 114908697043081) (lf 9150512897748741242926) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416639129) (lf 1157518573728776228) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 882783599270068238) (lf 135804116164807) (lf 135804116164807)) (lf 3539285)) (node (node (lf 51131384569877) (lf 9372026955618059157562) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630403) (lf 5682236760618164142088) (lf 1630403) (lf 1630403)) (node (lf 14967070927) (lf 909835981346619412) (lf 14967070927) (lf 14967070927)) (lf 9371900831738748370960)) (node (node (lf 127004935774343) (lf 9298276023513268551766) (lf 127004935774343) (lf 127004935774343)) (node (lf 972888033719779464) (lf 945830695518486536) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8456634446) (lf 1108000964973576214) (lf 8456634446) (lf 8456634446)) (lf 9371783745845017919518)))) (node (node (node (node (lf 9597689991) (lf 7379481348182792060968) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 141296371154952) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478159274122) (lf 945832893064839180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905641074869) (lf 7748398207562563272730) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112711552966797) (lf 9371846803936382615596) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719377) (lf 141298653020180) (lf 3288719377) (lf 3288719377)) (node (lf 6107619411) (lf 78072305057806) (lf 6107619411) (lf 6107619411)) (node (lf 140754603131070) (lf 9002920928561263624234) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 46732801187861) (lf 9371864822732938641460) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 1157533967294447658) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 108856348950548) (lf 16711884953) (lf 16711884953)) (lf 1144021519950659638)) (node (node (lf 105014032031887) (lf 9372026963314640552008) (lf 105014032031887) (lf 105014032031887)) (node (lf 8412634141899923931268) (lf 1107960283042840584) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810593) (lf 945840589646282774) (lf 1810593) (lf 1810593)) (lf 8855337958876459368472))) (node (node (node (lf 110510650499207) (lf 9150422822457658785832) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167038635) (lf 88520081440780) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713566560397) (lf 6125012663782550487052) (lf 112713566560397) (lf 112713566560397)) (node (lf 69277219209270) (lf 9002956948562189631514) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 113809185431687) (lf 9298239971626505338924) (lf 113809185431687) (lf 113809185431687)) (node (lf 12550856885) (lf 141297579147286) (lf 12550856885) (lf 12550856885)) (node (lf 119311307530437) (lf 6272586617472006963214) (lf 119311307530437) (lf 119311307530437)) (node (lf 3440913) (lf 9076743947946906239044) (lf 3440913) (lf 3440913))) (node (node (lf 118759605141657) (lf 8855419040162426601526) (lf 118759605141657) (lf 118759605141657)) (node (lf 12819325111) (lf 1157536168196784198) (lf 12819325111) (lf 12819325111)) (node (lf 999920078253801626) (lf 747687700647411732) (lf 999920078253801626) (lf 999920078253801626)) (lf 7600743184681767469072)) (node (node (lf 2953117733) (lf 9372062994310682837068) (lf 2953117733) (lf 2953117733)) (node (lf 118211393151111) (lf 7748326140072920563720) (lf 118211393151111) (lf 118211393151111)) (node (lf 15369543845) (lf 945847186716147734) (lf 15369543845) (lf 15369543845)) (lf 9371783744745506291740))) (node (node (node (lf 9597722763) (lf 8855392010868080934952) (lf 9597722763) (lf 9597722763)) (node (lf 90671650296583557193433100) (lf 1157540562351046668) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5302181903) (lf 747674510937079820) (lf 5302181903) (lf 5302181903)) (node (lf 113643749955258445950812216) (lf 9076680879959936892964) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187857) (lf 7600959373956556062766) (lf 1187857) (lf 1187857)) (node (lf 16577405111) (lf 141303753916438) (lf 16577405111) (lf 16577405111)) (node (lf 52232641470487) (lf 7453232281387094294542) (lf 52232641470487) (lf 52232641470487)) (node (lf 3522857) (lf 9076897078030818508882) (lf 3522857) (lf 3522857))) (node (node (lf 102814874558603) (lf 9371873833230728282170) (lf 102814874558603) (lf 102814874558603)) (node (lf 1548473) (lf 141303753916520) (lf 1548473) (lf 1548473)) (node (lf 14832803997) (lf 882798990016725012) (lf 14832803997) (lf 14832803997)) (lf 9150404794865009737744)) (node (node (lf 1026919682362613892) (lf 9372062995410194464846) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 99135754527527676485877768) (lf 765686710423339016) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8389533773) (lf 1107993268392067094) (lf 8389533773) (lf 8389533773)) (lf 9371720695450234617886))) (node (node (node (lf 41783321034765) (lf 7600842279266732589100) (lf 41783321034765) (lf 41783321034765)) (node (lf 3154468903) (lf 909815644944941070) (lf 3154468903) (lf 3154468903)) (node (lf 7583965261) (lf 891789699013197836) (lf 7583965261) (lf 7583965261)) (node (lf 8456454202) (lf 9076707902657212792870) (lf 8456454202) (lf 8456454202))) (node (node (lf 7674638256168252850316) (lf 8855401021365870575662) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711622837) (lf 1157536165915082788) (lf 16711622837) (lf 16711622837)) (node (lf 1108004270019068102) (lf 7748524301755060109326) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3473761)) (node (node (lf 103914386186381) (lf 9298077857433082495048) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 7305550239107557474312) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 1107994367903711252) (lf 17114587351) (lf 17114587351)) (lf 9372080975723843518480)) (node (node (lf 1035927981531660455) (lf 9298239996915272777818) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 49483258363979) (lf 639588114377064460) (lf 49483258363979) (lf 49483258363979)) (node (lf 925801) (lf 6125057707475405668378) (lf 925801) (lf 925801)) (lf 9371864810638310735902))))) (node (node (node (node (node (lf 1138823) (lf 9371873817837565493278) (lf 1138823) (lf 1138823)) (node (lf 22542605918217) (lf 9372081028500401651824) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509478091) (lf 7453124193896525578252) (lf 129206509478091) (lf 129206509478091)) (node (lf 140753663295664) (lf 9002749782979330211866) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 95118293049483) (lf 9150395803058917769260) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524477583) (lf 1157559254183215118) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027448525) (lf 9002920912068589207564) (lf 14027448525) (lf 14027448525)) (node (lf 8389566525) (lf 7748515309948968140842) (lf 8389566525) (lf 8389566525))) (node (node (lf 679957) (lf 9371927869829187059758) (lf 679957) (lf 679957)) (node (lf 3959775259) (lf 765703206922960934) (lf 3959775259) (lf 3959775259)) (node (lf 8120901705) (lf 9002920913168100835342) (lf 8120901705) (lf 8120901705)) (lf 3375481)) (node (node (lf 990895282853224602) (lf 9298086864632337252424) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 117111747322053) (lf 74768267247624) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 115455700910100) (lf 778329) (lf 778329)) (lf 6715326495137909162008))) (node (node (node (lf 13356032135) (lf 9150368779262130241576) (lf 13356032135) (lf 13356032135)) (node (lf 828755251310133384) (lf 891801246032773128) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5167996997) (lf 738667307118805004) (lf 5167996997) (lf 5167996997)) (node (lf 1117027413064843444) (lf 7453367395972985421850) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 7527046286980775231620) (lf 7896134299634698403884) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702701) (lf 111061479538708) (lf 11879702701) (lf 11879702701)) (node (lf 119860996235458) (lf 747675606019391502) (lf 119860996235458) (lf 119860996235458)) (node (lf 2105599) (lf 1107978974741200938) (lf 2105599) (lf 2105599))) (node (node (lf 47832447000599) (lf 9372080995515052818484) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 1157559256062263338) (lf 16980091067) (lf 16980091067)) (node (lf 6107586587) (lf 135247849242644) (lf 6107586587) (lf 6107586587)) (lf 1080983770423492698)) (node (node (lf 999903581619609742) (lf 8855365009061525962828) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 47284235075655) (lf 891787497707847688) (lf 47284235075655) (lf 47284235075655)) (node (lf 1712289) (lf 765702099425329174) (lf 1712289) (lf 1712289)) (lf 9372026936926361485336))) (node (node (node (lf 110512261111941) (lf 8855337967672552390696) (lf 110512261111941) (lf 110512261111941)) (node (lf 1053944578930204810) (lf 1157509776025010188) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8117504253868195217548) (lf 693631315408535564) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 135805189939383) (lf 6272640672762163413028) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 113811198697611) (lf 7600878309163263246382) (lf 113811198697611) (lf 113811198697611)) (node (lf 1482805) (lf 107762944606230) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 693632414920163342) (lf 134704738771141) (lf 134704738771141)) (node (lf 3408153) (lf 9002920943954426413126) (lf 3408153) (lf 3408153))) (node (node (lf 32437673631771) (lf 7600959380553625829434) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819292319) (lf 1157560357452955718) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 945846087204503572) (lf 8389369941) (lf 8389369941)) (lf 6346391609265000529936)) (node (node (lf 125905692598437) (lf 9150548944137946316878) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 6272631650169745866760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135255433986214) (lf 891806189405683734) (lf 135255433986214) (lf 135255433986214)) (lf 9150666010240467468316))) (node (node (node (lf 11476787339) (lf 8855419032465845207080) (lf 11476787339) (lf 11476787339)) (node (lf 103915460059277) (lf 141296773791758) (lf 103915460059277) (lf 103915460059277)) (node (lf 113813078204559) (lf 7453250294686092181516) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153058410315284664) (lf 9076897052742051069988) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907429036952849055752) (lf 8855355985369596788782) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107989974287311014) (lf 1157533966220705818) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65427317907479) (lf 7453250295785603809294) (lf 65427317907479) (lf 65427317907479)) (lf 3522881)) (node (node (lf 981871590655615114) (lf 9298122885732774887482) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1515681) (lf 5682227753418909384712) (lf 1515681) (lf 1515681)) (node (lf 6376087631) (lf 1098971775351734292) (lf 6376087631) (lf 6376087631)) (lf 9298077826646756917264)) (node (node (lf 3087335463) (lf 8855419057754612645974) (lf 3087335463) (lf 3087335463)) (node (lf 114912455614601) (lf 9002893888271801679880) (lf 114912455614601) (lf 114912455614601)) (node (lf 8322416684) (lf 1107994367903711254) (lf 8322416684) (lf 8322416684)) (lf 9297942726354516951070)))) (node (node (node (node (lf 9463472261) (lf 9150666011339979096094) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 141300800765985) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 76967290503180) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528305913909) (lf 7305658335394219212826) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 112709673787525) (lf 7600896322462261133356) (lf 112709673787525) (lf 112709673787525)) (node (lf 7010555477762724118670) (lf 88521021014036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 693632409685622798) (lf 14027432137) (lf 14027432137)) (node (lf 140754468700348) (lf 7453376411968333201450) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 1234031379621265428) (lf 9298276001523035996206) (lf 1234031379621265428) (lf 1234031379621265428)) (node (lf 103916399583387) (lf 909818394999078950) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885015) (lf 9076743918260092289038) (lf 16711885015) (lf 16711885015)) (lf 3473785)) (node (node (lf 17044242358287) (lf 8855401035659521736776) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111478853765) (lf 765686706262409224) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827033) (lf 135247849914388) (lf 1827033) (lf 1827033)) (lf 8855193843688383250456))) (node (node (node (lf 40133852274697) (lf 7600878305864728363048) (lf 40133852274697) (lf 40133852274697)) (node (lf 32438747504683) (lf 1157540562082611208) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448837) (lf 891789696731103244) (lf 5436448837) (lf 5436448837)) (node (lf 69827109511255) (lf 9076680874462378754074) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 43432789811215) (lf 9150539918246993887276) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879686313) (lf 115457378631700) (lf 11879686313) (lf 11879686313)) (node (lf 46734814781461) (lf 909805195020648462) (lf 46734814781461) (lf 46734814781461)) (node (lf 3416479) (lf 9002902928456405270596) (lf 3416479) (lf 3416479))) (node (node (lf 47832447049751) (lf 9371864823832450269238) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 1157536168062566468) (lf 12684992669) (lf 12684992669)) (node (lf 121510733373595) (lf 882790193923571732) (lf 121510733373595) (lf 121510733373595)) (lf 1144046259834699888)) (node (node (lf 270353) (lf 9298122895628379537484) (lf 270353) (lf 270353)) (node (lf 118211393167559) (lf 1098953083653898248) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876163) (lf 945846087204503574) (lf 1876163) (lf 1876163)) (lf 7526983236581629083676))) (node (node (node (lf 110512261243017) (lf 9298077839840896450600) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703019) (lf 1157518572118163468) (lf 3288703019) (lf 3288703019)) (node (lf 990906280989720716) (lf 6272631652368769122316) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1117028512710705334) (lf 7748380198661611896868) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 113811198828687) (lf 7379535394676855488558) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058213) (lf 141300800765974) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269854716114) (lf 6272631653468280750094) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3375389) (lf 1107994367903989830) (lf 3375389) (lf 3375389))) (node (node (lf 50031738724379) (lf 8855355991966666555450) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 1157559258209747018) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 882796790993436692) (lf 8389369885) (lf 8389369885)) (lf 7895963147455695224848)) (node (node (lf 99517413499013) (lf 9150566958536455831630) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 7453232278088559411208) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 1098971775351734294) (lf 66527500509225) (lf 66527500509225)) (lf 9372080982320913285148))) (node (node (node (lf 13624500363) (lf 9298239969427482083368) (lf 13624500363) (lf 13624500363)) (node (lf 846773498580123812) (lf 1157515273717448718) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8191291231262545068174) (lf 9076563773175485513740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523849819) (lf 765703203097755686) (lf 8523849819) (lf 8523849819))) (node (node (lf 114908697059465) (lf 7896134300734210031662) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639513) (lf 1157559254988521498) (lf 8120639513) (lf 8120639513)) (node (lf 135804250415303) (lf 7305793436785970806798) (lf 135804250415303) (lf 135804250415303)) (lf 3391821)) (node (node (lf 1286173) (lf 9371927876426256826426) (lf 1286173) (lf 1286173)) (node (lf 2105505) (lf 7748263089678137262088) (lf 2105505) (lf 2105505)) (node (lf 8523604047) (lf 945863679390810132) (lf 8523604047) (lf 8523604047)) (lf 9150512881256066826256)) (node (node (lf 96218610196615) (lf 9150666042126304673878) (lf 96218610196615) (lf 96218610196615)) (node (lf 972891882211819716) (lf 909801898499457032) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523751471) (lf 1107996566926999574) (lf 8523751471) (lf 8523751471)) (lf 9371765731446508404766)))) (node (node (node (node (lf 13221601413) (lf 6420241649148895789096) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 725157614459142152) (lf 92919941079177) (lf 92919941079177)) (node (lf 8043708269824413548682) (lf 882782497342128140) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 65978550091828) (lf 9076545766473557393434) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 95118293049477) (lf 9371783753541599313964) (lf 95118293049477) (lf 95118293049477)) (node (lf 855780697969049742) (lf 91270269943828) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16174948497) (lf 891790796242714638) (lf 16174948497) (lf 16174948497)) (node (lf 1040447) (lf 9076689890457726533674) (lf 1040447) (lf 1040447))) (node (node (lf 29139004497941) (lf 8855274923874838855732) (lf 29139004497941) (lf 29139004497941)) (node (lf 855787295844155546) (lf 1157559255793827878) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368537) (lf 91262015422484) (lf 14564368537) (lf 14564368537)) (lf 3383707)) (node (node (lf 52231030431767) (lf 9150566955237920948296) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840311429) (lf 945830694041583624) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810649) (lf 882790193923571734) (lf 1810649) (lf 1810649)) (lf 9297942723055982067736))) (node (node (node (lf 39584029343753) (lf 9371765736944066543656) (lf 39584029343753) (lf 39584029343753)) (node (lf 3892690987) (lf 1157560353292206088) (lf 3892690987) (lf 3892690987)) (node (lf 114912724082885) (lf 1098955282677153804) (lf 114912724082885) (lf 114912724082885)) (node (lf 69277286588502) (lf 9002902905366661087258) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 96216999387275) (lf 9298140892434703007788) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686377) (lf 135250735710228) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 1107963581577740302) (lf 64327135043605) (lf 64327135043605)) (node (lf 3547567) (lf 9002920942854914785348) (lf 3547567) (lf 3547567))) (node (node (lf 84628054252200188107210760) (lf 9371900852629469298742) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 1157559257807093828) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 84669374873620) (lf 120410684874907) (lf 120410684874907)) (lf 6346364587667236257808)) (node (node (lf 1319057) (lf 9298239989218691383372) (lf 1319057) (lf 1319057)) (node (lf 118210990497927) (lf 6272586614173472079880) (lf 118210990497927) (lf 118210990497927)) (node (lf 128658297356482) (lf 882796790993436694) (lf 128658297356482) (lf 128658297356482)) (lf 7600842270470639566876))) (node (node (node (lf 7379454317793297612932) (lf 9150512894450206359592) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3020251149) (lf 909815644810723340) (lf 3020251149) (lf 3020251149)) (node (lf 43435743043599) (lf 6272640659568023879692) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528306077785) (lf 7305676355290286866468) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7600842271574581174410) (lf 9150422825756193669166) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1499191) (lf 17247830038) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9076536752677232869390) (lf 1761367) (lf 1761367)) (node (lf 3359007) (lf 9076897073632771997770) (lf 3359007) (lf 3359007))) (node (node (lf 6107389979) (lf 8043708259921224646714) (lf 6107389979) (lf 6107389979)) (node (lf 1564849) (lf 1157559258746617938) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 91266444738580) (lf 14832853149) (lf 14832853149)) (lf 8855220860888101011472)) (node (node (lf 810742502202318980) (lf 9298239990318203011150) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259986953) (lf 7305676339897124077576) (lf 57729259986953) (lf 57729259986953)) (node (lf 65977744687144) (lf 945863679390810134) (lf 65977744687144) (lf 65977744687144)) (lf 6420241643651337650206))) (node (node (node (lf 42334217707533) (lf 9372080988917983051816) (lf 42334217707533) (lf 42334217707533)) (node (lf 846773498580074636) (lf 1157532865903755278) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 999912930287337614) (lf 9076680866765797359628) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8456732762) (lf 9076680881059448520742) (lf 8456732762) (lf 8456732762))) (node (node (lf 114910844559497) (lf 9298086850338686091310) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622839) (lf 882795697723179044) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 9002893891570336563214) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375457)) (node (node (lf 85837127663781805736280084) (lf 9372062984415078187066) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 6051171642093026263048) (lf 1663171) (lf 1663171)) (node (lf 17114587355) (lf 945864778902454292) (lf 17114587355) (lf 17114587355)) (lf 9298239956233342550032)) (node (node (lf 100617059360903) (lf 9372062999808240975958) (lf 100617059360903) (lf 100617059360903)) (node (lf 972891882211819656) (lf 9002956938666584981512) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 8456634414) (lf 134148204068886) (lf 8456634414) (lf 8456634414)) (lf 7600959365160463040542)))) (node (node (node (node (lf 11208302727) (lf 7600842277067709333544) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 1157516372826439688) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 76972793430028) (lf 1679437) (lf 1679437)) (node (lf 134705544077493) (lf 765696606027989018) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 6346382602072256233604) (lf 7600977387255553949740) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 107762944606228) (lf 3288702993) (lf 3288702993)) (node (lf 49483795300435) (lf 1098956382188765198) (lf 49483795300435) (lf 49483795300435)) (node (lf 1153061708849987774) (lf 9076707904856236048426) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 2080579607) (lf 8855364995867386429492) (lf 2080579607) (lf 2080579607)) (node (lf 8389107741) (lf 909820594022334506) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 111055640641556) (lf 1794139) (lf 1794139)) (lf 981894683016511560)) (node (node (lf 122606218076303) (lf 9298276015816687157320) (lf 122606218076303) (lf 122606218076303)) (node (lf 8412670170696942895236) (lf 693629111150755848) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1777873) (lf 84669374873622) (lf 1777873) (lf 1777873)) (lf 9371864807339775852568))) (node (node (node (lf 110512261111943) (lf 9371783751342576058408) (lf 110512261111943) (lf 110512261111943)) (node (lf 102816082649227) (lf 141296639574028) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849485) (lf 6272586616372495335436) (lf 121509793849485) (lf 121509793849485)) (node (lf 140204444672215) (lf 9076743924857162055706) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113810124972175) (lf 9372026947921477763116) (lf 113810124972175) (lf 113810124972175)) (node (lf 12483739828) (lf 141298250317846) (lf 12483739828) (lf 12483739828)) (node (lf 134704738771155) (lf 7231817309306648477710) (lf 134704738771155) (lf 134704738771155)) (node (lf 3457297) (lf 1107993268392362052) (lf 3457297) (lf 3457297))) (node (node (lf 972878685320454280) (lf 9150666024534118629430) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12819325103) (lf 1157540566243360838) (lf 12819325103) (lf 12819325103)) (node (lf 990912328639266970) (lf 765702099425329172) (lf 990912328639266970) (lf 990912328639266970)) (lf 7895891089861657165840)) (node (node (lf 3489988645) (lf 9372081008709192351820) (lf 3489988645) (lf 3489988645)) (node (lf 127007486173319) (lf 693629116385280008) (lf 127007486173319) (lf 127007486173319)) (node (lf 134155788124324) (lf 91266444738582) (lf 134155788124324) (lf 134155788124324)) (lf 7822338307344378200092))) (node (node (node (lf 10403029131) (lf 8043744278822639026216) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292645) (lf 141296640262156) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300615) (lf 9002758782482003574796) (lf 114912858300615) (lf 114912858300615)) (node (lf 113643749955258445145505848) (lf 7748524313849688014884) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9346855575561) (lf 8855337970971087274030) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802102669479) (lf 1157515274522755098) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 747675610448707598) (lf 65426781003847) (lf 65426781003847)) (lf 3391789)) (node (node (lf 120409073885339) (lf 8855392020763685584954) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548465) (lf 1157560360539963508) (lf 1548465) (lf 1548465)) (node (lf 16980353229) (lf 891806189405683732) (lf 16980353229) (lf 16980353229)) (lf 9371765723749927010320)) (node (node (lf 1026919682631049348) (lf 9372081009808703979598) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 99135754527527676485861384) (lf 9002776794681489833992) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8389533741) (lf 909835981346619414) (lf 8389533741) (lf 8389533741)) (lf 7379481342685233922078))) (node (node (node (lf 41784394776589) (lf 8855220876281263800364) (lf 41784394776589) (lf 41784394776589)) (node (lf 3154468879) (lf 1157536164438687758) (lf 3154468879) (lf 3154468879)) (node (lf 5436448785) (lf 9002902897670079692812) (lf 5436448785) (lf 5436448785)) (node (lf 2072701) (lf 1107976775717945382) (lf 2072701) (lf 2072701))) (node (node (lf 7674638256168252850312) (lf 9150548926545760272430) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416524441) (lf 1157540563961659428) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101254) (lf 891790798524825614) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3490145)) (node (node (lf 121506572230797) (lf 9371864833728054919240) (lf 121506572230797) (lf 121506572230797)) (node (lf 46184589230149) (lf 7453124191697502322696) (lf 46184589230149) (lf 46184589230149)) (node (lf 14967038111) (lf 945866977925742612) (lf 14967038111) (lf 14967038111)) (lf 6346382606463792283672)) (node (node (lf 1035923583082487942) (lf 9372026973210245202010) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5235114059) (lf 6051171644292049518604) (lf 5235114059) (lf 5235114059)) (node (lf 925777) (lf 7231862351899992031258) (lf 925777) (lf 925777)) (lf 7822347315643144585246))))))
set_option maxRecDepth 524288 in
private def p34857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3efc3af419180e21a9c35689410d56250c315892d0b92141c24086a305de198438586b1032206b435e87b901221d7c15280e6832301c435386ad12821aac4a1862b125a172428386a9128a06442ee875f012a24ba445c5df11151fbe1cf85b916b51c7635586a90b72188236dcf3501fd18ae35386ad12821aa44a28fc90d4e1ab44a0862b106e1b6c01586a9128a16841b485df11163efc3af802d1fa118ae36d802b0b4a168431583f883231aa43538945063e153c3568941090a0a940d786ab12861a8c1b786610e121c2c35786b10da21af437d817901c6162c0a1819101563e5c3f7462b8d521a9c4a28387126e1aac4a1860b07121ab44a086db0056177c445836d06d208ac0e1862b0bfa2d6a36dc6a70d56250c35689410d5225142d285a106da0da436d85cb106e1c741fc822b0bbe17742de888b125e070c1c389150c56183451a471d8d4e1ab44a086a9128a3f2435386ad12821aac4a186db0b9620dc026875f009e1e64023803f1f9e3f3438e85a50b360dbc1b18fc1089e112c1c383891f8e3ecc44580730f7206247e5c06d00193ece35386ad12821aac4a185cb106e1aa41b6836304ee3ecc0e1862a9f8f1aa435389450d56250c49b860b0d5a25041b6836314c2177c315888b038609da7e0c6a70d5a250424286ab128614240d6871d00e2039c35d86bd0d7e1abc35886b30da21b2437186fd026e065c3dc80890019065e35486a7128a1a8c2c9836f06b6153c18f858b02f20d440cb814303461fba36dc6a70d56250c35689410d5225142d285a10b360dbc1b485df0bba222c4978fd30db63f2c2278071012a02743af87b9035e0a942a7831f1f8a1aec35786d102f205ec7e08fc69fa71a9c35589430b420da41778fcf1fa33da43cc46db94661a9c3558943126e141435489450c161a8c330870f0d661b6c38586b10d7a1ab44a085dd125e177c44585a50b360db41b18fcd1f8a113c13b838903722d6c108862b038620da7e2c071012a1d7c0d78fc49f9f0bb41778837009e1e627e6c2a3054a20dc026875e9f971a9c35689410d5225141c38fc98bba24ba7e3c1430d4e1aac4a186ad12821aa44a286a30b4a16842cd836f06c613540c386090f7219840b8870b0bbe1774358888b125e1af422780950ebe0a947e2c48501cd3f0e2948b489f83142409e87989f7f16941b7836d012a04027dec5c50b6d3ece35486a7128a1aac4a189370c163eca7ddc3870c413ee601f804700193ede56b84e916853ed655c865515653ece55a86a706c6166c1b7818b0f723ec408887989f6316841b7836902793ebe18a82be9f5b01ac0064fab8b763c827d4c06502d93e9e27d83ca9f4b017c0064fa3885210027d0c5a50b42005c00783f89f3f01940064f9d859207027cdc2af1f0d0f2e1ba83ca94a7123c5294f998b2611d27cbc35b0b2606927cac15d00193e4e02f80a29f2306cc192833d06e11e1605880af0f093e3e153827294a70e1c1f84a5194a2294c1b846078d5a181a54ac5510aa60e82549ca9515260dc27c6c40508dd1e263c480ad0f293e2e2fe85f88fbf3e2c05880af0fbd3e2e3fb80ad11b93e261b9839e9f0f070c1154f679ece192a7c2c375076600327c1c5db0b6d3e0602f809e9eff1adc3814f7d8d621c2a7bdc58b0da21c5437c46ff8366158404e81888d6b1ad437f858a9ef308a401383f695f314643354af795f22bdc1b84f7785c20b127bac2af0652070c524ca4b14920dc27b9c1b51ed216841b84f7186520abc1b84f6f8b7a111209dc1b502752a66289848f070e0fe254bca9715320dc2583cb0716120dc27b6c02700193dae54d8a9d06e13da60da813e834306c41a081a09ecf16cc2e185c10052003226ec3770bb2107226cc4dd09b2162a7b2c7170dc10f0e1ba83c29ec71c543684f6180c2099404f4f5f8b7616da7aec6ad0d521a9c4ef85ef13ad3d6e354888111d13d6613e828114e523ae35686a90d4e244c48685dd11d53d5e1b683630032005c13b483d8b4a0dbc1b6809501f920e635686ab107a20e42e4883a9eab09ec11b4f53820a2ae279ac05d1e693d1e35686ab1e8d3d46102820b041228dc5828f4f8022076a7a6c45708053d2e009800c9e931ab435585cd0b9e24fa7a3c5cd0b9e27ba7a2c0131e053d0e59384ad16353d061bb8017087a0e8279fc27d04653cf610481be9e770a040f54f3996be12b459c4f3788aa2d1a79ac01700193cce08d8ab49e6310b42004f2f8b42166c00c84d48477003411d81de9e5b13143104f2b807a03fa794c0e9003a3c9e02e80d49e4b18d44884f238c662772790c6ab0d520b4c31148818d5a1aa478988809e3f2bf41048b4c9e3b2c0c1048b5a9e370174012800c9e33109c2004f178d561a9c27a86489e2b0b5c0f54f138d5a1aa42f085e31215220644085dd10fd3c4635686a71206241c2f684029e1f0b640f44f0d85aa0b02785c25b085a3c260b880809e0f003c2da8f0580ba3c0e00e800c9e0301740064eff884e0e1277ec2530381231635586a9118a23d430688f69df7274c2f789cc9df313e43244ef78bc2178c4fe4ef584fa2b12779c27d046d3bc613e81ea9ddf2c941048af49ddb09f45924eeb88aa100a774c6ab0d521a9c3268649057a16ac3114ee785ca3b962e1864a9dc709f45894ee186da0da40f682229dbf16942d083af07dd) (ReplayFast.packedGroup 6 0x17c03183170a7a0a864ba867313fd07be35686a706da0d6c055827b051e2432071c6a70d5a038c7d887a703de009400e8023200107be35386ab0d5a281417785090d4616942c9836f06da0d6c07f8021003e00f401d81a71fa6204c56b8a85162a3ffc0c9818f0c5a2bb432f87070d721b840f7828f164a09ec48641ef8d521a9c3568a07045a0c544ba83190611038e35686a703de007c1b6835b003a1de401582a1007e2674241836904460c74147890d004216947cc80e31dd90c760dc86a70d5a3ec43d381ad00e21aa4503822d04ca22fc18e829f04ba039c36f87150d7507be15086a70d5a1de47d887a70d9207bc4ce802f08b6286451486ad0d4e16942c9847508ba276222dc0070d5a1a9c3978023042107be4a182a081c70a8435386ad0ef21aac5028fb10f4e14240d680710d52281c35189d903de2434058829d14f6038c22d84550d7e29fc359843d0dfa0cd42a5858a83df0db41ad81ef052d1b261b6836912810a8635386ad0ef23ec43d38871054224bc01685a50b420fdc23cc00700021ab4353859306de0d6c7c2802513b228640d380af10250a8635386ad0ef221c41508fb10f4e00b400380010d5628141778509035a01c43548a070d4616942d0859b0b260dbc1b1835b003a008400f805b034e204c23c80e70d7a1ac4364870b026e3ffc09281230c5a27cc0c8865d09f2182c30683ef13c624941c384a1057a02840b6818688f31a9c35685a50b2611e423a89d8a00706b409c80e70d921c3435e50018b4a16841b6836904520fdc4974fff8d5a1a9c2d0859306d20d6c27f82e713e6049c0c84ffd8a5227fa7fdc593077a11d27fbcaef150e063c56c46d78d521a9c3568a07063e153c0d5859b0b260cdc7fd81790d9e1ae436b81990ad63fda7fdc6a70d5a166c2c98ff982923fde29e89fe9feb16841b78369001e05027bdcf7b02f13fc627089f29ddb3fc47f983d31dda2c527f9cb0d04fa2c727f8cb1b04fa2c2a7f7ca3507aa2cda48ac06912293f3e2e68fce9fdb2d0c22a8b4c926f1ab435586a7140a27742f8891082f70c7c0bd46e3926e1b8c59683d716693f6616c81909fa71ab43538fd30b923f627e9c6ad0d4e3f4c4ce4f8786da0da47c34fd18b963f427f5c58b01c61bf435986be8e2f1c5c36b4fe980de00327f3c139106e05ea7f2c05f1f2d3f8e041800c937b16ec31149378dc60f6449b488b8d5a1aa4353888b137a281a7f0c2c70c453f7e031800c9fbb04043bc4fdb8f3200327ecc5cf10e13f5e2dd81dc914b21dc2e488a490970f644254fd59672109c5a94fd38b96212a7e7c03114653df635486a70d5628243568a070b4a16841fc89a30b9200bc5194f658d561aa43538a090c6627e205ec6a90d4e164c1ad836f034e20543558a090d4616942d083ef150a2cd45a18ad7134606541e8858b0cc23df437d40bb8d521a9c3568a070b4a0dbc1b680ff017602f4799c9130be2277a4dec5e1118525fe17382c091171ab4353888a92a70db41b4836306b6007c7b9493787aa2d0a497c6ad0d561a9c50287a710e226742e788a5806628ca445c5dd0bc622fa428c1230c662b723fec60d1e651e7e250816c8ed3019c781472186da24bc35386a9137e1ab44dc836304ee229219ac92f0d561a9c4de86ad13720db41b1893704ee3f3c42885cb066a3e84007808d12fe28cc0188768866b1aac35389bd0d5a26e47e788510b962acc49789370f321c840068fb10f3e2b5c19a8133003a28ca19ac6a70d5226fc1b1836d125e24dc13786ab137a1ab44dc8fcf10a2172c3cc8721001a3f4c576831512a60c647d8879f0a120bb411686a30b260dbc1ad81a70ffa222c19a866106123d943834fd3925e1aac35389bd0d5a26e47e788510b962c042c9836f06b6050c7ea8b15040e28cc00e8fd29fab1aac35389bd0d5a26e47e788510b962bb42c9836f06b6008c7e9cad703462a140c787fc9fa300b45194fcf925e24dc3cc836306da09dc35387211f9b0da411582231f93007c7e3c00f00193f160c78a849f830c1411a4fb38b962d6a7bcc6ab0d52188a512c5a506de0db405480a700ba03fa497c6a70d5a26e42fe892e928716942d0836d06d200fc7bc4941804e08a249bc6a70d5a26e435489bf114b177c452492f8d4e1aa44df8fab125b1a045ad426d9f5609b248ec065122b008c006488b8d561a9c4de86a9137e0da41b186090c1a0b5448e48378da21c5436347b986da0d8c3dc81cf001e09da3dcc5a506de0db41b1800d0f32070c02a808301fa019c139479986da0d8c13b806104dd1d7e16c8a1c8dc728a451283d314651b7633083df0e1e1ade38286ea8c570064009822a84230db41b482230452065e0088f0283231ab435486a7128a250444586a70d5a250435489451f921a9c35589431f621e6417781ad0c5624b428386ad1282120449b819100e2027404a87b90ebe0a947e286bb0d7a1afc35786b10d661b4436486e30dfa065c09b4191926e1a9c35589430d5225140c8860d122a3ec43cc82ef0d5a2504315892d0b92141c24085a50b360db41b1844f04ee0dec0dc81c307be20dc37682a304221adc36e41918d4e1aac4a18fb10f320bbc35689410c5624b42e4850709021aa44a286a30b4a166c33085dd0e1e24bc35986eb126e0f7c0c8837b089d24de3538fb10f3218ac496802b005e)) (q (ReplayFast.packedGroup 6 0xd8c1b48f730f4e0bbc28485a506de038c08087790d52281c18f854f035616843058119054205dc35786d30d8e1ac409c86f3005e12ec4ce837b07f105be35386ad06da0d6c1b18369026a3dcc3d385a506de038c0808779063a03844ff853700da1cbc0b7800d053a11e4016894310e111e635386ad0b4a0db41b780e302021de42d08a1508f201d45298720853b1a9c356836d06b60d8c1b48f730f4e16941b780e302021de42d08593133a24bc01786c9145e13e47f88a2882df1a9c356836d06b60d8c1b481351ee61e9c2d2836f01c604043bc831d01c227fc29b816f133a00bc0858a2e82f716842c984fb09f217041e3416f8b42166c1c784cc81c30c7403686a70d5a1cbc2d0859306de0db41b4836306b6147c07085870b12159c2b5856513b2204c4f981a7015602fc06780cb08ce1de448684f909fe0a74316800d094e1ff40b78f73200105be0d586a70d561ab450286a30b42166c1b783690056004c072813d09aa1af43d386090d620bbc385865c81c3147c18e806d02de05ac28f831d00da050c09a816f01c61ab4353872f0b42164c1b7836906b6059c0d3813d01c21e9c08b8119124a278c15e8191024e27cc0bd86ab0d4e16942d0859b0b2616c432584ff08ce009420b83c7001a0e3c227417b8b260d6c1b7831d00da05bc0b381a701c61ab4353872f0b4a166c20d841d089e032c0bd800c81c3038c35686a70b420dbc1b4813d147e1e9c35386ab0d5a281417785090d52281c18f854f0356038c35185a506de0db40bb86d10d5e1b1c37c81390b1600ac0708fdc863b1a9c35685a106de0da42a581350d4e1ab41ad859306de068c08f881283df1a9c356835b0b2604d41b781a31026166c09289f3094214ea0bdc6ad0d4e004c1c58395133a278c18e847e826b038c52186a70d5a038c1b1836d026a09dc45f825b157d04d60f781350d5e1bc435486a70d5a281c2a780e30d5628142d285a10b360dbc1b4817b089e0dec1c389e30c16141425d81190a9704f43d3417b82f607bc19a801101c6290c21ac0e30d5a1a9c39785a506de0db41b1807500f21de445f80fd007a09cc033800c873f16f41cf43098b4a166c1b6836300d601b414fc27304bb112c24141ef8d4e1ab4546825d03de249408b830884bb1ab435386ab140a3f4c56b41ef82f600440dc81350d5e1b7c35386ad01c61cbc0e18217117e07bc00e888b0e4210d400641ef8d521a9c3568a07063e038c2d2836f06da03f43bc8073053e293412e8a3b045a07ba21ac0e30b4a166c034844a863301a4006417b8d5a1a9c09a86af0542278c368817b06321a9c356836f06d216840a087a7022e24942d2836d01c604043bc899d125e10d40e18073117d05ee35386ad0b4a0db41b780e302021de43548a070a9e06ac2cd817b00ea1c842278387133a11fe35386ad0b4a0db41b780e302021de42d083690282286c01787a685431a9c35685a506da0dbc07181010ef21bc436886a9140e153c0d586ab140a166c3058505063a05ec25d807506f60a8218ec6ad0d4e16841b7836902320c7221ac6a70d5a16941b6836f01c604043bc85a106d22854017831d82821e9a18cc6a70d5a16941b6836f01c604043bc81350d5e1bbc36886a9140e0c7c2a781ab0b36164c18c837b070e0cd403a847f02f210d40a183fb0a7a3ff218cc6a70d5a16941b6836f01c604043bc859b148601d4150c44f0e4104d635486a70d5a281c0d580e30d5628142d285a106de0db436382a1124a3ec43d3850905de04dc09a802b023204044f18779005a00bc438899d0632070c45f83f9070e178c19a431986da0da411542a18d4e1aac3568a050d8e0a84184cfb10f4d0a8617581ab0a12045c09a40e38d521a9c3568a070d5628140388fb10f4e06b428482ef05422494184854b0b360dbc1b181870d4e1ab418e80e30e5e3e92184c6ad0d4e3ec43d3831910260a84492831d01c61cbc2cd836f06c6003402e805f0612061c3e54309822e2a440c78a6685430c7435386ad0632204c18480e30d5628147d887a705de142403886a9140e1cbc2d0859b0b260dbc1b187fd10a23eac006805d00be1c540c387cb0a9e0c7c383811913c61b5c092812313e6064427d84a1057a0a8236bc6a70d5a0d8c2cd836f063a038c397800d00be061c3e580630632204c03886d703220af455e814712e9214618e86a70d5a038c3978851001a1a9c35683191026017402f8ff690a30c243fe831d0d4e1ab418c881301c63ec43d386a9140e1cbc3558a050b42166c1b783630c16278c267800d00be061c3e58f2d028e05244ba89ff057a12840c8885113e53cb6576865515e13bb67da8ab48ffb1aac3538ee68e2b1ab435385a506de0db41b4802b045603fc438802d0ef11c1e0d68fe68dc31aac353864a8d771aac3548f2c863b005418e431988b6038c35386ad0e5e003400b80151f621e9c3548a070d5628142d0859b06d20d8c35d8318863b0db41b4800f0456003c7d8831c8d773eac22d80e31f621ab4353872f06da0da4006800f1f4208ac49746b99fde2d12359c4cd0c49152e3e5854f022e05ec41b813488b70dbc02e8fe48613038c35686a70e5e116c184800c8907222c19a445b9f620db41b48015001e088418ecfa1125d0c6626a82d513c61ff449243098d521a9c3568a070b36164c1b1835b00c2) (ReplayFast.packedGroup 6 0x1aa402489270f9e1aac504873101c20dbc2d285a106d2012c0a083f70f52097400b847d144a3e1c43b8fd11fc61df223ec03d0d561aa47dd404b8d521a9c3558a0900960bb41778877009e1ea2025c3e500561aec30486a90d4e1aac50480e10d4616842c9804b0f52142423e85cb10ee01343be82a5090a136432e862d09ee27e42a689bf070e279408c8ab10a962a922a6c1ab0a9a01d407386c30d7e1ba438287030d96162c273813689b3038424282a50d521a9c3558a090a1206ac38587110e1a1c0435e86cd01ce04e403a8119137e0e1c4f2447d8d521a9c3558a0900961ea428483e500561aec0d5860901c21a8c2d0859315662d5433081190e161c444f2870d0e020e1c37d86cd137e04dc23e854d09b213e44fc404b87ca00ac35d81ab007a182435486a70d56282407086a30096013c3be8877054a12142e58b551686152c32d870b0c421c341c386bd137e01d4073454b8d521a9c2d085930c5a137c27b89f8817712042e485070db9012601e86ab0d523f8201ec6a90d4e1cc42d685b90b761c842a586af0176187c493803d11861e6402487cf1fb61aa435386ab141203842d285a11f621ea408b8ab30b92172c4d18877007e0fe2024c6af0d521a9c398836f0b360d8c048809d030e1df400686f10a6e106a01ec6a70d5202ec30f89270b76152c35785b90d562824398836f0b4a16842cd836d06d20d8c3bc803d030e017c0068021003e0fbc11180488ef31aa435386ab141216942d0836d06d208ac1fc804990ee3f4c3d9403d8a9616ec357824b0b7216942cd87a7088a018c04f86a90d4e1f3c05d861f124e1aac50480e1007a268c2e48b01156606ec08b887700921ea205dc5bb0a961abc35486a713ca02ec3bc403d8b76152c35786a90d4e1aac50480e1007a01343bc88770c3e172c49387b383762c023d3c6a90d4e0384369c5e1137d152e2dc854b0da51abe35486a70d562824070836d06d23e847fa800f13461ea411588a4817716ec35486a70f4e008435780bb0ef91e9e35486a70d5628247d887a905de06b42dc860901c216942d083ef13461b8c24085c9003a2acc59a84b301791de62dd86a90d5616e43538a090e6203842d285a11fb60034461877907de268c2e48b0104b6094c52f806116491de639086a90d4e1cc4253859b0b260974397c06300be14f2390c5b90d521a9c3558a0901c216942d0859b099a279438485c90b96268c43b83ef07f2013c026802b0f521df401f8047054a038424286a90d4e1aac50482ef0a0a1cc41b7859b06c60974038900302321f3c38acfa5030d1c265598b35095e2d52383cb4316aa2b5c27089f88de716942c984728de31aa435386ab141203841b785a50b260db41b4835b0d5e1bbc00f801d044611bc0d3887713be20542e580af15091bbe07086a90d4e16942d0836d06d208ac1fb86df90ee3f3c4d146af8d521a9c3558a0901c20dbc2d0836d06d2009c0108223027e21dc7e887a88b0f094c580425d8d5e09741ba84830da216e435586a90b0e188236bc37500260f941ce46d389061b462d286c98b36113a35dc5b90d75162635486a71eca16244fc46c789561882357c54b04ba0dd40b786af00191ac61f280568d5f073c7bc4589824e2b722c3c395001915ae1ca844e8acf17142b2c5fd1629055611e85b6829f053c3e287bd02aa1eca0a7c14f0fea05244b7454f8bfa2bb22a5c36d06c616ec13b44bb94be2bb40b88ab284db16942cd844f072e1aea12ec36d06c60c74033826d04b911fe2f8895c84bb0c74034825c863b0c241b6835b063a0974037848308120a5421ac59b06c60dbc0c480e10d521a9c21a87cf0bbe1ed221ac36f0b4a0db407e80e10d521a9c21a85df0efa244c4ef8073016228ea21ac0e10d4e22b42f8888284bb16942cd825c863b0db41b18fab04ed0a7607086ab0d4e25dc2e5883e829f053c0a3880c83df17f4070416f86da0d8c13b4135860e08d2071c6a90d4e244c483867311b5038635686a70b360dbc1b180e301c2062c3e540e181c61a9c35685a506de0db41b4836306b604d407081011ee61de43d38435066a01d450a8133147d038607080e30b4a166c18e81ab0d521a9c3568a070a9e0c7c015816f13c607bc14e817901c61cbc2d2836f06da0d8c03a80790ef222fc07e801d04e609dc03384798022003221ac59b01c2038c2d2844a863b112c390429d853a1a9c35686a90d02281a14ec6d10d5e1c2435386ad005605bc4f18fb10f4e1aa4503854f063e07bc3558a050a120bbc14e8117124a038407186a30b4a166c1b683630cc2112c19a888b04ee070c7e9831d1f56298218ec0e301c2166c2d2844b066a0d8c1b6888b04ee004421a42a195d210b4523429d83560a720f7c6ad0d4e16842c9836f06d20d6c0a181a3102605244ff81ef0a9505be07086a70d5a166c2c9836f06b605bc0a181a31ff2204a0b7c6a70d561ab450286a9140e0c7c2a785a106de0da415040e18d521a9c3568a07063e153c3558a050b420dbc1b4831d028605bc01580e113c60a862a5850503560bbc08c829d827220dc0bb40e182de0c7435686a701c227fc29b806d026a16842cd84cd0d5a1a9c39785a10b260dbc1b4835b0026003400e8021034e13e440989f3024a152a0b7c6ad0d4e0c740a1829d02de278a14ec6a70d561ab4502836d06b6))) (q (q (ReplayFast.packedGroup 6 0x299a044c43d00c60282043c6a90d4e021c3e780710b4a0db41b7817301fe1df43558a0901c216841b481410f5202240ca837b035a268c1ef802d10ee064c53384b515490f7e0b98a19096a28a20d6c509090a0a940d785c9005e039c1ef86c30dd21bb20cac6a70d520dbc1b485a102821ea401985a50b360fc426a89a313ca00bc08c8a1a811300cc35486a70b4a168400b801507e2152c35c89a2810f012c35486a70e62021c0068099012e1aba043c6a70d52038404380890da6230a0bac6a90d4e1cc41b7859b06c61c520b9c04b0d521a9c3558a090e6203841b785a50b42166c1b1802b090217242e589a310ee0a8c1f7804f009a011c3d4877d035a0bbc284848502e6039c80186c10d861afc38086e90e0a1b9438186cb026e05d438a819380661aa4353836906c61f3c08c811713ca249c1c382d5038602a20bac6a90d4e164c1ad836f034e2054351859b06c628ec0c58193032a1f3c1a881750b1505ce35386a901c21aac50484810b9621dc330821702e50c26184800c8cc301c407086a70d521aac50484810b92268c2e58877009e1ea41b683690446139432dc0330d521a9c3558a090ffa3bb2272c0330d521a9c1b7859b06d20d8c0c582d50f9e045c49344818b4a168424083ef002613922c4cab305aa0b2449342a381c21aa435382a3054a21dc026877c896b1aa435385a50b26117425a43cf80661aa435385a10b360dec25b83ce82e716942c9836d06b605ca2a5c0330d521a9c3558a090b42166c1b4836305aa1354493860f13c9120635486a7134600ac019836f0b260d6c0d388151f621ea45ad8a8515ae065424044e58d521a9c2c9835b06de069c40a804b0e6216945428b4315ae063c576800d00da139225ac47513bd12060d486a90d4e1aac504850701c2172424080330d4616842cd859305de04944fc84ff0c5a197c385870f0e221c3438287010df61bac366858b07be04e425a837b079f13544f2404b8b260d6c025801f004216941b6817388ea0a5c0b9404b8d521a9c02589a306de16942d0859306da0da41ad80ff0efa0f3c013813f034e1ea440a802f143202b414b8912879f038435486a70d56282402589a30b9216942c98a8516860f3c272cb4d08de115c4ef41738d521a9c4ef817301c10f3e35386a90b4a0db41b780ff0efa03843558a090096268c2e480010e622a1451986ef0dc6037c2de839d087a297a025c3cf0d521a9c02589de88fb0dbc2d2836d1e55012e00080070d521a9c07086ab0b42164c1b6835b0be2244c14b895303ee007c01387a9128a3d9c02543cf8b4a164c1d98474817b069c0ca8814809713fc2c4403d810a0032019c6a90d4e1aac504873101c20dbc2d0859b06d20d8c01981870316017c01e804b02821ea405e89a30b9228cc017877d0116003205ec6a90d4e0dbc01e83630b3600cc0c5818700be1cc405dcfa10019012e01e83630b360dbc019818b030e017c35486a70e623f1a01ec3630b360dbc019818b030e017c01e86090d521a9c3558a0901c21a8c2c9835b1f621ea40d682ef009600ac010801d034e20541e789a30902172405d8ab315ae0dec09281231ef202f42a589f9128a12cc4f282bd0f3d0f3e02580210d521a9c3558a0901c216942d0859307de00fc35d887709f2172c383404b8d4e1aa47d887a90d562824070836f0b4a16841b683cf1346250c1fb8877004a3f4407f877c80671aa435386ab141203841b785a506da00cc7d887a900960f3c23e89a30202250c3be84d99fa221da025c6a90d4e1aac50480331f621ea417780070f9e182407086a306de164c1ad802b004200740d388150096268c2e480bb15662b5c542837b023204940c7854b13ca27e457684a102cd012e2d285a100960fba23ec6a70d5200cc7d887a90002001c1b785a50b420db402483cf13460fdc23e802501fe02821e7c6a70d523ec43d4804906f61aac50482ef0c12038435185c901762acc098c13315ad012635486a706de16942d0836d07f23df44d1877d0dc6009407f40338d4e1aa402489270d56282439880e106de16942d0836d06d21364098814107f21ea44d18f7d0b921b8c3be8a3304ba03fc019805d10ee08ac0e4800c8263136435386a90f9e06ac30486ab14121cc407086a30b4a16841b4835b0056196c1778509026217242e589a310ee0fbc023804d04ba1df403882a5090a039c36086bf0e021c1438886cb0cba04dc316800d08b62054092812313f2251476f82e703da3cca0b9c5f1122504c635486a70d56282432d850905de00ac3e781ab0c121cc435186610e221c0436681370262003c00686a90d4e116c02f805d102a3f14576413182621aa435386ab1412196c28482ef00561f3c0d586090d46198438887010d9a04dc385870d0df6136459a8ab30e6216942d0859304ba12ec52f83ef168605cc4d183cf0b1602f42728065042227e477384fe82631aa4353865b09b22cd409885a50b361af452f8433089e26fa35ec6a90d4e1cc40078051001a020c04286af8f4e230a32dc6a90d4e15361b785a106d215322a5c6a90d4e16842cd84cd0e12279226cc6a70d5218243558a0901c21a8c1b785a106d20dec26c89a30a9600ac05d82ef0a9b04f43d4454b81c21aa435386ab14121724398836f0b4a16841b68369028228cc3d4802f0efa1b6c08044d98d4e) (ReplayFast.packedGroup 6 0x16ac2d2859b0b262c84225842d073a0a9418e83b108d90c7619a86ad0d520bbc4d342a5854a2c92177c5ed113e177c4d440838b4a164c1b6835b00c601745908a7308e60a5422c8083053f17f4592408388b61ab435488f31006275c056876d010a020c4d385e3115106be14f805d14e6018c5908b2516361ab435385a50b42164c1b6835b08e60a5422c81af163a0fbc1e982a391ba26242f78982835f0db402e835b052a0da41b185c50b822c1c0d78b28853f2c6c2d2859b06da0d8c527829f1642111c214833504e60a8c17743098d222ca2177cb2516361ab435485a50b422c741f783d312fa22642ef8978854b1ab419a836d06b617f422a85f3163a239c2e28290853f2c9435586a706de16942cd836d06d20d8c1ad806900da03f45398189054a0a7c14a845d163a17142e08b0716523d643488911063a195459342a586c60db4034840904e6120c2d2859308ea0a8e34885c116510a7e5718a7306de3e5c5928b1b0b4a16841b6835b052a051c58485c5163a0fbc1e981e58fbe1d820a3c36f1f2e0d8c1ad8f590fc21edc18b814711a106be35385a50b26018c02e8b2108e629cc7ac845900b71a4447c405980b6000402c41ad865e04720cac8cb1e4a23fa0c9c1e50bee172c31c418b86f205b4254857f034d05ce1f9859f07e90506199868e827f121c7c64139891e154c2d44137892a03f208ec1b30315046e11c8f8e82330ac413940878b1a164422540498a1a15ec24485a8807b018c20b40338a2204f2016c6a70d521534024802d023200740438067007a00cc35486a70e622ad400680110a95012601e80330d521a9c1b785a10b360d8c26a80490316047208cc6a70d5216941b6836f009204043be803d0b420da409f8f7d0f51039613b8242810f00f401686a90d4e16942d08087003a00941f886e31345021e0728087005a017408c4049810e00b402e86a90d4e1cc478183690d4e1aa42d0803d06de05043d48087005a017439880490019021e01e800f002a021a08cc6a90d4e1cc4006411784fa2c52072c36d06c60394139848281cb169401e86c8809f16942cd836d06c60a7a025cacb026628a201ec6a90d4e1aac504873101c216942d0803d009e012c2e485cb134621dc7dc83f680971a9c35480e5009e00f401687310b4a16840258019073e003400e83f681cb013c01686a90d4e1cc4072804b15660064006801d1f62046c51940e5809e00f435486a70d56282439880e10b4a16842e485cb134621dc1fb838f007e0032027c03d005a02ac35486a70d562824070836f0b4a16842cd836300ba01940c487cf035604dc2e485cb134621dc1fb804d00560a8c027877d0f521214177850901ca1afc38286cb0272046408b84e513ca249c1c381c3090504de35486a70b3600b402e836306de04da073c44b073500f601686a90d4e1aac504873101c20dbc2cd8363004a00f44d185c901ce3cd4006813780ca062425d87ce81cf004c00c80e682630a2c124411d93ca04643e7403d87ca0da435386a90d562824070811d0b9621dc016802501ce0064398836f0b42166c1b18f35001a01940c487cf0282064c3d48119022e279401e8926823b0f9451986a90d4e0dbc2d083691566050408dc1310f51039e35486a70d562824070836d06d208ac43b85cb009502f6030800c810f00cc35486a706de16842cd836906c60b540a0854b09aa249c3d480e7156900b605e802d010e00cc35486a70d56282407085a10b360db41b4836305aa012c49385cb10ee08ac11183e5009e196c26a87a901cf046c4f240bd805a1aa435386ab141203844d185c9009700cc5ad8b010d521a9c1b483630b1100f61c38f87090500b6043804b00661aa435386ab14121cc4070836f0b4a0db4016877d01fe03f400880bd134617245ad81950b7a00f41ce40bd80661aa435386ab141203841f2804d032a3ecc43b402d810e00cc35486a70d562824070836f0b42166c1b1802d017a062c3e780e707ca13540ca89e516b62ad4530811d0b9601cc49388770386230a073c6a90d4e0d8c2cd836f005a004405e818b0f9e038402586ab14121cc44d185c9061212ea05ec02b01c2121415281af010e0e8c35486a70d56282403880e70d861afc37487050e061bb436580bd1346172428383dc817b00ac04380330d521a9c3558a0901c21a8c1b785a10b36164c1ad83e509aa27942828173032a2a1c5ad8b370b9612cc43b858b009e1ea417780bd026d065635486a70d56282401985a10b3613544f2817309620f3c5988b350caa2ce40bac5c11e2d05ce55a8aa11dda12b42e08f17156100b635486a706de16841b481410f5205cc00a8175143600b443b819380661aa435386ab14120db41b48eed0ffa08a20bac6a90d4e01c40ca89a306de0da42d081410f52037402580330d562824070859b02ea1f3c08c89e509aa064c26c41958d4e1aa41b783690b4205043d480330d562824070802f035a28d41e78a1a82e71a9c354836f06d216840a087a9037200cc070859b06c6062c0ca87cf0232045c4f2892709aa05cc0398075118626fc0e183870dbd05ce1bd86a90d4e1aac50480e106d20d6c50a81ad005a268c43b83871eea120a043c5a502e616841fb80870d4e1aa42d2836d06de05cc07f877d0d56282407089a30b922a1451980df14bd065651f8a1b01be)) (q (ReplayFast.packedGroup 6 0xa72206c59b0b2614f41b1835b062e1ab41b6847f0b8a170414880e30d222d7457885fd060e103223fc237060e2b9c22a854f0bf1104634880e2829f053c5908ae30a5208fe26c8402829f0d8c1ad8317029e166c2c9853d15d20c1c13e84d916220314150414f8b36164c29e836306b60c5c35685a5029e08fc13e84d9054211b4062856715c21036294896a85431aa4353895712ba19bc4ad423f8d5a08bc183827d15c21714062854f15ce1154454414f86c60db4125826f046a1ab435586a9060e09f47d58ae115de170c3408f2d0a9e280a061c2e70589020e2138ae4809f0db406180ab06b608fc14a804f01061ab42d2859b029e017c0368a590de609fc150844b11d6095c36142a1847e053c1b6805f09c9053e1b680c301560d6c11f829501061ab435485a50b260d8c18b854d08fe053c23a84090822171424182a104fe1424061823f0106164c2d280ab0a9a11fc0a784750b8a0db41ad8295081210441b1831709060a8413f84b4829f0d8c03180ab06da0d6c18b82950d5a1aa4366840d04fe12ec07186c3029e2342366c36f01560db42d280fd06b63e5c14a86ad0d52120c13f86c30d921b2e47985df11ed1b262f68757015e1f92361c87f0bda21f223fc363047e0d6c18b836d018602ac14a804f01061bcc23f454d818602ac11f836d06c61b0c2a686f28d871b0c1b1823f06b60c5c06180ab06da0a5435486c901c612ec47b867111a112ee07186ad097617b448146c9847e030c13f80828d8708fc2cd859306da0d8c29e854d80c609ca284c8d50bbe236225ac6750d5a1aa448185df12090a86150827b110221ea150c6a9096a2b82027c0c3015608fc04186a90d4e0db41ad82a1052a013c361827f031323e447b866f11e1013e06180ab06da062402f835b047e0fec14a82a101061aa40b18509009e1b0c364854d029f08bc0a746c98d5a22a42f7887c8d87116406145098312017c28446c184fe08ca0c4c0c3047e0a840c480828d7f147c35ec4590805162613f823683130db4055835b052a0d8c18b818908b2153613f88d083131aa4353827f08b223e40a7c67111ed03162d285930b8a11b2061c54d00d201742d2859b047e0d8c03280c305422ba41b78189018a1a9c2c9835b062e14f40a7846d0d2217045a9454d81860a8411f80830d520db41b1835b14fe018c0368409082228ec5368273062e120c12b84b5860e152c1efc66f11290a8611f808307f61bcc02e8065018e14241fd859b06c6013c2d2844b0d5a1aa42c9835b062e14f425a83df0a9a0a844a785df12a10a861fd85290541153635686a90b110f7e25a85a507f6166c22586a9045e0f7c33888e8896b0fec2cd85930a7a1aa425a82a10a52152a25ac3fb0b36164c29e85a5089619821efc3fb060e0a82061c3df0a9a01a40328ae90b360d8c1b7805d031208fc04186a70b260db41ad83170a7a11fc14880c3096911fe57483070b36164c29e86a908fe1a445a985c3162209f435cc8d30cde236223fc6a701c211fc071454d87be08fc041836d06b60a5453f806300da28ec2a6825714da1a9c1b1835b062e0c1c43c88970be6223a2a6c36300c608fc1b6827289030f4c1c043df8a9a0f7c24046af885a295232dc21703b50f7e2cd836300ba01942d283fb089608fc041859306b60c5c29e86af066a1ae41ef85f30cb50f7e35485a507f6166c22583de8d730cd435689b10bda2692357c3fb0b36164c29e86ad0d4e0a84183852912ae25ac2f6896e8cb70fec2cd8363009e169422586a90b260d6c18b853d0cb61984357866f0cea2542357c6ad0d5226c42ef89b28cc3223433a88a08cb70fec2cd85930a7a1ab4354823305420c1c294858992d6177c4b6454b912219c445b4481847e020c2a6836d07f60d6c14a848100be29b42cd859306c6152a240c3fb0b4a166c240844b147609f412b842d10f51536284805d00be29b41fd823f0106166c2c9836306b6152e18b853d090a0c1c29489568a1308fc1b684e586c609ca25dc4bb09b317cc2f880e089771ab407185ed0cea2352240c5a50b36112c2c98a3b14fe29c42e2842d08e629ec22a831c87e716942cd844b0b2614f435686a9147629fc5368529085a051a11fc06f0b3601ac2c9853d06de019c7cb836300c206241b685a501fa1a9c1ad847307e62ba453f8481047e0a5c25ac14f0b8612ce3488b5289031ab4353848109662c4414087570ea617b43ac44b38d4e17142e18b3d16a61174348877089031ab43538481015e02c43f285ed0fd10fce037859b00d6164c29e806707e61164242c6a706da0d6c53684550a5229ec2e285c1052e2a2434880e10be2241a1f9c06f0b26019c2d2847300de166c03585930a7a0fca240c45b015a1edc0a488f088b71ab43538807100617bc3f043f380c201bc03583cf0a52148c57583f30d762bbc1fa84358d0200b21fac6a90cea19bc7ae895b047e23da1f9c529148e1aa42d2859b088e2b9421483df866a19bc4d443cf8d5a1aa435389cd13a2274c2f7867111e208fc4ab42a58d762c8c0838a9c835f17244e74147936626c42ef88a081070db4041836304e606bc001836f0b360da41ad82a500d201b4539829515c606241e784350d222ca42e185c1160e2c7422e8146879f01a400185b30b5616942c9840908ea0ec41ce42a586da0d8c1398a4f0b66) (q (ReplayFast.packedGroup 6 0x78e35686a903c617bc437866f10cd064e06285a10b260a740c985c50b861b7416b81f309fe1f2c3be84bb0e2a20ea41fcb5909c22b7241dcb4316ba2b5c41bc69109d218f241ac8611e8e263a3bec5930b4213fc5428a8914f629ac34884e90f351b760c985c30b8a0a7406286dd09761df40f887f50f9620b438ac715029e1a445ac8add09c22d1a0a7c6ab0d4e03847e9814f0b9a268238ac79b0d221c52416cad7102b042c5aa47f58b42164c27f477d8b66013c011800d0582170c2e285ab0d561aa42d0859b0b260db41b4836303f613fc0e487cb0e0f08ac00984cd0c420b5236ec1930b86171414e80c5009e16cc2d886a70b4a16842c9836d06b60a54544847514f61a4420e8537150213dc26f819509b2272a0c9c29d018a0db41ad82910dba170436d8a8514e22a24383827d0d220b5c0c946db8b82013c2d985b108ce009436d841c8e0f170435586a7150a29c4544827d0d2206540708911076a172447246dd86da0d6c148829d018a013c2d986dd0e0e08443fa82d70c8e1f2c3be8815105207ac58648298f7a20960f588219582138458947bd8d5a1aac3de48158d5a1a9c5a18ad716aa138448088fd0bda20823becee304fa1df23fac4bb0b66013c108836d06b60a442d886ad0d561a9c2d085930c9a135c27c8537083a114440a881b1042208c3fa89089047172c2e688e090430eb45a1481b8d521a9c41588290cde208a40ac36d06d20d8c1ad827d1582040c54b4813921220943fac5cf11bd1c1e02785b30b6216942c98475083a14dc540810b14d51b761ad836905ce0db41ad8291053a03142d0859309fe1b740ca8add0e0e1f2e2d9853709511b762c985a109fe16cc35386dd1fe6136413e869115821ecc27489cb080a12a40858ee28f371aac35380e113ee172c432429d86c60d6c18b87cb0f36170c3fa830710261a4414e81f30589204e2e183070d5a1aac5448813058a07e40f988d711aa172c40d48138b8a1ab435582c503e60a742f789711076173c25d89488feb1bac57847bd91fe20842e588fc8f371f2c1b1835b062e013c2d986ad0d560db41b48291058a0b5c40987f50f961ef41b1835b062e0b1416b88130b260dbc0d186470d5a16841b4827d03de2b042f789630fe6049409e879a90270c1c7788ae08feb235c46a85cb0b92206c4678479844608a401f84788fcb136435686a712b217bc4ae47cf809e0dbc2c9835b08ce00940d180da8f970d8c1ad83170d4e16842c987cb0b8a170c5768b5d16861a4418384ff15ae13a44b447cb95da045c3e2c307046d1ef61ad87b786c60c5c1b480c28f67038401687a98bba0cd23d3c6ad0d4e23443cfc8db0bda23523bec10b1581010602081008e2b2b74383c10b16b11bb635686ab0dda3d2449485cb12551bc616c8ad68ddb1ab43558833106a172441640c5818a29cc37685c3053d1bb6590804f0b661ab435585a50b260db41ad8291053e17045928b1d08da115410884bb0dda1c1214fcb290d220a7c0704197927220c42e5893a818b031453f81970b861b965a686eb16a5065e02785b30d5a1aac1b6835b05222c4413e86e50b822d3410884bb032e207441285c9104d1b96588827d06da0d6c148804f0b661aac3538b530d22038448886e51699038e2d0859306d20d6c27f82e70329031602785b30b4a164c1b6835b018a170c2e0829108da038c383821109761d5c7f687150d5a1aa437885ed0ef32354338890a8eaf1aa4353875391f223dc384c66f08051c1e2e185c101c6013c2d986ad0d56045c10884bb09b21bb637685ef10aa27542e789828ddf215442b85c91085053e35586a71fa621d2071c36d06b60a443568a8514e229ec7ac84550bfa23ca062c14f0da6038c06286ef0e0e1c240fc8721858a1c5618282368e171a442fd4709818a171435385a10b2613fc0ca81f309761a4447c86f11fd9065635586a703291c1e37785c516ba3cdc7c547058d5a1aac47a88f30b922372377c5c50d561a9c2d0859309fe1bbc25d84d90d22277407089cb131217247db470189d22b5a37dc6a910c63d1c4c846f19fa624da377c5c5009e09e42c985a109fe008c06d85b30d5a2d7479b84bb0dde05842548b590bfa148c4e646ef9eba1ab416281f30dda17bc33889588ddb1aac3538fd313b910464e585ef1389038e0a780e30da506560ca84110c6218bc46444118d4e1aac0ca81910c662402071c36d06b60a4437680e308220db41ad8291009e16cc35586a70d22038448886e58b960844415441195ba040c55c40e38b8e009402785b316ba1a4410886e501c60c1420846ed822e1b74375c69103dd1b9628f86db0dbf114420146dd84fa2c6236dc04f01b6058425946d395121a4407086cd8bfa2a1235cc4ff095119d65af8b590d762ce22a6c9eb0ce227b20cbcb4d009e16cc78f820b032e28b2284c6ad0d561aa42f185e109cb280c43785cf133512ee02785b30b4a16841f78f4507ed10462088234896b19d4339802c89670da41ad80c28823092c2d5825704a6297c580840d802a076a0a7c59b0b260db41b1835b062e14f40a7840d16422b8c29484b30b8a17041488411165112ce59086a90d4e16942c98b1d08da115423fc2a113a619c44e8440d8b36164c29e836306b60c5c354840d15d20c1c5a6847f0d72038a23fc36d06b60a440f885c30966) (ReplayFast.packedGroup 6 0x2a2458c821108ce1f3c17385b3009e009400685c116ba16ac356836f0b260d6c16282391ea217f40d18add10661f54069812300821e3a2b3c04b0d2217041b4835b05ce03840c8856705b217f456b44858b8212ca1e0c5c10b36164c259853a8327012c2e080c5009e16cc1b4835b0966064c25483c1001a0b9c1608485009616cc25483b50b820da41ad82e70b62013c1dd841d0db62d745788b530a52206a36dc6910322053c3788b14890b0db41b481c90445064e062804b0b8212cc02786ab0d4e064c26e83b108ce2a145448a8114da1a4429380e1140217244cc4193818a012c2e084b303261a4402785b30df6121410886db0c8e2d52242c6a70b4a164c2398a7f090a274a36dc691009e16cc10886470db51bee37d8fc315d51bee293852315d1191e35586a701c228042e5886a89c7164c2d084fb0d4e2b8458c8ac109c62c4a0f1c6ad0d5203844fe867112d5052635686a901c219bc4eb404b818a1fd402583150df603143fa85c700960c5416282d7009e16c41248279029207ac58a4149862a0b1432384bb0b66013c10885b104921aa42d28593029e218c42186710bda052423680cf112205b20a4c8590b9a261a025c0c50fea171c02785b30b561aac3548149042212ec4128b0d168606bc025851f0df60c140f184a10c42033237dc4bb0b66013c108889f1685078e28f83051dd203364618b4480972d0c25d804f0b6616c4356836f0b420da425484a709ba106c32381e30df6033400683950ad604f455285fd001e012c371879c8df71aac37d41af829e2b9c35585a50b36164c29e846d167a14a443385ed035e260242ec60b10b9209606287f50292171c2d586ab0d520dbc2cd859306b6209428f853d119e135c32384a1058a068c310830511961aac2d586a90c4212ec2d9804f0422232435585ab0d521884182886104f208e446183ab03ce0f4c78e8b3711a300640ed48cf8d561a9c1b7859306b6193416b81a311222c54447851f009e16c412483051dd2232e5ad88c38d0219ea448c4bb0b66013c108889111863ba4464cb170bfa1a0427248c3897616cc0278211113f17f44214891897616cc02782110d4e1aac32682d7111e1a9c355864d05ae013c2d882491dd207ac02785b1048a053c26c85ef09ca227c20288910545227e44f8681166e22961e983a8913f16cc2d58f57073921861d683ab08a22242412c1490b6612a426b8825009e0a7426e41e3829e078c3764825829216cc25484d70976013c10883ad1fda053c2f688670cde13920a4c04f0b66166c2c9853b02922d0c59f8ae70a4e084425d881b8bfa219a0a4c5930b3614ec2e385a10b2613e40a446ff8bfa273237dc81b1046204a0a4c4bb0b66013c10885b10d561a9c32682d70df6106c0a482490a9a09e441241498d4e1aac32682d7057a3ba44308821111e0d6c2c9836f0346013c2d88363048a07ac37f86ab0d4e052445285ef005a053c500889f1245229635686ab0d5227f4433892113f6227e3068b5a829305240a78aed0a4e2d520a4c6ad0d5217bc33784e510221f240a48aec90c31a9c355864d05ae20a413c81eb162a20d62fe883490531ab4353886115da2d5429388fb13da17bc4f346fb86b6164c1b781a30df62084414888f84f207aa414c5a50b2611b444882a31fda136441442a38d5a1a9c15146fb8b4a164c236888f112a3fb437d814f1e8e19bc42f48958d521a9c4e489cb0cde270a448c04f0b6616c42d5824501b6035c000801d1f7e0e74371488f8d521a9c4c9898d0cde26422a6c6a90d4e153425a89690cde259a271c6910a4e138c4f644b3862a12ca446c6910a4e19f243dc6ad0d4e2d4c5ac84550a4621ea0c9c19315e121fe348887e8ad716942cd856a91171a4433e487f9ea62bc2241cb530d22120a43cc52908051fd6062804f0b6216942c9836d06b629c453d87f5052e11d45428249062a29b443f851f10f20c1454286ad0d561a9c32682d703d607a433e84d90bde0ea42e789d490ff013c2d985b10d5a1a9c20e8a7f08aa14a443dcefb11e121e626b804f0b62031412483050d5a1aac28f83ad075619f426c85ed1212173c0f347f594f61a9c2d2859306da0d6c54487f510f22a0426f829708ea1a4420884d91201153635486a70a9a258243cc7f51512031402785b30b620db41ad84a90a3e0a5c12488778d220c1433e40419fea0dbc2d2836d0081219e35686ab132a27ec2e7886690271ab4355881290c7013c2d986ab042212ec41c88430b9a172c4a54857907e218c5a3483f90ae20fa43ac04f0b6616c428f8523083a29fa208c6ad0d4e10444774871926218c44e348658b8a1c1c0f9886110ae218e59f84e3159521860a787bd0bde20d242bc4df09d22b4a41ac6ad10691c1e2d9804f001a16ac35586a90b42166c1b6836906c60b040fd81c90e0d1b7626686208db704345764193821a2d62062c36d06b603140c98a730dba171414886db0f9d1b7635586a706da0da41b1835b163a0a7c2e18b2505222c1c36e864d05ae2b1442b8b2309c2013c2d986ad09760844414814f0bde20d242bc04f0b660d8c1ad87cb0976084418b814f108621462f781ea9087053c35686ab09ca19c441c89710b9e2522272c6ad0d561aa427246dd809e16cc2d885a10b260d8c1ad84d70c8e0b1418b84f90a6e107414ec4510759))))) (q (q (q (ReplayFast.packedGroup 6 0x1c542e785cb13051c5635686ab13aa17344c240c5829e16842c9836906b613fc17380c51069038e02580410156013c2d985b10d5a1aac353836f048a038c38a85c116322d7414087f50762207c22c8b5308321f2c41e8f970d92208a41dc04103261c245a647158b621c540278249062a11f2419c45d075111f62c985a5008202ac23a836f1f2e11f43fa881315da206c22d447d8b26169402080ab08ea0dbc7cb804f0b6616841f783f70026003423e87e9103e1f84576881b831e2b5a3f4c36f008202ac7cb86ad0d4e11743648ae71596063c3f44189841607a2071c18901c620ac316881a905706541da86da904b064c3e5c53708391ef646386ab0d4e23e431888f481c7062431680e28e2b164c2d28041015611d402785b104920dbc18a8f970f961c5441243bf8b4a166c132844e831318b402081890f961ef41df482595c2116c0c78ac08f7b0ec43de47cb8502010211dc4ff0f95062631685c6818b18d4376404b808202ac1b6835b018a17142e082970312135c11d86f100960814412819503ce2c62412c0c50b82171440dc36906b60b9a025c81b008203142e2823b0de202ac1ad836d052e170402785b30b6216942cd882510562d743fa83b9103e11645a98419001a3e84025481f8d5a1aac40f88f50b9623ca415c041018a171411d86f10312135c055835b06da0a5c0ca82d71e75209e35686ab0c5e17b448448258d561a9c58a8b190d22208e07089110b9620aa40dc041018a171411d86f10312135c055835b06da0a5c2e083b10fea208c58a423b808202ac06285c506b60db414b804f0b6616c41b482450476088c11481c507750efe35586a709b20a0458a8b190d2203844ee85cb10b508ee11d804f0b62010405580c50b8a0d6c1b68297049217042cd8593062a14ec26e83bf0502206c22c8b4d16a61a4437d8646877f2c5458c8b131622148c34886468477013c2d88041015603142e2835b06da0a5c12482450b6616ac1b483b1077e209411181c3038a08ea412c041015603142e2835b06da0a5c0c484d70b821ef414087f510472d7478a81948f7b2c5458c8691029d062606285c506da013c2d98369090a010406285c503121bc42e085a10b2613ec383c041015617141ad836d052e170435389010f7a0f063488b5c8313010405580c50b8a0d6c1b68297009e16cc2d885ab06d209141248189044608a40e181c5004208ea0c4c18908a2013c2d88041015603142e2835b06da0a5c2d98707076a136422c87f5169a107406285c507811c1e0c48041015603142e2835b06da0a5c35686a709b21c1a0c4c04f018a17141b685b306d20624242c223045200441ddc0210019062602080ab018a17141ad836d052e17042d08593031213ec2084189808202ac2e2835b06da0a5c2e086a707620eec41a8b1516ba0a043488900818b03142e1885706da03141ad80410156062414a85a10b26170c27b85a508ea104424281f309b211740ca8b46890b164c2d885b30b4a010405580c508ea013c2d085c309ee0db41ad8189052a10440c98419102620d41fb84851043007c00647598eb202bc3f4481388ba2d0a37fc871139512162d285a107160fba0c4c0c5009e16c424285a10b2603142e184f70b4a01040558475009e1ab42cd83150a7613740c9881d031208e440987d50df61bfa0c4c6a90d4e062240ec5930b3614ec35686a70df63bea3fac6ab0fe91bbe35686ab0ddd138e2718b28832f1ab435581968acf159c58c48138d5a1aa44e289c90bbe229a3eacb4316ba137c5aa47cf8d561f3a062c5a10b2613e4062471588ba2c32062c041018a1f5437880ab06b60db414b85930b4a11d435586a70c9a0b5c38a81eb10422c323eac5930b4213e402085930b4a02ac23a804f0b3616c41ad836d052e092418a853b09ba064c3ea8813103a0a04586481d8502208240dc5930b3614ec409c6fb11e11f562c985a5015611d40c98410818b010405585a50b260db41ad80c5168e2c643ea828f08ea11743548041165209ec47b86a711f219c47aa47f59026208c41385c910391f560628b47008202ac02785b10b4a166c2c9836d06b611d414b8249062a14ec26e887a8f9f219c3cec8690b9221123c7c6a90d4e166c2c989cb13922254338853b062a2552062c5a10b2613dc02080ab06da0d6c062828f0de2065416b878f1e76159a365c6ad0d521b2a3c7c5930b4a010405584750e2b1ab435388ef0e0f23f42f689008de30a0413f8b088acf2c3426f8b1289c72c8c26f8b1c89770db41b1826e818b16842c984f7008202ac02785b106da0d6c14b8249062a03120c9c45908ba2cf2062c5930b3614ec055835b06da0a5c1b482e709c60a040ca40418082170c36981930082170c2e280c5009e16cc2d885ab0d561aa41b785a10b260db41b1835b0516008c25d82450492003418a8567057a13fc0d18623094a0344797808d04ed159e2d98369058207ec3dc8f9a83270104062804f0b62166c2c981930a760c54242c24903f20b120c9c0410b8617142d0859309ee1a9c2d2819314f611d45448a8110ea1a4426f89ec832701042e185c50b42164c27b80c50516008c38384bb03e6064c38a8b5c83271c1c16b85c30b8a16842c984f710ca20ea020c5670081012e1c5844e8083064c2cd8593018a012c242853d0b82013c2d9836906b6) (ReplayFast.packedGroup 6 0x6be061806f032a16bc26e84a908a212ca066c1e106d20d6c3fc8593018601bc2cd853b09ba114442b83ac81871aac0ca803f0d4e030c1dc864b05ae19242d681e10b42164c27c80cd058607c40f7806b111e0922066c5a1032a1aac353803f01860ee4324859309f22cf45a185af03c2166c1b68369060a0c5429e8ae7094e14a402d81af04463eac06640c38d561a9c01f86cb01850a8624283ac818707841b4835b0542030a0f7c5a50b2611b40ca85af0b3614f40f784a71fda016c25d42a18b2606542d781e10b360c5429e82a1094e12a402d84d7075a064c7f6845516a629fc34880670422053a150c1e1032a16bc2cd85930a7a1bec15081931fda11545a98a7f0d22019c1088646854316842c984f70b4a11b43c787d50d5a1aac35389d3139e27342e585ef03cd07be15084b508fd065601f81950b421aac35386490b26192c27c83790b6e17642d2846d05ae07bc18a86d1168617f4242847d81c21ab4354847c8da31aac0ca803f0d4e1b2e32582d7090a1aac353803f0d731924259c4d7075907be2c9803f032a168435586a70c9213e41bc85b70bb2166c2c9853d0b4a11b42d086ab0d4e00fc324864b09f20784354836d06d212cc31186bb1f560af41f7822303de2bb45a68fed0a5211fa0f7c1ef0977053c2f6884289671aac01f86a70c960b5c24281f903de24b47ae448589b207aa0f7c59b0b2614f435681f91eba07bc2f7866f139911fe35486a708fd06560ca81e1096511f64ac867113ad06560ca8379007e16842cd85930b6e176423cc53d0d71104603380da832b0784259819507732d1c3758b42832b166c2c983b90bb214e42d084f70df606542a681e30bfa1f520cac3b90bb21bec2d2859308da166c29c85a109ee1aac3548305048221ec0ca82bd0c46104426f88c316ad104620884d911f50ee60f085a50b420ee41b983ef06d20d6c3fc859b0b260ddc29c86a708f22d1c34886fb0e5111e62cd859306ee14e42d2846d0b4213dc37d871f0e460e9439243b9807e16da0cac5930b3614ec2d084f70b4a11b443d819509b220721d8c00f1f490e3e01f86ab0d4e16842c98ef884db0f4c1bf41f9807e1aac3538f150c9507d627483ac83e30db41b481cb0445016e2d285a1071a0fba027c5a50b420e241f7404b8fca1e9a020c7eb015e1d6a01fc05b008202ac02785b30b6216942c9836d06d200fc2e285c303ea07c40f9884508ea003416081c90456004c007804b0da210640c982a302de09fc3de838e82df2c7459283d31635012e1b4805b0b66013c01f81f5001a07cc16081c906da08ac00781f10b6205bc122403f80b6013c2d9836d06d2121402580410156013c2d985b10b4a164c23a803f03f2064c3e5826c83f3010401f86f10b261694055847506b60db414b804b00b6013c2d985b106d207e43e583b108f21c120fcc041007e1bc42c985a5015611d41ad836d052e07e4365887c83f30d8c01f835b062e0b0c02d81c3097500fe027804101560d6c1b682970b6209142d985930b4a11d401f8193083220f40fc8249062a1fa201fc1f9008202ac02785b106b60db414b82450b26169423a804101560d6c1b6829700b6013c2d985ab06d2088c1148f2103860714462800d16b600fc38241f989b20dbc02080ab009e16c41ad836d052e092418a8f97048a164c2d2847500b616cc35686ab06d2088c1148265038a03f400681f9007e0ee41408b1487730ee405687610b921db21dcc8030b921fda1dac807015a1dc20fcc805015a1dba071c6ab0d4e038c791819081c718bc31a893480b707e4422836d01c60d6c02080ab052a17142c985a508ea170c35383b50fea204c02d8b5c876b038c02083b504fe2c921dac1f9108a17142c985a5008202ac23a823b89b21bba0fcc1f901c60db41ad804101560a3c11d85c10de22c545ae8f15105508ee0fc80e300960104055804f0b6616c42d2859308ea08ec3e583b18b26169402080ab08ea1a9c1b6835b051e1bc40c988f90d5220ec47b438f8eae2d4a136c041071e0d8c1ad831704da0c1c22e8ae6871f117458e426d8de20db41ad80ab051e1ab4353879e83f307e41b6835b01c60104055828f0096013c2d985b10b42166c23e85c10de21fd41dc83b1076a003440f84a51f420e3c22c8b53083209b426a447d80960db41ad80e3008202ac147804f0b6616c42d28593047611d43788825103d08ee1b6835b01c60104055828f0de211f20fcc62d06da0d6c071804101560a3c025804f0b6616842cd81f90de2171c3fa881f07720ed40068707094a3e841c784d5104e09720fcc36d06b6038c02080ab051e1bcc0fc83b10de21fd20fcc04b0c5a16842c9823b06b61edc071c0e30b8a164c2d28041015611d42e1884503f22d745a3845d0ddd07e607185c5008207e440986910e8a09e42fd47458082171440985930b4a02ac23a804f0b621a9c1b78249062a3e5c576881b100d07e607188450b8a164c2e185a1029e1d140fc86ed0c6a13fc41a474586de010405585b10b66013c02580e30b8a164c2d284750dde064c3e58f9708321ab412287f5107a02c4059874d0e9217343a248458b8a013c2d985a50b420fbc1fb8823803e3d2a071c04101560db41ad829701c51fb62e588488ebb1fb4057875c8ff30c5406147638caa18ea38ac7f9015e1d8a377c6ad0dde)) (q (ReplayFast.packedGroup 6 0x135c1d548f1894e23be255838491d735240818db091c3040c69e48dd9966040c64e48db994e040c64848d99b72040c6a848d78a1a129246ac2d908ed234e26084a6919f131425248cb8a3e038a464c0eb013d23160858d90913f0f341e34895821a37fa448c45507fd21f60868e0090f7042c6524875821636aa438c10b195921ae2fe85d490cb042c6e9486382ce06cc0bf85a890c3004c1f28f8890b70f841e34849840e06f2422c455074d20f612986f090770094655483585b207aa415c27b03d520a625583a0904f109c1ff48258216369240fc20b03cd20761e684ab1f11206e10381e690270c14403c2d7058920161c2849b0801200e13d82328ff30f5c1d5447987fe11441e383cd08f11fde1fc859109f51fbe1ec8bba8fd7085c0eb47e98caa185a3f2c45707fd1c0e2de87028fab124407f47cb8216367a3dec21303fd1ede22183a08f4f0d1c0d3479f885a1e6e06f807e8f1f094c3c2478987aa0eaa3c2c20f03791df601381ff0ee308140de476f89ae11441e5476d8216378a3b0c10d1c091bc611a81c1060a1bc23adc20503fd1d36101827904651d161e68451078d1ca602f80170e4b0dcc0064723821a1c7e0858d928e1b16f41d047078b7a00641d0470584ae10b42f547038032077a380c3ff079a107c1ce46ff87ca008402946fd885a0ffa37cc0151f491bde17882e68de30b1c16146e9858e0702373c45707591b262f986c881cf0dcc07346e186e61fba36dc7850f1105be027816e8dab01b43e544e3809e138a358c0130d611a9617c8f708cbf1a9432f4179835605e20bbc1ab02ed1976352865c8da31ba436a410f8e1a043a2c5c7030b151b3637e858a8d971be42c546c58dee162a087c6c5021d06b61b98f34833306a40cc419b8352066a04bc097035904fe2ba813e8d431aac57c41418d52050209bc1b7026d022600b8088806706d4019439f80320e7a01ec3770079046e191811a8d3f0dcc54a469d802a3d8234dc4d91eb904060db810081f706dc07d40f9836e03e207fc1b701fd061e0d98186873b0dcc1ce40fd836e03f20c2c1b30309060e0d9818288330ddc20c41a78362069a0d1c1b10345181635686048c071ab4301439b86e60e6a1d0c373074112961bc84a489470de4251439986e60e621e4c37507910f161ba83c4878f0dd41e344a786f2129a20ac377082910761bb841c827b06d409e441786ee105a20dc377083519b6355866c8cd71aac33546698d5619a2333c6ab0ccd19963558664834b06c40d2468f8d4e1a82346c6a70d3d1a2e353869c8d131a9c34d46478d521a3a2e4c6a90d19159e354868a8a9b1aa434444dd807e1b8225dc06f09b912ce0278b1c86a30d442c58f7f0dcd12a61a886e90dcd121601283ca88ff017407480a288ef08240f44471850209fc735429988ee1644238429385260d5c14c447d840a07a223cc4270701116e04d800c877311541d641af89560e0a0a4c2d50585030e2138b2c809f013c0618b0d0ffa0ee2027c0c30b4a164c02781af0bb211b4356859b0b261ff458a8b110bfa115423e8149062a14f44e6421180ce0a2c01180da8263019c09841af809e030c1b785a50b260db41ad87fd158206bc23a829714e2069c22e845b031e2b840f8c06b03df0c5412441af835e013c35586a7007e19240618b1506f216dc26b8067042207bc0f883ad075611441eb83d30832287c585801d072e00320f8c5a50b2611b458884550ddd07be2d285a107de0fdc1c88f02835f0e3c02741938806147c25980e386f212a2066c01307ed031607186ab0d4e1bfa027c193035e176403780c506f200fc2d285a10b2616dc0f7847508321f2c27f804f06f212941c986a7019a07c422e8a8914ee121434883d3132503365ae8ad70d2213a406641f18b260d6c1b781a503e21a445448af115ba2ce40c783d30fed07c635586a701c227742e4898883df00fc1458023049207fc18a81f0835f030c58a86eb1631064e06180c50b4a164c236847906f216842cd81af09fe12a429e806b03de064c23e847f0bfa1c045ae4485951213a453541938326115453f447f8d521a9c4e489550ce2272a23cc6ab0d4e16942d08b1516322c44348845501c2277432a85c9162e262435d83ee83e30dbc2c9836d06d20d6c1458023048a00340e381a30456010c06841ef807e0dbc2d2836d0516008c06a824303fe00340468043020106be1bc85a10b36164c18a8478819b1a9c07089cb08ba1b32062c0c50bb20332062c857007e031406683770b6e01bc2d0859309ee16940d7824905160b1423a81ed0f1e11743be41af80de0ddc2d2859b0b260db41b183150a76137420d8475009e0a2c0118829048a071c13b809b1fb506561458023040503362d0859309ee169423688570b36164c29c86a7112a153422a831516a61bec34889ec818b16842c984f701860db41b48b151632159c34880c50f3619541118fab162d031635586a90d4e166c2c989f513ee19c4337896513d20c5429d40c38d56065401f86a7018a0ee432582d71686030c03785af0b5a07ac0f48f3b04f208241058a7b048a2bec51481d31e050316355803f0d4e1b2c061806f032a16b40628305058a092416b888e818b03340d7851f032a16bc0f085a10b260da41ad84ff05ce1294160805b03e2187c06286db16b9031606288c316bd) (ReplayFast.packedGroup 6 0x17f4070817b0ce219bc34186850d02020c04b815d033610043108b4e83371ab42d2859b088a26c4070803f0d561a9c2558ae10c9226b43178385167105760bc819b02ba12ac1bd86bb0356135c24f84011691078e01283c68357038401f86ad0d561a9c4f3862f0c9219d40838ab88337166c2c985390d7605720bcc5a50b363e241cc8017089505762008b4e812f038435686ab0b4a166c2c989fb12e226d429e815f02c2112c22281430f8e203c03880171f120cec2b8817915c21b3c7d889ef0e2e1e940928198810705ec34085fd01c219c41e686ad0d56107c2f1808312e222ec04b8f570739025e35586ad0e5600fc1b683630b6e08f41378fab16b1020e0bd85e30bfa0384337803f0d5a166c2c9836306b6020c0a1853d0e4e078c45a8155062d020e1e685fd083e05ec2f185cf03360384041856f012e03843848b2e812f0f342fe841f02f6178c2e7819b01c2020c3498fd50d021aac35485a10b36109c5028b4f02ea1b72041c3cd0bfa107c0bd85e30b9e066c04181ab0a0e11ec34186a30d96025c7b1815c835728342138a0e8107020c574419b8d5a0e747ab862b103105761e685fd01c205ec33786830d0a173c0ae8681007e1aac354819b07b2109c5028b4f145a18840108ae10791066e070803f0d5a1aac35486a7165e2cdc216862102f22b8432487c10c5e3f520aec41f0d5a1f3c3e1862b02f210cc2168b2e812f05ec34185070d4611ec35a85cf083e1a042fe80e10cde0f3435685a10b36164c0cd80970a721f3c3158fd50c5e13ec4f340978b9e05ec2f1841f0bfa038433783cd0d5a16842cd859306d20d6c1bc81ab02ba057c3e788b50c563f54318862f127a279c17384ff004e025c00641ab8b9e107c0bd86810bfa03843378671079a1ab435586a91072078c3158fd50c5e258c570862112be0df459b419b8e2200fc2cd85930c5a197417482eb033614e41bc8b3e83371ab40f1893d057a24820bdc5fd01c20f3401f86ad0d561aa435386a30b36164c2728a030e5a141c3bb853913fa12d42b486fb12e6050c2f285e7083e11ec2a1862b1a82066c3e48159102205ec324419b83560c6c03c8f7a82f71a8c2d285a10b2606a419d86c50e2e066c055847309f205ec34d8a811e25350635686a90b2603843558a030b423f5431784fb13e11dde35486ad0bfa1cb401f87770b6d2d665a78427166d1dde2fe83cd09ca2d646a0804f0d521ab439680e1007e16942cd859306da0da46a882290456009c1e3847300ce003400a81c5089629dc08087769aa3013c35486ad0e5a038401f85a50b36164c1b6836300420f1c23987691e0e010c0088277089629dc3bbc777117a01dc4db4d418d521ab42fe872d192300fc7c14b598d521ab43968b588c6f1a4431b4b59807e2cfe0ba804f1f0518ae315839c965b070c137462b86da0da43154aa98d762d240838aa8963b08240f34b1395ae040c5594b09859206fa57cc45509652bae0d6829495cb09447ce4ae382122b5a550cb3714762cc42588aa095c3166c2c984a10a712b662398fa695ab0b5c569c2c705812b2e02e8294957b0dd4540800c956b0db41ad8290956300fc35586a711f61922552c16f07012a7632a8636952f003454ac04501a52a461288232951b092c0de4a8186da0d6c0128027052d29de3488a6294eb05d45ab8a7382162b62536c1751059299e14081e68ef300841e447598d5a1aa43bc41cf839e0b0a1dac3b514e22a2416c8a6a876b1a9c1da875911f10ed635384d907692976022810094a701940b2808b01a129360858ad6948f166c2c98539148e2c847788b10948f291c5898ef11645291e291810b1e223bd45604a438bda242a51dc4ad096e2ac2517c69116b128a61b6836906c60d6c7ac8a1b160d2896593827f150d287e03281a2943709fc13e8a709413008c0d648e58d5a1a9c4724a07842e237a502cb4d167a0f4c59748e5915a1b0c44148ad89b21ab435388a90bde22b246fc01f03fd08ee11d87f485471ab435382a309b2237c2f688e4940309440de49f5807e07fc4fc89f513ed27e65798b0115ea09f43fa49f793ee28cc1048a1e93ef081c1078b1493eb003c02a49f386da3f324f6c375001902ee02e80ba93d70bdc33549e9800e000c07e80fb056a015a4f2c5510a79278e00c839c93bf0cbc13949dd804e080a4ecc293052a009c154820093a7144c28583c293a317f42f449cf88b2272e13f8930939329d453b85a8938f19542e949c381b6034c4dfc2ab0201269626f83ac934736dc0818d4e9333137c1dc49938b5e00324c7cad715aa0dc24c6c27d03cd26260868107191d26162fe85d10c5e17d2498c9310465260626b8977895612924bac3791f4925be1bc8f9e92db0ca4153837092d7297452d837092d3195430a4967868a0b124b2c517027925861598606800b00142db495d85ae07a24adc3d5177d256626f83aa92af1564225495589160f1a4a9c1ad08e5254617c822892970b4c1604945802a3c0249dc4b71dfd01fe12b807e926f009c0128ccc92630ffc2f085f8925f16ac1e3492b8a3e038c493c4d7077124962558efe9247109c23c49119a82040c6d440a982062e82052c0a900060292486ccbf021232aa484c4c3094d1c0622b8700920f38ec0848df08e031c041d44901883e100247fc42711fb100428f88f091f7))) (q (q (ReplayFast.packedGroup 6 0x38401685df0fba0ed4161436f86b608e41b18143062e164c0d186ad0d520dbc40883bf8ce21fca1dac1d104dd0dbe0a185ef0f8a0d6c1b18317018508e6027836f0d2208e4016436f8096013c233814902ea1b4c2c9835b034e114435686a915ba2bc40c7836f16be1a0401688110bde02d21b7c04f02ea012c23386d315ba0524578818f0b260d6c0d386ad0d520dbc5ae85fd102105262d6814903150dbe02781750b7616b402584670da601bc228803f04722c145ae8f8b04f20a041228b1904961df211cc04b08ce1a4407085fd0bba2b5c19a81490212153a0c5c06d0a6e106a0a4c5a50b36012c20284a70726113c07184090b5e0dbc2c9835b034e062c0b380991ff63e52025c5ad0b5e0d8c1ad86d500960c5c027806f02ea10640a48239076a16f41df43b58b260d6c0d1836d06c609dc04a809b01ae3f6c013887f06d20d6c17383b50321052602785ad0b5e00fc2d2859b048a2a0400683c7072e3e84227404b86d20d8c02585bd0b72052222dc29511c9108e0378246809716b402580c3009e01bc12384f708320efc540845a818700fc35586a706da0da41b1835b058a0b5c14f81750c921ff425984d705422c1a025c04b0b260d6c2d685af0daa068c01f836d06d20d8c11682c3058a030c0ba82e7004e0f1c2718509052a281c21145098b5e01a454b44e38b4a16841fc41f7811e0402061c5ad0b5e1b54116836d06b6030c27185090dc60a8c0fb82908a13138c116836d06c60d6c00e801f052a286c284842384de108a284c1cb0fea0c1c57644e38b4a16841f7442391ca0c1c1298ade818716942d083ef0b5e030c3dc842300c63f1a211c5ad0b4a166c1b6835b089e10640018069052a03f4472805503960baa061c59306b6068c2d685a50b42166c1b6836906c63da4061844f04e61064034829511ca108c17540c38b5a16bc1b6835b00c61064006808f01a60a54061404b8b260d6c2d685af0daa068c2d2859b06da012c271822d05220a54011806901a61064227808f0019138e025859306b616b42d786d503461ab435385a50b42166c1b68509009e12cc14882951636008c03480d30832113c07483f114420f5427189488a1300fc0258a81078e05d42d785a50b4214242dd83f900223fa421ac309086a2c9a284c04b150205d422d85091651116e2d785ad06da0d8c03782470832116c13b45098b5a1a9c34880e1005a177c44588970a3e1e6420e44f780de0922271c9470bda2532215c063087a1062211c5a50b42072c0ea83ef00ae030e37182a280b716942cd83fb02ba016c22a84d906723dbc2de80c309ed0ce62598afb04a608ca02dc3fb02ba16942c9846d0bfa013c30486ad0d561aa41b6836313ae2754305860d1382247c02d86ef1f16072c13c826f0b7e23941c985e3134d08f620f83fe82f311641ff415d82f21a4c04185a50b36164c236815d089608f435784f6847b013c1b6836304e61ab42d285a108aa0c74152829b07ed05762d2859308da05e40ae86930106168411e83f70d5a1aa42fe8681133508f602786ad06da0d6c271829b096617f40d58a7b052a116411e429b8856108c35686ab0d521a8c1b683630bfa115407089d513ae196432b85e30c1a1a1c454891f04de070c42a8f8b108a0a6c19c86cf0ada282c1a844f78d5a1aa42fe8681136d138e44883ff08b206ac53d423f89ae0e9a0bcc69302f2013c35685a50b42166c2c98b4509c60fdc27b846d0bfa11544d3823f0bf113de2d285a109c60fdc349804f02f22c9c5a286ad0d52164c23685fd08aa275c2f186cf1f15138e0bc869301061b2c5a242a58bfa11544c1415d8d2605e404186ad0b4a16842cd844507de057459b84270bfa25e20aec5a50b3611142d083ef009e0a9421384e31636057425a823489c71ab43548726854b1ab435586a906da0d8c4bc897d12f61c5c30685cb11321b1448c41798d26013c04186ad0d561aa42d285a10b360db41b186dd02f20a942228b1b07de109c4bc897b1132172c13788410386188a152c04f054905e636e86ab0d5216942d0859302f20fbc35d8621070e0e3c27b84e30a12177c2f089ae8a1300fc35686ab0d521a9c32484e313e2178c4d641798dba1a4c02780830e5605e435d8509072a18ac10285d50bbe013c59184b30d5216842c98ac509f213844c8462b84961aac35481db0c56177c3f6899e8c572bd4356836d06d20d8c1ad88471dde083c5838a21003e3ec402b45098e2e18ac284472b8b4a166c2228b1b0e13109c38b46dd81061ab435485a50b42166c36e87090d7611141f787170e4f17842f1899a8e2f1ab435489790bbe25f2384c6dd04a60db41b4836306b63eac57f810715251b7604185a50b2611b402785a50b4208cc13c86cf07ee0a8a367c03f06da0d8c13c88ad04de09cc5038f2914351b2e35685a50b2617f422a846d13051b1659688408d272cf43498b53010617f407085d10c5e0eaa349cb3d01062ac2342c7fd16a607d45674683804e0f22206c265081915a604b86ee8a870174139431b86ea3242175c2eb15ea095c52542eb84a6096c52742e98b4a164c1458472847f09e45128f29089508f613f88f2835700740d6419b8022196a0bdc36d045a0d6c14886ad166e2c5c213827d11cd025e01f836d06d2025a0aec23f0465025e1e380211281020e1e686ab0d52) (ReplayFast.packedGroup 6 0x1aac35481c1058e1e143128a2d0956008444f838287e3013c57c8b2087bf2bf422a8afa86730a7c1b1836d009e09bc02585a50b2611b41ad833915fa2cf4590825311ca0a44342804b009e0ce4590829f15fa094c1b1836d04de1ab42d285a107261a045a785b907de3fb450285fd11350e4e35686a907bd0ce614f839309b2115419c43df805a17b445e4393853e0d8c1b6804f04de012c2d2859308da166c1ef88ad0d36178c340831d088a0e5c1c483930dde1b821efc04f12623e2c592437f804e0802063c0c700190a7e02585bb0b7a0a7c5a685fd06fe0efe5a68b4f165e1ab435586a90b4a16842cd8a0309ca19541f78b5302ea2d2426584ad13c10dfe02585bb0d022d3a14fc5a50096166c7b785bd053e0df659a8427066a0df453683c086fb012c7f683fe853f16ec2de804b0d5a1aac354859b0b2617f414f8427166e016c1be8a030caa3f540ba8b310a72148c4fe437d884e16f42dd8681166d0a7e2fe80e10b4a012c2cd8f6f0b7616f401f86ad0d561a9c35185a1047226d442682ed0b9e25e41f7829f14260df44d585050a8e1a445af865d0c921c4476f89a70ade114c35a437d966e0d46255837e853f1ab435589b50b42166c32a824f0c16132c0ba825586fe2ce2127c6ad0d5626d430589aa84731ab435586a9136e213c2e589ba83a717340de414984a62c12025c04b0b5a00fc0a4824b03a608e434085e316aa2d5c2dc85bb16622bfc12983bf164508e60e9804b047217f45aa423983a6012c11c8b570292092c2d686ad0d5216842cd85e5083e0fc4591825315fe16f42658b311476278211cc6ab007e1a9c02581d3005a28bc32586490292092c2d685b90b762d5457f85fd04a61794591841f00de091420c8ee11dbe13920e9ca4d053e08e42d6814904960f7c52685fd0bca107c1f8829f01c21a5c34a804b03a61aa435586ad140616842cd85bd099627847a1824f04aa2a842a285050d4612b4217837d14260d4417685d487e301bc1f8429f87be29342fe80e10d22012c35686a90b42166c14f84050b7a132c79c89e0880b0a7c1ef8a4d0bfa179420f80e10d220524125804b0b5e16b42cd85930b7e2c14129825b086a298c027806f002e091420d8a811f4a14ea14fc3df149a17f42f2841f01c21a440a4824b0b5a16e42dd8b39160a10cc1298a63053e018c1f8c24708360c1428f867a87bf29342fe80e10d22052412585ad007e1a042f1836f16be16e42dd8b39160a094c14f83bf954a01bc1c08245079a09e454083c7071f11447c5436f8d0229cc11cc5bb03a71aac01f86a70c960b5c3fe810b158211dc55f41d1805a1ab43548a4311ed05260e88239029107460e881d30d5600fc353864b05ae1ff41b788510bd10dbe2b285e883df214458a41d383a2012c2d6859b0b26107c1b7853b00da10640e9804f08ce0db41ad87fd052e07ba0e9c5ad083e166c025859306de14ec036841903a20db41b183bf04de09cc0e9859b0b2614ec355803f0d4e19242d78fa5077a0e3a1dfc5ad083e166c025859306de14ec036841903a21ff41c78ab508ce28a4440436f8d520db41b1835b083601b4031806f062e09cc2a584b507bd074602581d104721a441b78b5f0d020ed65ae85fd0bcd0dbe35586a90b42166c2dc85bb160a070416386b2847303842ee802c83a3026c348814981c217f435586a9019616e42dd8b35160207041c282c709561892065c0e1005a02fe2fe892c813727445ae409984961ba2049c01d12dd012e02585ad007e1aac35385a50b42166c2c9809b031a024c2fe80bf00da14dc0c581670292038c253846709fe0e4c3fe864b089e0b5c04c896f09aa00742dd8a3316022c54061c20703d102fe04985fd15da17f457140938136063411c804b08a200fc35586a706c60d6c0708093062e02fc20281d10186032c348830715ce1ae457840cb86b608e41b1831701c2012c1b6817508ce032a0e8c0e10d5a1aac35485a50b420db41b1897312e2253c2f1889304de071c2de85bb03a2245c3068b5b0d22210c5af817507dd02fe0c68093017e0d6c11c8363031a024c18b80e100960db40ba84670612032e14a86d304fe1d6205fc4a70b5a0d6c11c8363062e012c2d285a10b36164c23a806908360e4c161861f09a9024e11c804b0b5a1ab42d285a10b36164c1b6836900da14dc0c581670292038c253846709fe0e4c3fe844f156a024c06884d5003a16ec1f882210dc627e44fb8846813708e402585ad0d5a16942d0859306da0da41ad83b501360dbc0d381a3017e033c23380cb0a6e062c4b784a7072e15ac007801507e208ac37189f5108d0dbe11c86ad0d5220441b785370cde20221b7c6ad0d5220441b1835b062e0efa04dc36f0a9e0ed42f785fd013608e402585ad0d5216942d0859b0b2601b429b818b02ce052407184a708ce13fc1c987fd089e2ad404e87e70bbe1f5a04dc239009616b42d285a10b260db41b4835b034e068c05f80cf08ce032c29b818b12de129c1cb856b0136003c00a83f1164a2c04115825313ea205a1dac36f0472012c35385a50b42164c1ad80e1005a17742ef8335080a10241da81a70346119c065896f094e0e5c2b5809b001e0fc4371889c876b038401685dd066a177c353836d06c61f74139809d02ce153a1b7c2390d4e164c1b6836306b6050c0d1831706de)) (q (ReplayFast.packedGroup 6 0x8140608a5904422bf4174c25b0379088602585bd0b76072c5978b4f169a10cc0d7c5fd035d030604d804f0062012c2d6803f0b4a164c1b6836900c2091454083c708e60ba4060824f01460054110409b8096016c01882050b4a166c2c9809b0b7a16ec7b781cb165e2d3c5a685fd035e10cc52c85d507b228145168097049e11ca04dc04b00b6026c590429f8b4a164c1b6835b08e6116a127c00f08fd026e025805b15fa094c04d40bb866a1ab435485a50b2611b418e82ef07be10bc1f8405b80b617f405d405b80b616ec2dc8b01049e2cd205dc03106da0da402d85bb04461694025859b0b72111412c81a904561ab42c9836306b6038405d8427085a2bdc58d8a5104a6003c23f8473052a1b3c361425980620d8c1b682770f3216bc4f9424f80b61aac35489250c4a0b1c01881ef840a06fa0f1c24b0bd102ee018836d06d2088c115804b0d5a16942c9835b0352228c175800f08fe11cc14a831d09b2239a02dc04b0b4a166c05d85bd1ede016c1be416f88520ffa02dc16f006202ec0e585a50096166c7b781cd0b7a16bc2c9836d06d20d8c1ad85fd00b6025c2398025035e109c2168f0114a106be35686ab0d5226dc4da860d123505ee35686a906da0da41b1835b14a21a0421689b682df1694025859b01763dbc2de8031166e078c2fe8427042e03844e8871702f606bc0b741e38d5a2cdc51a85fd084e0f644bc40bb8062012c2d2859301762c0c580805b012e114423985af06da0da41b1835b07fe10b4524805d13e502ee018820501360db41b48223049606a405d8b0905d608ac00f85bf03c6016c55941e38062012c2d2859312a6025a0d4c031009616b42d28593009e025c23982e9017f019c12240bb84a62c9a04dc7710063078c01885e10bfa0a7c04d842716022cd42dc8b5b1f3a2aca04dc1e30bfa012c5a6403183c617f40258b4d017e00b40f185ef0bfa180405d8339053e012c01f86ab0d521a9c35185a50b2600c406389a911d2213c4dd8473075e033c1768649135e1fec317850303520cec582865f0e2612a412c809a818f012c2d2859b07121112018c0bf005a078c2f780bb0672012c35586a90b4a166c2c9803113b626ec439890f133e11cc22283971502030402a8fcf0ef500c605f802d03c617bc05d8339009616bc35485a50b36164c018897d130e238c222839708e62a04063403183c617f450880bf005a17bc2ff80bb06720e8c02586a30a0e00c435b83fd0d2a148436640318d5216942cd859307b60f741bd8445135223a44278473018200c43b341e3817e02ec19c83a3009600fc35686ab0d521a9c2d285931406275c437847305da02ac01281e30c5a19241d7899b09ca141c5a6865f0e1e1adc12781ef136d093e23d842707b5078e2d2804b0b261aa435680bf0176275c239802d06720a7c2cd824f0b7211140f189b6849f0094055804b0d5a1aa41b6836303de26dc2df824f00e210b413b8afd04b622f2127c02501561aa4356886f0d56280c016824f07ca0ebc4f884310c5e2c141078a36849f0094272840483df012c2d2859b089611141c4807109ca10c20f1c6911fa902fe2d2804b0b3602fc22281e30bfa177419a83c103c617f42ee85a50096166c05f8445066a00fc35586a70c960b5c3fe81ee83c703840f180bf01760ce4127804b0d2219bc7ea83fc849f03842d2804b0b361114356859302ea14e41278b35084e19bc4d8424f8b36012c2c981750a7200fc35386ab0c92038433786ad049e27320f1c3390096078c0ba8b4906de2d32127c3af10cd078e02586e4817f02fc07085b906721a040d7c69114ea2d7a05fc5b9017d02ee19c803f08a206bc22c80bb09c6093c2fe8409150a0e240f1424f89c602ec2dc81af08a20ce414f803f08a600941e3838907220e341f28505035a132c5ad8a5f085a093a265c5af0d5a00347ed81ad00ce132c175842d114514162d786ad109a178c7ed881888a7138c05d85b9035e11642288339053e1ab43558a6f150a2a1c11d838d07ca114c50c44e3817606bc22c84d908a20ce414f803f0d5a1aa41b6835b005a07442f68a8110de0f1c1c4839107ca26dc2168431157a132c0308aca8997292c1078a1488632a14202c1ad14bd02ee02586ad0d5216942cd844501760cd420285ed136d02ee2d2859b035e116422883390b5e16842c9836d06d20d8c1ad8427085a272459a8a51004a02ec11d44058b4a012c2cd844508120a7c0d7845909b2114419c803f0d5a0db41b4836306b621344738a81078e0f34202843107022bda218c5a50096166c22286ad0b42164c1b6836304120e044e48b0b051609bc58d842f84a6228a202c381166908362f181c0835f13642288339053e012c01f86ad0d52283c57e8405005a07442f6856f150221bc1e383cd09962cbc5a686ad0d521694025859b088a26dc21784310d56280c176820d0b7e06bc30486a90d561ab4501802d0d4627843128505058e1ad42c587110cba1a640e082590951132e02583e5169a083c516440580960a7c57e845106721ab435584050b722d345a785fd04760e341f28a2d08a7083c42e886c847700fc1e38a810475101602585a50b36111420284098bda1ea2202c29f0b7e012c59785a50b36111422886ad0d562d3420285e3109a26d42e78380880b012c597829f15fa0ce40258b4d007e) (q (ReplayFast.packedGroup 6 0x25aa0a7c5a50b36112c06086ad0d520db41b4836306b6148c5aa896b085a0cd433785fd136d04be2138b30824f06a402741258d5a1aac1b683691f42003c00a8997132a08ac2e5879c822f100c3b7849e818b003c4ba404f8062013c0ae80c503c22c9408b803102ba013c06281e1018216942c9836d06b611b41488fed0ead03162d2859308da00c40ae8b15024e0314018815d0182209c59a40c5824e031402780c10d5a1aa41b68363024a09bc45588a90bba0ffa093c03102ba3fb2092c031009e010401f836d06c60d6c00c81250cb6281c5758272824b0064018815d1686010406085a50b42166c1fb839d083e112c0d687e515090316018815d009e2c94020836d06b6092c2c3825714be005432d80c5035a0a540c740c58b4a16841fb803102ba03042cd8445166a1b8c384409788aa0ea2020c03102f604940208027012e071c1de83b7039a2c5204bc041004e009453885a506da008407f859306b6069c01886ab06d20b9c58c80c5077a0edc04b8b15010615a40a786ed0c621c52062c041004e2c641b4835b05ce009453880c10de61164062404182f600c40208125809e0574592404183c203042d285a10b260db41b4835b004200947b481a701fe08a40d783cd07660edc0e382e70082049c5358a191512082c16c87d1106204943c6412786d20d6c0f081c705ce049c0cb812f04161d7c51b412f8fa6214c057874e824f0da41ad81e105ce16847b48191024e287456e820b0c66175a093c2d9025e049c51b820b0f05064635686ab08b224cc41785cb126901061b4835b03c2071c1738593034e1aac1b68363150a263c5ae80c505b20644020862f0eb906be1b6836906c60d6c0d7817503c620544c741e383c206bc0e383bd039b0db41b48021045208ea0d7c36d06d2078401082290b4a009407f80c100620d6c17381af077a2c4c0418569029e1bb40e68459151107362c9835b034e1aac16c86310e2a29aa0d7c0250b2600fc2d284730785063e018815d1686030454284570b4a16841fb859308de0a8c11e89e30dc505ee1168009006232420aac25714c5031e12981bc818303045a7815515522cba060cb4d0bfa00c404180c70ba21954060415582aa2d3c5a6803101060e0c35486ab00621b1a0aac37b169a17f401880830c120e0c43585d10c1608141df40c7831e031c012817b04f200fc0d78155078d06be0bd836d06b60a440c78279162200c40f38205169a3c7c2fe820b081a28b452c83e500222cbc0ed843303c5063e01881ae82f72c440bd818f009e09f4590418f80622d340418b110d5a1aa42cd859306d20d6c567818f0bfa03844cd81cd05ce05d429c866f13290736356892905b213745a9418f959e2d3458886ad0d560da41ad818f075e17f407081c716a60b9c16c893f0c5e24e20e3c03f0d561a9c324418f818e00941ba817b162209f45908067031d05ee063803f038e2c840aa804f00ce0dd401280d502f60f1a0e3c031035206be0ae8b4c835308b4018831a831f03540bdc00d0b4a0db47d08a5c82ab0e3c5a640c7962229fc0638b2104f60db41ad828f006200fc2d2859306c6055423981d10d022d3c7d58afd04de16dc129871882ab031c2ed41478d5a1aa4070890b0cde240a063c04f16220da41ad80c702ea2d4c3488acf05ce3f62063c59b0b2614e4027837514fe00c401f86ad0d520d6c0d38acf018e0c5457486fb031e202440585df02aa1f6a063c59b0b2614e435486a701762ba437d818f101a202c33887f0817701ac0b6409b8a7a129a02dc36d06d2003c7d0822b029d012e35686a9028d011e1b6836906c60d6c216842714a100c62d7803100b6250c02381cd01763eb402d80c70062011c0e685a10b4a16f41fc804d038e02ec04d804b02f6088452c417b8096016c0638031008e071c0e685a10b4a16f41fc804d0176026c2cd85930a7a072c2dd817b0d522d6c59a8aed0d02109c29489b282f71ab40bd8b3715de17f42138529136105ee0d785fd084e05ea05dc5a10b4a016c01880470b7a0fe410b835b03960da44bf805b006216842d280470b7a0fe4025821707de00fc1ad86ab0d4e192c0ba82d706da0a44523404780b600c4063859b06da0da41b1822b008e01340d4826f01760bac0528f93030d02ee02d803100960d8c1b681a904de0da411580c70176093c14f40bb8b42169402d803104b20fbc2dc804b0b2611b41b1836d035209bc1b482230456031c1e6803f0d561a9c47281ed0c9616942c9846d06c60db413786ad0d5602ec12e8b4d169e2d4c2fe8655117509762168a5f14c20a6c52a425986c60db40d4826f00b600c41b4822b009a011c4a180c7009616bc12c8f9305d63e7c14f425986da00c41b482230ffa166c02581a906c600c402d836906da08ac1f285bf04de01344a180c704b2061c05242598b36164c29e835b06c60c5c1b6826f05d609743488fd50cc106a602d803106d20db4115804d008e250c063804b0b4a166c2c9804f07ca16fc12c809b04ba06a40ba899300ce01ac239853d07e6120c22c83f5079d06a602d836900620db411580470446250c02585af001a1ff4027803f0b4a16842c9806715b1026e03080a280b700c4102804b00b6026c12581c7037a2bf2060c7fd16a5026e018804b0b4a166c1b68369013603047b781a904450306025805b0062) (ReplayFast.packedGroup 6 0xaa40f68228834b16140d341a1834a068416241a5868e09740d2857901c51126289850b079110d6328864b09de19b2135c58d0b3211ca134c26904d60102218c06908ce1062217c375075e0ef44f18559073d108e1b889550c0d0ab62e2802703760f2c28683f8838f0ab40e383710375104e2e185b68817143c33244098916180a202c5bd03b90fd61fc83c887e7155432341c9800207240ff43f1848a000c00383df83fe16ac0ed43dd8c8e18a21c9c265048a091c09c839287b717641a6834309ed0f3e28c8515073d0f062ec8345067a13da1c6c0190b7a01bc2ec838d03be076c1238321072d0ede03785d9076e0d6a1dfc57301061434285839e877b01242bd839f0a16020a1dbc0190b7a1c3420d89e30a2615d42a8848901050ed62ec835b09760f1c1e582a38ae60a8a1c9c01504ca10341c3839303bd0ece13c824487270c841c943978bb20954122833f07270aa402043918ac204721c7c55d02390e360ef82f903b5087e008821f03b90e261ec8380870f099400a840d05f2077a1bec0e3094e142c27f41bb804e06ea1b8c4930c0d0dbe008821706d10db62ac808286d3076c19481dc86c7009c1e5435b80de10621a8c19b042e16ac100433b889a1664224433980221faa19ac50f0cd90c762c0868e86370f541c04309803e086c0fd43038b8a2772177c13300710bb62ba857b01c50bae124832304890a8e28680e082bf0c940af8186854301bc2ec85c5004e13dc0ff829f848a0cf414dc2f3047909ee124823d048909761a3857f034d09661a081a684ab176421140dd88a2037406a423d855e0c8c020423b8a5219f211cc4b70705078e01181e2844306dc0da801f00220882118c1b103660c540b24221842e01420fcc1b70362078e14580d083a3107c1c241cd836e06c40da87a10e7e02bc3c541c789160ab430341bb8b8a0f1a0d7c4930c0506a628581978af6020a0c8c3410af205840d1418f875618cc0f4417b85a60afa0bac32f030d02fe08080fb055602fa0aec50f0cd5055606c80d50afe0d1c50f414f8a3a0c0c7b441498416175a0a3c2d1057d04e60308245067e091a097c55d094d049e2a98559094d049605380a1056203fa016c02d12d9045e016886281c300b409c4049805a0122065c02d0d4903060168f90810700b42d44041805a0dc201fc41f0063114420c402d80820ddc018803f005a016e2ec85b6808f070c160402d80820ddc018803f0b6e011c25a802d0cde03842ef80410f66101c2fe8b2506da0d8c0658fab04de22b4118402d808200fc35586a706da0da41b1835b005a016c18486490c96135c16b80830d361ff45838a2908ce0a842594083805a016c1848083005a016c3fe830881070db41b4836306b607e4583405b808e12d4020836d06b6016c0418291025e101c7ad824b0461020e02d802d0d22011c28f8041007e1ab435485a10b260db41ad80c10ffa045c0a389f1052a13fc27d80690046119c1e384a70106105a060c05b008e147c01f86ab0d4e0db41ad84d70c92045c0a382950046135c071803f0d4e1aac32480c10796215a08bc1170059030601f86a70d56135c324804106da0d6c0a3829508ce038c42b405b805a1a44023851f00821ab435485a10b2609f42f7827f09b21a6c02d87fd1512119c5a384ff13e2038c41f405b808200fc35586a71632286c324846709ae0eb4586404780820ddc018803f0d5a1aa41b6835b0b6e016c06081250ffa0a440238fab024e04bc20789050bde27f2097c69b03a1049e34086711de62c5a023c36d06b604943fe82910d5600fc353864b05ae00c402083770b6e016c1b1826f008e23941298ef115e50496018804106ee00fc2db80c10d22016c1b68363024a09bc0a48047115a049c3388230824f1aa41c988aa824b0304348804106ee1ab4354836d06b63eac5af8681022e27f4209840f0d360744148829500460ed4006801502a9045e2fe83c081830104353836d06c6038401687b30bbe102c45c826f1f56032a02dc03100820ddc01f85b70d4e0db41b180c1086a0c247d580e1005a1ecc13785df00b5030601f86ab0d4e0db41b4836306b6192432587fd09ae0b5c5838ac5054212cc0ba810b1645020e1e684ab083e0e1c12a405b881622e2023c041080e103c023404f88ce1072025c0af07fd011e35686a9008e228445b85dd1169011e12586ad0d523bdc0254041809e011c0ba805b0062020c24c80c10d561aa402081170cea2d7c21383510c41045e375805a8083049c027804702ea016c01880830d561aa41b683630d0201045948655133e175c4b48205058e045c0ec81dd1f4209ca08bc6ab0d520db41b1826f15ea06ec46040418d0200b4027804702ea016c01880830182010435686a90b4a0db42fe869113360ed412585e5083e10b47ea86d714ee06b407f80611f42028a02dc04f008e05d45ae805b16b61a04348802c80b7013c023817516ba03042d2859b0d76111459a84270d220cd2023c82d00b6011c09380c1029e2c8c291804f00820304018803f022e12ac200841f084e0e8458d405b8062020c023859b0b2614e406085a506da0da400b800f002a049402d84450456148c337812f0471053e020806113da013a023c0c1029e0574060804f008200fc2008047085a045c255871d14c212c451f415d86da0da41b1835b1e62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7e033829e89c701a4233802509c5203e1bb8914890b119c242480d83ba077c10a826890171a4433b417b85c605ea404c57d0d111ff624a83f88a5f12dc3f44223856a088a20dc52f08351ede16387b70c4d1fee2be868e8feb2a3412147f38ab61332271c3c709c60f2a0d7c1af0c91197e13e883486df08841b744e389c6119c32f84308fe309940ef43318c4e0cc43114267861e099c121436f86de281c10b819b040207741538345095201023f6c4a900591fae314862105fa05723f3c69909451f7616487e883a710cc12d81d28fb70a0405a47d7896e03622e7c4b70592173a37ac3d905dd1b4627a83ca89df1b4437a446b88d6118c04142df85060a2416f43e981d202821a4c4ef07d20f220d7c64f06920c7201cc3d70266082c01c40558c0a06bc15c82b700a91f5617b866c8fa70d040d147d18b7616e46ff47cf8b06068a3e4ce070b7a38b23e3c25b1f391f0e19782468f8339642de8e888f7710cc240420d896e0b241064031883e00c41d447b988ba0eb23dbc6530bad1ece1298f9c8f63080c17981fe813f03a404f47ad858e06fa14fc5ad0b560a2c0ca8545053e04c23d4c1ff04060bcc11547a584122c2233ac20f0ce9074e0e983808ee31e143b883808f430f5411c479d895e0e0a31ec63d00a91e6628d80508f1b1e3c5de478b87aa0ea23c1c2ab008117a6172819483a7074c2f4477d85ca193a3bdc3d7041e0bba3bcc4e107591dde1a581a28ee317842ea451b827604f428d80548edf16342cb84f88ecf027c0518561030d1d7e2ba89e48ebb32640818cae8eb7135c1b14759879a135c32c47578412081c5c1474f8b5a0c44162834504911cfe1858329048d107620e84190ae6154c29d472d813e1f54053472b85fa19b2393cc97020632b235ac3d30d691c7625380e30e33142c26a41fd85ca07f238bc3290642095238ac30511851c4e663810919651c4618883c105891c3e34086188e1b326c0818cb08e13327c0818cb48df711441b146f38b3e13fa21fc33d008110e621c843e8ddf1194278850082eb05d405146ed867a0cfc18146eb84f21d6c0df426b8b3209ac15646e5884e2242371c5290801065e20e856b032d1b5619f820285bf010416f86d48dc316342c784d48dbb16642cf84d48dab086c10046d38206325a367ccc308aa3302366cce708aa3392062c01f01891b2e1a581a68d8f1294071855109a91b1653486c38206299235dc24b03811ae61a6868e8d6f15542a646b587aa2e0a30bc24b060a09522e7c1bf0706173c30b46b3820e042c6464301860219b2358c2e505811abe65d8109194d1ab616c81508d5709f458e43b3840e21241d981e68d5332e40848ca48d4f0c1c77946a587aa0e0a351c87119f91a6e658810719191a662a8855908351a5e65b86958212332a341c6950d06343234ac4ad096e326a0d4c1a908350ece12583b28d27042c65b41a983521072343c51509491a160858ca88d07042c65a44d3862a0b0a268c4d30b2e134233dccbd021232a233ac1bf0c1e175a106c385041a1862338c51f080119be1e98382887f10fc0414661995a0424660465f854610722c5ccc5021232c216ec2dd0581124e19e8492886b170421a456f8002294a08bc05f022d0a6e2dd829a885f16f4217439780de0e5a1dfc373077d0ef61b983bc8a83121c2a040bf8ade02fa150c2a106051516011858a844f16ec2a24225844e0d9411244dd80d21372281c0630a050bd617a813c86a3007c1a841f980ce07e232ec2570465078e03381e281770c5405d465b86f21b522efc0210d61161e1a185de8b0b0d1c2c345478a2a1612271c06909c50d8e2e28362869f0d3c2a341a5869e069232cc5c50d0508c60358230879f0dcc1e744f78bb213da32bc5bd13c505062b1814080b70ddc02d418f831e175a31ec2ff027918ce24680fc86630cc4315c55b0c8d187e1ba8fbc8c0312a416045418b32167c244839d073616e4267453f8a82163429f45ff89d20eaa2f7ccff08aa34122f6c5b10b5610dc1ce84890831177e2bb868e8b9b168c1b385a706d608a41b183f682af018c20d415389ea038a0a8c6910c79052e26284a6828b06c40d98169028a2aec0818a8e828b052c0ab8144829705140d881b3029605343d6414b82a605160a2814b036206cc0a887b0828b06c43f881b3028a1eea13bc2a704ed172e2ab81868b53155c0ba45a5861a0b0a2d0c30b0585166e6b281051c3d0fd62b683f48b270f4c1d5458b851607fa2c3c57f03450d6e2ec835a8b0b0bf430e866c8adf0ac408044c9898e1324041456d879212241e5456b8836121c20e4569859e0b0a2b2c0130735153e1f287788a970c5412a45478b0a1a322a2c2d30c51148600887688a3b14dc0714509851a0a140204507802e1eda282c2c305e20b12281c43d082d14062c7859107f20f1214dc33d03be0a6c7eb41a9890e049c07181a9094d0e7e1b9839e89fb003c78244e5836e06cc1b085a70b3a0dac22280a504de06dc0d980150141138e0db81b109bb009423380d289b31a042f544cb82062b1a25ac103147912ce1ec83d3144d12a617c82f1040103661ec838281af035c00380d889270c34020448b82ca120e2ab811c88ff2c3c16c8acc88f70b0413ac321058909c6138835f04e9116e02b80510a1a125404144538a02163c27e444d85e6) (ReplayFast.packedGroup 6 0x12c49c822d04e61b140e6851f1f45012e30381450cd208b40238103154e06c40d98429009505160a284b50ce228e40e1822d036e06c41398a57039a147c11b82790dbe035a338c22d036e06cc0528607008d12d60a28588838719a4085810914b612cc52241458cd216542ce8305028a19c439784b5060a05140e187510966147c2658fa31271012e361868d00961b0e33481b7036206d43a5811f0e7519c618281b1036605943a841c3828a16540d881b30b3a14ec0e185388cd31b0c334841f0c0e011c56681b7036602942168a408cd319a456686078c0e1d42334c6c907f609cc33881cd0cd11b2611887508d8708c43ef8aba8d1b1ebc03987d88c0f1d24259c1b1036612ca2a1c231008e3e02259c53700da059a1cac2810e150d9e10381be854b004c41841cd836206cc0e6426f9056204c7aa422186ce0d841108707074216e416a42218a3e24020f2c395094d070e0368164824710b412b84d8808f070c000836b06b216542d3804708da150c14a826f024608842d183f7054a079425985bd073a107c0bc8a2b0d922cea152c26f024608842d380470b2a11b42a182a483870dac1ac85950b4e011c2368543052a048c0e185c305ca080a152c5a706d6181c2d183f70b2a11b453e8a17150629e41eb82a48a87048c0db81b106c20dac011854301a5011e09180270386170c13782e5008e08020e1c123036e06c40d981c3004609cc03280d302ce114428f8403036206cc0e1827300ca05941828123004606dc0688279046e2c7a0e6c06502cd070e3468123039a1714013826f06ce0d841b583590206070c7b5468d824607342e2802704de070c56145cd88b208ce13f870a8387092c119823504f20c140e181fe839b1d242e685a30b2a13fc071851f039a1b0c274868c8d8729a47a68acc839b073453486e71599073613785a30246165427f85a708de08840d886c3039a1e5422b811f10011e565158133154d19a649a8acc896719a42598b2a8d932d2c2d185950b4e0e8c1eb846f07ee0792346c103156d19a62598b3307ae288a091c123049619a436084e589ca2b0a334c1b7036216542d3846d06d60d6414880d70d8917365518103159109ce2ca83610b3a0d6413944e582062a6a23fc103154d09ce18b853d0289048e139812300ca1d42091c1230d8909ce091827306d60d6414881b7036203443624273804a1b12091c1230b8216542d380ab08e60dd413781b1036616741ac868f0e9213d41e183cb0ca2038c0038001004214f413981650b5a0af42e681dc84e709bc1b0836b0b6e09cc2de84e48247169c4b083590b2a1a3436485a7015611cc1b5829104de168c1b381b1036a0b9c23f87950fc223e4463812315b618c447a894b0cd11b261b3836106d60d6449e447f86ce0d6417381b7036211643648b5108fe233249ec27f05022c1a49ccaa702062b32265c4cb153d1d463a88a8b02122a3a3efc105151507960db81b103c9070e0e182c286330ddc18c47518206041455d47498ea21d2454544b3896628c41ea8b408ea31d240838ad08e93042c0818aac83cb1f7c0f2875101661d220f2c1b703620792137c36106d609ba49ac17914d124ce1ba8f6c925b0abc1144319803a0c62494c6910be900ce17f803292431564267491f85960b0248dc59907ed24662bd84fa83e707cc16049178b86193a479c90304060d2c02048a185a616ec31348558b7a006410e88a100b10d061a08854827b23cc09e49158032101411e81de84eb0b9413a86b083fb170c0fe490f81c6129c285857b09fd242e27f86c6920b01a406d43358d0e1ac42a382d3066a1292343c66b02ba1a1a481c2010552080a47bc219050e237a2b3c56707e6242432342fb85f60b02479c5110a2e12921efc2b107bd23a6772887311cf143c39548e5856a04022adc50b0ab6020a471c345067e0b1245ec8bb1c62149c76148bb8a4614a471948b986ee3f2a45bc32905851e0e1a28782916b16f40ed45638ac61722456c06104ca090a455c25f043a076a14dc2d30535228e15789de91430ac40ed489f8b8a0dba44ec32b02391ef6195838e887f0bc421f473f850e1ef22d0c5ad00c21cfc2d0489b9136149c2948eb2913738a42918e2691330b840d1489785b60c22124c5d900de0c441448248880b0064202484f8d32213a449c06f0bb20912448c2cb05b922062a9853c90ff0b4c2dd81d890bb217429f41c985060722439c2e50b86194237bc2c50dee0b0a436c6811c0d1f0e03587c302c9219e3488e0890c7114c27d850d078d217629d855306b5215e0b28855868e0b120e4c21303911f3e06887cf01a9125e24b860687e315740c341c984be0fc42d885ad0391214e18a806b04850fc612f828307e10a6e14d82c290a3129400085b9054506a62d881a8909f142c0cb484d8aa2142c2b9808285470a8c7c4484785e20bdc31142a387420a8c25348458aee038a421c57501050db67c4839d0a160db2420c57902d520fe21e839c901b0a0473442df8b860b7a3e8c01510190dbe00f836e8f931f443e445e98b8617a2133c05f04cd0d262e083488dff004c37f483986ee009418c418d816a147c182818d02d920c61bb8fe8905f0dd478d482d80861ea240cc44f082d0a7e10481bc839307640e481da83f3008c0fc829e872701841c9481580220772408c067048d)) (q (ReplayFast.packedGroup 6 0x26bc29587e6935f119422f80830a2a1fb24d6c42d13a117962fe85e480630f4c01849ab9b26041468b49a9808209a410e81d685bb0b3416e49a786f236f44cfc1071a2d266e1eb83a8932f0c543ef42ff83d22b540df413b85fe04ea4cac0270b8a07fa4c5c53700da105c232845f094e038c3c0850b0aba020a3bbc0d30eee03523d1c003092716e4249479f84b61e7a3b9c207041e355a24bcd1d092e349a257c7731a4a376c2578df28ee712c469084b71bad12c625884ad1a3500be4c587a3005e1dca24bc4df1a410ae615c84968b2b2e642ca8b8a93270d1c02047759c9239441e98e4a8be717cc3ba4991840e08245ee41f7808a07da4c7c5910b3e13e24c3c0490739260e231802507c20f124bfc437010508e61e9823892fb0b142c3864c92f7000400185750af2036a4bcc2c112e72584162481980da14c42c8858d103125c629885910b1a038c2bd88188113117c044496d929627ac45047fb8c9e192c1a187fa92c3240c10184a90ce10c8619080270b8a1bb4481896092d7038c253896389e2130404145a990020b02050c0a10b52028a4b0c4a90081257e26280170b720a8a4adc5ab0c4d2556244849501a5254e0848bb68ea30f4c3a8859292330f2448c83c6929f160c06786ca929b16e4262839903ca3e224a4cf41087a018c4a3c5ad0831250e2998672928310f432b493f8ae614f249ec457139524e622e8f8a922f0b9448b493587a62562464c05d11911df644882688d170b9c109804084530d5c1708228869b0d343be85c30d151df61a688cd0d1e1fec345858f05ca1df44a5866c925f35d40818dde922b245448fcd2f0206365a48ac109021a375a480c10b020e344a47ec109021a378247cc569008123d6086810511e7042469048d79b3223460818d30919b0b6c48f48c7859600b2027c069009d22d600088518b8213d4427c0e3094a21361e5856d0aea15442248082908713d436343bd86420ef2400c33d03be077417981b685f704f428b82f505f51fbe21982570bd51f7e16187df05891fb625384a50a5613b404147e18a6e10f421b843b00da12f404183250afe1472192c16d02ce0c941c845d78caa175a3efc2f109ee09541e0802c86ff17141bf47d997561f461eb809684f706ec32c848704f51f0e3e183d312b51f0e3f78e348f5f10cc1c247ab80ae014424a83ee8f2b096c0e04791885223f23c1c51f1e311e060b3825902d51dfe22b81928ebf083c0df475387561d4626b897707051d2e12b82348e93109c3f2474788aa22923a0c433070100fe1d4803f070100c60188480887314dc21c80e28e7703b4050446f9bde13d46ef44398b5a14dc0368438827f15d4000813f073612242378737894a14ac024473381c610e621c84a68e5f10b426c47078586141401642df803e0b7a382c0070002029a36ac57508e51b2620a84170b5a000c1d040cd874203341cc4047808e252a1b8c2b706e11b162d686208ab315642478082849f003c02e824f065e0282361c6c304a6096c63246c398a6095c72b468d8bfa3a4a339c4f301c519c6190833f008107ce0ef81dd057e07cc36a81b68cd3148c20146078032009c2e281ff06fe101445a834508d517de25e80828b93095c38285a78ce608d2217c4c5085d168e1af8353052e090a2cecd3d041635222cac2091719156e28988d68a8734540858d468a13096c1298c3e8a0315d428044e58b8a0d8c2b68575010513362bc857f01c5132e18a82c4861f0c3c3e144c984c20a0c121421b8bfa17da10cc2190436010225ac57b073a121c1b644b3894a1d7c0714493898a0a8e15184a488ff0b1416086ed0642010211fc23f09490a6e0858da6808f011c14d42a3808e0a8a235c0470fd9116e023878286db011c1b6443f808e156a21cc047109d065e0238196885f011c42841a9808e06a21dfc04710990ef6023843e876f011c48a43b5808e23ca1cbc0470fa10e4e023839285bf011c16f438d808e11aa1b5c04708710d8602384c884d3011c1344359808e124a150c04708b50a56023850884f7011c217423d808e09ea110c047072d06de023823c836b011c1df41b3808e0ef20d8c0470719058e02383b6828b011c1da411f808e0a82016c0470059038602380e08093011c02440cb808e032a041c047010501060238040811310dc044811780061062044c3e1086e10641ce8007125d01d6032819f1385012e02385c10aa2133427a856d10860f2a023c1b3036e012c3a88047002e02242a140478ea2011c0368003009619a40818749154e01d426284a702c6088416140758cd2040c3a8804700ca29940368aa700d62a6c2ca83610b4e16741b583590b921a3c14a8473022e09fc3a940478e9206c40d9875102ce147c3348103008e107c2598401154d011e3648607008e19a40db81b5020628f40a2811f00e9111e2e0864884e716f4468423180260c620e6c25b0f09070e22a8878822f1164553404b8c0e19a423f8751022e147c480804a822f012c2d185950362169c2ce8117088d01d60e681c300ea01e439b41c3836e06cc0da81cd0efe01dc3994145838605120e6c1b3036a1e040db81b50f2201cc39d41c3836e06c40d981c30f5e01cc3a541c3836e06c40d9807900ee1d02025c751009608c4272404b8096132a0a2c1b7036206cc3ec87ab00ea1d1a025c1450c0e) (ReplayFast.packedGroup 6 0xc9c315419780c613041cd8197148e028424a848d128e0e720cbc4bd0982038c0cb85030092261e2d6839c873714dc21c80e3130e140a142c39b07421224142488988c22222528ca51050209fc7364a5199ba09f46734a4f8002000c20c85b1078d1ce603685370e72105a267c58d0b1e133a526c52b11a529165228430949716f4206495b9bde37ac32a8dec87bb0cb4335835d05fa0f72196c95b065a18822fbc0e3094a14cc2fb41a38682068a524c0250789291e25e89da948b16c42424a378bfa342a511c6811af50cb61968646935f17044d781ae8e4b004c39243ef891e0fba364c4eb06d50c9621e806d06491b1632386c486db00041b6441589d613c421d8a23082a16b43644a2389d6117c4b18a228d9313c4275843b082a16c436483e1146e216a364c4f109d610ec4b189db0d91105604489db0829290e12b8a2918a91f8e02487e293c7005c4f14a4180d2276c0418a3f824e105a4c5c01513c506de0db87de8e73119c4c5422180d200943bb8739078d06de17c830b062206dc1104a3d8492010251dc6811bd928e6009801d07d603bc0294a3780020e7251ac5b90fd615540a540e780260f9451a839b024e039a221c08307ee110a019c4eb09e20f94221808301ea00cc37f4443802e130422145078982141a494c5fd1251200e129880294670f847c48399000228ca51ac3e1004221842b285ab1467121c42d497f8bfa3b6a277c3eb010510ee21d897e822f0e641d08489022d05de27781768aa710c42a9804e8edf12ac15141a5834a1dba272c5c5094a13940714a318b86054c27a84e5094906a60368537035128be0838d26945b36dc5d2820b1bb128ae08581071a3528a612d825318d1289e0818d86944b040c6aa4a23894e276e29889da944315642534a1f820635ba50ecbbd020a2e5a50dc8f51a69270e08189c29433040c6fa49219a9e346c5c88d711ae623b61058f0e9023041c69d47bf9ae604147174765821604346cb46858d0a33a23acc9cd1b95175610585d48e872e940848bb88e7b1cf4600825b199d1cde12b825318a103961a2833d06ae0d4c072469984260854020424f81d2093a338c5d70eb21d8a289c00711d901e622080171f2501de7c48921073901ce039874300ee1efa039c07300f21d92176c31100810a162d682ed08da0a1439b84a6850b1a642898082805b0a14146802d0ce220423e9c4cd0fa502fe02280be942f04344804a079f820b0a4fec2530469146e141830b0081046e348821a816f007c4f782db0b5627f45038217002202dc08d82cf08b6146a08dc33902360b0a272c02709c928562748592816b04ac05a467587b219d406c42f185860b1437b82f114270d4c16a4a118a6214ac2fb84a4941f30e40818c22941b007c4db4a0b8942161c4394a059826040c6144a0380de1cca4fec5af0022208205bca07042e02da09bc20905fd02de003800300ae014405b82ab026d27ee26b815093f300944b749f7894e0b0c3de816a93eb30d40818c1e8de3094437849f3801e278a4f8c20504f22652343c5ad00d61d3c1234185830a155c4844625894a0b0431282f70c8a1a1a4f7c5ab12f127b603280da85f30bcc17c82c089f3143427c49e789560742306c3570c19237e10c88de93c70ddc7ef483f907e0b0231cc5ab1361180632a863888ff009c481860108fd230622e81f491630b6c02048af88aa07d2444c4690105221e25f84ed09452216183858887c70f8c27583c88e8b082c4c6460f8402080c10282790e89183615a87ce8c17182c30688af0c222302306c60f0c1a22c2305c889110e182c44247459f161d14435444388860e6a2b1c35504550cce19985628a4b149435e49e18206374a4efc2530d8127761408f8a901b05fc22242118bb212ec108819102610a86150827f1019276e295808293af188c314851513d527560818d62939b042470e49cb8b8226c601389738d6223b61728972831f0f5c105818e91d3154c043853c91570a9c155876689cb154422484e48b5316a4161426d87a609b44c083aa913f186c473468b85e61a2a03ac59100e9215e17288e8836b004c0da422986aa08a2272c02709c921261898856866b233419a43b78b7a0eda41fc2f91f3507de24781f68993018426447ff8022227a39fc0230e7d1f8e00b883e8ee700444554569861615a21b7c01106dd0fce19383f28ab3144c2ac434980420d223a6c2530e9915f6327857d0c95071e0e38994877f263c1df476f8ca2192c3b7898f0afe143c041442b8bb210aa3b5c25b10911d5614982ab02720a5a39ec2531361061e1af818681f703ec02947398a1a125404142a199b609f467140fb8106144407e80fb056a0a8239ac35f05211c6e103898c8db732340828ca28be70cfc016459d9a8e361c1078b968b2b16543b9859c8163154c2b98082815f0a0438d40ad8be602bc3ff80ad11d902be05780b10fc517ce3b585f30ea902ce36d873d0e6a02cc39c49c9820a365a4e1c1051b3927060848e3e8467117411949bb8b8213d41e1439f92d614cc04141b587da0e7c28b80528367058c21b843b036a06cc25d49b78d620b942e1897292fb0b0407184a50a8e25f24dac57309fe165c29e424780d60c540f88707048d26ce16682d1008120be007882e8da300942e086d09363095c5ff47e78b8201bc2ec84f5035e))) (q (q (ReplayFast.packedGroup 6 0x2e65c48103173d015e02b8103106e34c202bcd991a260b2437540538066240431a84c514d100ce3278a171202030c4a68a5300a6153c23f84d705ae00cc71e87631c75014e4c78053177a34d471d820f1611014e01384e512f2135c16b8a8e8067009c4bc84e507c60dcc00983e5001a0bd40dd805300ae0ad405c80330c652a3e5478103152734ec69b87631a712a3e6d18d9f0ec63682536c9730012104a480c90114d92a3622c86688feb222c18287f494db29b431a46398c72187a536ca6d01862a346ff8e2b0d6226dc163801f0ebe2ee253dc2e5136e09d4162801f14f60c5a546ca6d0186185417286b10fca26dc13a82c5058e007c0118a7b062e207417e851b03fa08140df8e010e9232e253dc35506ae0cfc11581fc94db18d4327891f14f629b2416c1e30516019c2a282b5105a0032405c80b1c492a2e0308fc682ab312c27e8cca81e313c42758083004e1adc14380f102a92a1e07687768dd711543754a7f915e2e7a443c5cd110e22bc6604a7d846e0c140df82c7057d29ee0618a5d90b211fa443c5cd194521be26b84e490b30b5c4fd84e48f4713944bc872589ae13e616b8150832711540c940c389f2285c0614577885e1e8c392449f8b2e163c29e8886881321a42bb40c3893e030c5298a7d150e29ec061849f0812153410485fd03d20b5c2e986531039153653f86148813185424f82251512153410485fd14ba2eec5e084550d022164204886e9513296c5df4a878c6a2a162dc84930296233c009888109e613b41fb85990a7929f6061849f14a625342bb8a7b9c7638f41048b091a6915de27a8153094a12f42bb8648929b21a431a46e588820e72368cd2d0206365224fca17093e030c7148dff0da2389430a8a5b17720de422a83b90dfa135c62080e309fa147c7a68cbe8da313d44be84b305ae1b4479d8cbe893f127c4a68e02893f030c24f87e50c2a1b94542484d977e331c27e8c46893f185470287e5093d20763fd82c48c6b18d46ce47e589ea038c25284b313ca21344dd89d30b2200841fc4635820634d225ac6e51c69127e3a38e0088ef0fc4253440b9c26083c5848d2a818713e4061864e840f0f3431a40c388ee294c30a80c3040e3c3c4cc8d98840f08243e540c394a618543f28477093e030c53e83e5004218d2061ca530c2a1f9423b849f0056089410384990a7e185429180c305ae102c0df449f896a296c2918a7b002616e454284df0756207424f4a85826e38d225ac5b9096a296c53dc107171111de5298a7b08ed2a0e6988b091c6d29fe00983731c6a34dc7208a7f15031dfc6634a7f89fa1da46238ae51c3d29f65df8bc10f4a2e2223bca7d05b211dc0818d3694fb367c6d087a51a2529ee3f28a53127e253609b8e3a910313144a688cf073215cc44045a78b4e100249fc4c5119e052c51a893e94ef0b5c35c4a3389561fa225ac0130042153c1f284b5078d24ae253851f1dd521a651988ce8fcb1f947178e0d10d237fa405c8af1b2d177649583fc8b4f094c2d343fd8d22115440585f50bba0ff2434ce2b04123c3c6cb485f867a0c5c1ae82e68fcb1f9430a85231e3118d653b83c68c63387c623826f105e331a205c2c7057e0c1433e86310c6a21a4205885e94f310a423c4a7788a219a23f2c7e50c9d29be22a893184fa24c23f2c7e514de384253ac37909fa1e4461e47e58fca0b5c5378e0308ee38ea536c6151dfe12ac534c4a7136a12923f2ca690fca380c71d820914d91f9630a8a5314ea0de416082c70f223cf41b38c471c6a2efc27e84270fca331a53ac2c1058e1e4479e8367188e2efc539c0610777003c1dd4a719946309427e8b9e94df23fc30a4a6d9e1e3672534c61511fe29a2535c47b14d513e627c8d9294d329a47014a6b862e0d5416a4a699c3a109c1298f190b4f169c2f54a6585b23642531c2c71e7929866608bbb09fa310a4c7cda1020634e249cc65f1b3d1ba60858d988793009449c83c88d731ba4160464f9b46192e0818d3a8afb0b041638efc89f3040c695443586060d3421a427b84f6195a1b6c5c30c96193c2be86b90406263c27c836c8f6f0e0c25587b7037d19fe16182c113ae0c1433f86788eb726541bf827905ae1c2c0a884510eb5297e4d982c290531364340841f1052186252ec20703d20b5c569875e94b7081c0f48ad506cd15de2bb89e494b316ec169894b05860fcc4eb4a0b85ca282c16245f38022011a1a8c217003e0d442f981fa8f9310bc2dc84c5136e129c3e487ea946713d427884eb0b72131451a8a33010524e635b83c691d31b844f246eb8dd61c2a413c5b9098a052c46786290f9315cc2aa853c84530b4c2dd894b13ae08a43458327058518566cd81031a650eee1ba83ba8acb0a0449c44ef88b2209a058c0b109490fb61f684ee816323146ff801309ae185427684f3094e0eac1e685650162110421d88e88c2b37fc1518e091c0a37fc26b85b90f9221b432a861515aa1d8a462c8c51c05295e0718a0b094929560818d2894a734a40818d908c7b18f402945ef8bde117422c8ec4948b148c77547d588aa05ba35bc4eb071916062c086888ca315ec04143e787ce020a2a6c54d0d6e234a324c6490faa19424c3c967118d251e125827281130f8422f8089149e261a3f6ca4508ce01a425084168e6b1fb429884a68c570cfc39a83168737) (ReplayFast.packedGroup 6 0x14a454bc307111515561738f0c887f155421f84a6951f040c6504a899956040c64a4a859b66040c6a54a83804e28c42e2897905ae139426b8a7f82a229ee6fc81031b1d29de6ec81031ae1216e27284eb004e171442d839f873e14b44b54a758b7e176c30f4a6982123692532c1091b7d2986041852d094615743c049098a5a2422097c52d025e1e02529c05f0b1a05fc296878093bb16540f449b188c6216a4bbc4fd172525ce63184fd17a9257660f84fd17310fde2ad83f6835731a474381ab17b51ff62ad87fd09e21dda443c887172d255e64284fd17dd253663584fd17b924e603287b69203041c68e48c991920102473cb9702062eaa472c10702162e1a24ec403093a0eb245bc8b7183923164338d629177041c42648b7820630ca443cd77105e3072436cd6f0206375a433c1031b9521360858d18901700743cc47dd9bd2040c6bf47d18216347a3e5c10b1bbd1a9635287888f93296c5d447b786e63d123b7cb8f0042357a352c4d712ee1a9204bc3d5012d1d56082810919191d1e6598cb70ec632d236ac4f502a6210c252859f0daa274a38fc1090d9f041468e46b9820a347a025cd1d1a4e012c27a85c10a9d0d2608281091a35012e010815309ea0d2402584a48cdf04140848d1e8c9f04246f4463d89fa2f6a31ac10b1b8d0be61ea803e857709f47788813046d061e07582610575025604a82f881ff04940c380fe8c63042469145df886630222a6c3050b11104e0828d1885f31d541224241804227ca0aac1550482291430a415584821ba4120803302aa171438f4201858e1d7a0aac2410c2a015c01980b105f218b42e0820111761af466085b30b62055403383b3177629843b480131f46389217cc1e10b8e0be410085230d7a332c01285b30b62104c7118067076600345e1800f0026312c7d18e2e8827082413e8a01103e18c217cc7cb05f20c14291888a88170c1417cc20912ba0b12120c0570c69088e3678e390b8a385a100ce350b82390a0c7c24b083e27420aac20914ce16cc70d827d1402207c53040b1918a015e02b8615006617042e1826d14a604dc0c98e0e80af18541118057032638e202bc223031e09b405880330c2a015c405893f04022a0c3e885ab0b6609040aa801314020a8c380841309561da4327424197122c245e04201927e02c413680330c2a083c2d585b30402004c15184ab04820554380864f0ed21bc420942419a621f7471b420194fe2eea02bc5ab047e383c02b83d9041e19d435c40578f22310c2d982011776273c00780571c35088e0c780b104da00cc2d586150b8a0904706893f044638542058bb4848317142d58241176a0f6410786750cdd09062e2802114ea1f2465d89cf1c15088e010886107ca004c25e82fb0c7a177c17c8222831f02c409b826c8163382430a826d0a9a38040588dfd10ce11543a38dff127e381c30087d10e160b5c5d98279058211ec18482d4816315347008e090c2a09b401985b3048237fc49f8e070caa063c5d980b1095621b43094241914a115c0c78cb904822ecc27e8c3a8a9b382413680330b8a37f4433854d1bfe24fc7038a650c01153601985c51bfa382430a826d096a32e43b78bb304163c3c6c844b588b22772136c033096a170c70985c104da38ac7028a850a9a2a2225ac033096a384c30a85c51c6a390c4578d9e896b12d470f81e10066171c2d5826d1c5638142d98a89004221841f286d7002612f417d863d001a1da4248806113d112d649c8e4284db3814019861504da170425a426d8b66390c1368e130b8a38d43db84551c3e05bc3c585cd109909b62d981e10b8e09b452d8791177e311c410c021151509b670f827d1522296c136481180c23f223e4c5b30f222a2c61e47b788aa05bc623878b00c23f245df476f905e1e4461d46cf8b86170470746b98f6e38da337c7b71c2918c6625882f178505562d585b30c62004c15187010956055432784fd18221f74624464f991e1f7466446318b562f045e18b8916ce0b2400b876f0fd1104e2d58e231c32388469682c90fd212ac3af82a300262eda1b6cd370603040c6cf423f87a619bc22a84ab047d0b7e214838484db18c45df4241885209b2101c459072908062d9879114c107e60818c8e81873bfc255892a80a73bc4026c25114ed00ce061890100a600cc0fc804d028f0dcc172864f003e27bc101820108260db414482df0482051c15f830110ae163c347464f85ca25cc16082c5103a001c00082fd0a8e0c4428d81fd047a16b47c483a1091e14641fb41f9818626c4019405780c22082026c0c3120200cc17286b112fa1f24473881c808706ec48c857b0b3e11ca019c03300a62404061861500ae1ae4011854503f20654145806705c218343e787a90086013407480ef073a255c7c44057818600cc30a8901127e1b3c00f897905ae20444c780570c9d20467048e011b22381470386d189d21d8a367c9010066030c1b980530da2185446b877f198e2dd4367899a8da3008c0ca882d099a226235cc6d10d72332c6d18e3f0dd713843dc46b988aa1ae41dc46d18dd238ca35cc1f509be3672319c041061622dc12141e38a8a065423188e50b0a078a029c0c314f6014a17ac25305ca1ae2029c03300a6204430a89990dd1014e32780330186014c52986150da20bd4011888685eb25e416b8057131d)) (q (ReplayFast.packedGroup 6 0x32bc0f48cdc85ff02c417f80b11596228e0818d5290bf009c4db80b114ba37bc01389b701621ffe0818d848f4717143d147e78162015c3f381091b591f9e02b87e70162042417fcdbb05fe08246f547e781620e8c2728a5d021211ba3aec0b10eb91bfe5ec81891d35187e08f814504f21144385455988721ce429b84e50c3e129c27884070ab206ea36bc12701051a3e29b87390c93107c47843c38b8213d40a987e7094a14c41ad83c313a603822b1c90306fe158c4ec456d8b8a009c4bc860705c21a6204dc5990dba026a251c0b70ffd102642f8a6b05810f8616c876284bb038c47484a4840715b454f83f4835f170420485c109ea233c4288153094a001c29984bd14c219241f089bb0d1e06bc1aa866c816302c41fd831d0406097405884a3196e323436b8cab0b7a006415180470b5212ac65a82c70fd232ca36bc1e106ba24ec65a41f9821207e2251c0b107f60c7412e820303c202c41ae84a30b7a006415185a909560b1c0818c9f19421fa464e44a38206128a1aec94b05a616ec161833d06b9128e6508c9505b23c640a8851f09ae249425144138826365225ac1dd125a077a101c0b107f6080c18ec8b5008e0c721aec2e706ba159c423420384ba12d410188a2896b2b2c08184b51b1d02161ba802107ca1b5c37f800d092202144f449318206042469d48a3896a37e241dc9c91a3509b61368ddc8fb7077445181de8edf11643ed40b187f602c42e084f510a2054c252802109561dbc2048533088e0c74467883b12623354547c0d916ed24c6428802104ba24c46598b730e8a32a2498c25d020632743558c9290773254081883a8edf02c435f81528dab373406c8ba28777359406c876e863b13d42e08409094a1b5455484bd035e19243368355063902c61dd893119aa329466b825d03c20fec1ba82d90cbe04240c48ccf01622ddc410848292630eec4988cb707762a3c498c3bb1262097409b8cb292630eec12e83fb0212015c0f4c2d903c20dd40f482090eae20d4010827d076224c4675409989a6026442949eb8a0a0b52498c06b01c90eee12e89eb077624c4564cdd1100636ca1ddc9eb04ba2a141fd8ac903c2134c0358483058e0eec1b38f3d17f524c64988aa695970b6479d49fb93f61292564c057158f042455e4ac582121bd402b45bf8b7e3e0a55cc1371bf127ae101825c92631164498426d820635ca12ecab90b8a009c51884e512f213ac4f5826d04ba0b4c4b682c3073626f2561c10900ad2b060818b9c954f040c6b44a7f820635723a3c1051a29097655c85c514621394013897904ba0b6c16b84d707f629fc02b81410bb61d1c5538151107a36ca3a3cab9004e1714272897904ba28c416d83fb14fe015c0a0826d10d20b5c26b8747151e2ae452ec5c514b92a0e27c89788e8f009c2e28151150a277c3a34a7f9572171413688691462009c4bc82d709ca135c084815112463772136cab9004e17144bc82db05c20b5c27284d714620fec1368abf0bb6187c2de8a7f15822ae451885c509ca135c013897905ae2a0c5494abf839215a40204a8384da0fec55c84e5004e17144bc825d05ae135c5188a830916176c30f85bd14fe2afc560cab515752afe55c85c5004e139426b897905ae09b4541825d09160fec2ed861f0b7a28c40a88a8f139e1d1e4918e8c89170c5403580bb0ad2122a136c3fb1572009c2e2897905ae139426b8a3104da015c0848ab10e8d09b655c826d07f6009c2e284e512f2097451882db0282176c16b84d70e8e2a9c46589df1b6509b655c80270b8a13944bc825d14620b6c0a0826d05ae135c55f8151151d2afe2e2802712f20b5c27284d714622afc542810313be35a255fc7630206232c6b34abd820a349a549c10302122a4a55dcddd0ec6376a55ccab902a6147c35e88da87bb13ac1ee4ab9935623fc4d18a1311b6232c55686f5848e16c437a4aa981c612941e185510a66274c04183e10d8d284e5548dc28fcb385c0848dc2881310243f246f5862a134c26584830dee14141a288ad1425151e10786f4888f134c265854705c61a3c2234483862a134c03580e50dee27dc16784831091039618a84cb01ca1bda55bc2570d812ad601385c512452a7e2c78472950700544ba49ab935629b608181091a55232e54f84d711961af2521c015008d220621486e2886b0b9421a460f804e183a0f9c8cd03e504be2c6812e8b5716e44404197802e065a196c5ab065928d61168a42930f131451a460d85521832455c35f115510fe2c6843e8a37170c5364437930e0b0a08bc437022d0a26144851a817f125405f4963897a258a23fc5c508fd0c9629b83248a0315cc28045138b86144a501c379001927be2ec8a028aaf0de47af44a18b5611fa1dfc4a1077d022621b808882bf155c0af41f393de07ca532cda7020634fa136ca8307f62ad47378ab714ca09b255bccdf062a01ac269850509de39d412385b110d2168e16a83290b45091e2658247068a07c2509c86914261bda55ac5c5004e25e416d82d709ca097451883fb09ae2ad40a0826d021205446fc4141862a01ac269868701760594250814106561fac16a4ab582a23a9a559c7a702c92ac629486bc955b36d40818d4c9553040c6ad4aa78c3e1a1c552c1511ba12a8e6df8aa18206355a541ca83107a23864708da4953f054440985889537) (q (ReplayFast.packedGroup 6 0x12142d684f1044214ac26184170abe1faa1fcc52b147d06be0d7884e87cf095c4d6431d804a26c20d7c4f109d6014c1f383c882a728044f88a90816312dc3d7405382a6014c05881a1063a1f7c4f783f9060a147c20a81af1116332a20ac88b1b4506be05881af063a014c0a981a107f226ac565864a863b06bc0a98053063a105465d8ca3197a197c6654415835e0c740a984151b2609bc6ca441580a6054c0818d3b1a56197c69641af82a6014c2e2802709ca25e40d784d705ae10540a88da2882b040c0a88d3a82a71054029c0b10342014c2e084f5116a054c25280470a5626bc4e98842882b1d5405884150fbe27bc182851f021204144458d26882b050c084888508250fe6058806f0bb2014c29b87390872196c2b5839308ca1e042b0844e86d71c2c7c58ebe863b02c428e80b1087201b40d487390a6e014c27584f106d61e042b0808308be123c1e384a700021ef43ed41af8ab202c63ae805301620c7400c85bd07f2124c2d481af054637b41638def09561fa46f543f9863a02c41fc81af0ffd0eee0818d6c863b0eec1d180b1063a11bc20a8dd51bd621442528021095603645d44415863a0eec0588dee863b0eec02980b1063a1ffa1eec66f0c290eee1fc80b100a60f741dd82d70582252c1638ded1bd614bc68f43bb9e760eea1fccacb07750f761dd80b11d6a0a0408d43c386ea2ea44108c3087770eec02980b107860c7473e43c3816228c441543bb8162297440d42ff919a2afc2ed85568407009c2e2820306c50386084861480a7014c0d080b101c20bfc02981af1a12334c6828cdd04123c3c65742ff81c2014c05882ff035e342217fc0e10162014c2e288691a0e341432a85c5016203846698c990592183c3f482d7130218ea070c05303420bfc02980b101c206bc73141e983d236b2070c0e105fe02c45658dac85ff014c0d080e100a602c40d782ff07763b5217fc0b101c22b2c1dd8dea854316e443484c5119e261c1ee41e982063512070c053034202c41d180e1035e39f427287ff08dd068604484151422038a070c0b114ba014c22380b11cf618b437a8a510235014e0d0805301c2335c66884f510a212940108cd509562a3a070c05305fe068407083c3196e176412383c30d2903860f4805303420bfc07085370e72038c0a98d1109d613c4676820906d6280460640e183d2078417f82930342014c34b85c109ea22d44288153094a001c010852b0a6212ac1128757135e26ec4e983cd07f2125407080a10e7a09c41c182a1102d07a602981a105fe07a429b855902a633820f4c1a103d228c435741e980a6068434b405385fe068402981e90c9224b42be8cce8c930bfc0d080530d1e33422bec6a7197107a60d08053126e1e8c666405385fe06842be81e9125a014a0f4c1a10c5a0bfc2be85370e72129c20f84ab070a07a4655405386ea296c33d865f00a61a9c538457d85fe0684316892d0afa14dc39c86490da915f642288591116147c07184d702a20b5c2be4859860a0c1c16288591975211652e8cd883430bfc0d0884511d214dc39c84a702a6107c25583851cb923a60d08845110636cc0d084f510a212946d480211b6212ac06c8ba09107042452a484585fe06844228acb05023cec38582d704de11441628da7124a12ea422c2ff0342211472488830d1e37f2441c1a114d2211617f81a10b8a009c27289790ab2135c16b8151004e26dc401cdb3021238223f3cda5021237f23f2c8c31c891c6e55e8da28dab0bfc34485370e7215640718293054239a473b84eb09e21a441b5827104a6220a0d0c2ff11d21f9c0d085d9048e0f0c3f28ac70bb2091c72183bb85022c720d0c7e70e3623a417f884503420eec29b815315910eee422880305fe23a438d87e7108a06841dd84f510a2129401084ab0da90eee71181051ad1068634782930342200c1d188f10b8213d44288153094a008429584ab135e26ec4e982fb07760fe424a80b30266254a478c1091c45211638d88e905fe1a3c4d547e785fe24b43f3826f05fe1c6c34787e711d221144428e12908b1f9c10dc69104fe086a3f3c2ff11d21c6c3f388e91b6a04dc6e647e791e21f9c3478a6c8d132024422868891e32b2c47847338a6e01b439948f182121a3c705471b91d20bfc478871b078627646ee471b8e3637144018db693b3176412383c3021238ba38dc9d9021227a44288153004214dc5dc871b1c1927a64018e7693b33a340a9853702123862478c8f111d20bfc49682a113b209bc6db49d99cd22c7474448f191d20bfc478892d8fbe27bc492c3050a3e222a478c8f1020609bc6a748f1959639a2474c2ff004e26dc42f8a5d158e15644ef8e2290bf009c2e2897905b61f7c144811e90571ffc6f7481b914636ea223c44700ad1f9e16c882a888f04246dd42ff81620bfc6698dad1cb6111c7268acb1cc613d442884a5004212ac5e480d91cc1111e05885c5004e26dc27289790e4a398a17fc0b110be0bfc2238d0919ba21440108a5b16fd111e17f885f0162111c6f78dbb10a20a04010881b1751111e3f3885f05fe02c447488f10ffe13d425284ab02a614cc4288021088e249438d8103172924965ec80d91d3523c6058885f05fe23a473e84f510a200845e784a50956036473d48e99d7239cc42882810042206c5f142ff90be02c43f3862d05fe) (ReplayFast.packedGroup 6 0x2a44a284a3135503961d780e5077637541f0c3c30a390eee1d780e507c2038c29b83ba87c30eec1e1c4f109d6014c23383c9148214dc36e84a681cb0f8407281e10785102e02980e3094a097429587ed0dba113a1f0c3af01ca014c054801113f2011c41c84b31d6e375475a84d707c10ebe07281e100a600941ba80a9128a0ebc20584830a8e3714516898c8b0312940718053004a0b4c25f82c3071a020c0c889550789151e07285471e1e082c53b4547875e16fa205c40b107512ce0718a5904b9102e1d780e514ee23b43a143c3924227240f083c285230d9414843c3820624821d7c3fb01ca014c054801113f2011c12e84d710760d6616c8a9281cb02a402980e506b2268c110835b877637521acc02506ea25142518011107239ca10cc8cd05c22afa072c053015203944d18181804a171446689790e7e0d6417088f881cb247c0548053004a0fec0848dd91b6e1714272897909ae0b5c17082ff157502a6054808f01ca03be029802500ce280c07184a5109e15442d88247096614f41e284cd152a1402072c0a9011e060407281e10282015c10c80ef011e169a077c08f01de04243e442198152023c02980e503c2050402b84d7030220bc10c835b0d5a36b21adc1090f22309a10cc02b011e086408483c30477074c6f5421980a620bc3c88109186a102c11d40e58152023c0c080e5035e050402b8a6900a602a4033808f030203940d781410572089434482191cf61a445e7820f10950ae61d78546843302a4047818101ca06bc0a080ef00ad0396047805300ce20bc0b080e500ae0864726888118990866029882f011e03bc73d81d318b503be2948f18811f014c01280671406119c2ec835b09761f7c12385310fa61ddc482808f092203bc4df41818302014c01280a90b020ae40f084d70432050618a86f70a0a0d040a045818302078402980250152019c501882f01ca160407184a5096627941e284cd1529160626b80a9030207840298067105e039410cc05702123754294869102a2204c33e418180a602a40c08467097624943ef418180a602a4012818104320ae607184a5109e14044f282af8b62091a10cc1810152135c0d78db702a2042416b84cb1c1906be029802506ea1714145847f0a8a20b43d48585055e214a0c0c18109ca268a0c0c0a913460586029802506ea171423f8545105a06bc170821903021612054c2b902c21604307856b0151183e0b08a5b057205840f085c10b02014c012860f09ae038c252851f0a0215444f2806512de006c153887705e1183e3568bad041209f40a882d714f9160615c81610b02264452d8f0f1745170602980250dde20e41e4801b0812147436487388b7f2e940818b908b4f015c0848746815302a45c54581978e39644768da68ad7197c3a28db08aab01345b2418180ca14b4186818102d505860b08a5d11c1058615c8053004a058423386ef0792088420481a90a6e1ce451083c688131024178432184a604d20b0c321057215ac52e85a70b0216fc378855502c236fc33a8dc08aab317c33a8c5c82c3014c01282f106260c342aa83650522058407184a50a3e064425589ed01b211442018e7a82c3058429684a70956036455045bf97a22f4c2e78b8c8b03015c08485808b4f15ac52e82b900a600944d5806512de242400d82a712120582153c053004a038c2528501097e020c1c680ed01a60d040c886f682c3014c032802509d613c435b808301da035406983410dee0a440b08159054e129c4f380a48b032a6c6dd40f180a600942e2897905c20b6c272890901e215f61ac8a5e891f014c01285c512f20b84272805d0ab214bc2cc843f091d15ae52e89a28ac330d43b18c368ab3014c02e802509d613c435b8a870105151e02980250ff914be01282870c1a2652190c053004a0c843d18e468443014c01286ef08ce17142728559055a1664110432180a600941908db50b8a13944bc84d705ae2a92190c2b908de14bc2a384e509ae0c822a3ce6f0a8e3532190c15105ae0b0416282c706421d7c737452f979a21bc0298025179a138e2e28a8288df29fc6e242b9857211bc27184650a5e369c16c87af095627ea297c25b0866074c3c885eb1d361a041e48ea489c711bc15c84e30de2197c6d444e39d12371446a8e5488df0ae4029882f00560dd423784e30cbe309a271c0c70412197c61a446f929a04dc627404d809a054215cc053105e0094138846f07f2138c03484670d1214bc15c843309ea157c1e48fc105e1157e4e88e6e8573315c6268c5d0bfa1a4408d8253057114be1388e691cea1a4439b85fd02360ae645f827905720352271c053105e316c7268e7303a639ea1fcc0530b8a138c0d7806908ce0fe2237c053105e0fec271852f0f2211ba297ce691c92316421685a68a3317f46ab44f584ae096c72344e380a600941ba85c509ca25e447b81af05c2166421f85bf091f26cc261862488df315c41e8c4c81df014c033846f004a119c2ec8431009e154c298865b089e03bc3bb4415802a1fc21e4c3c9082911be3db805288cb095c79f4447901216041e543c99212014c0d485370e7206bc1e48a99094d1056223841484771a4411d445f843a3d3a0d7c053004a06ba223c5b100a600940348467009e154c20c85310eee12444ed84eb097e0f1428c832c882b014c034846709c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1de465241e583ca081e1eb820b10d507960868bb2835b00740d6818283c7395469f83d30f3906be72a8ccf08ba22920d6c2bb132e0a6a0c3c26f10f5060e0f480e70306061c0d0cdab0206350a0c3c53701c6135c0c381a1035a1ee466a41ad8f72164c66841a180da14dc0c6c0e3094e05043f089f7082e0c342bd838f0f01061e47580f10a6e038c26b8593122103c629b84a701c6142c03684c10fc203c20c1cd470303040c6d74141887a005c0cb82851291045e26285b9022e1cd207dc5c70b6d039e44187471b21007672687e7003a2094727401d80da0ddc7288e4b0a6e129c07184d70a161ee4666801d001a039c0f284c101e3222420b40e79c961dd41d5401d803a1fe45e240e5821a0552070c7291839034e35e845904fe06342c440a988522012019c01307ca008400d854f00660f1a04dc20710d500ce2bd89190b3e00ca047c2510d81014e032801b0796034c025c19f10c500ce288859701f5006e029802510a2014c012801b034200cc02580671406006404786f500ae026c08481808137006c0d08053004a012c0338a03003200cc04786f500ae06b404d80a9020a0502054ca051b4a3c2c68b409b8036068402980250096019c501801900662b14047c1af09c9012e00d81a100a6012c00c89f9011e03c400d81a1009616f400c82a3011e16a416384ab0926026c6f587e91bd9026e00c805313f20382047c01b0096006402989f903c6006c02585bd00320a8c2d482c70956014c24989f9011e02a4082809a815336843f48d9e8137346454d8d12811f006c02585bd003216a4167856d00a627e44d582d9020604247788d2c8097006c0d0808f1056023c029801b00960394275839f08c6216c054404b8096006c0478053004a06b42e283e3063a25ac507851f1e61023e019805300360684047809b01ca13ac1cf846310b6039c0c0cdad0f9236ea073c1031ac2197c6a9408f8066014c012801b035a2974047809b01ca135c073816114b615ac6d34161974215545d14141970e296c68a40ef986a2d94615878f184d039e16c810313b9039602984a5130612f41cf409b94ba012a047ca5d00a6009400d81ad05420bc45028305085a13d411a855e8097006c15084088067014c012801b035a068407383e5098212f417d838d1472258c1e2401b813600cc07281e10036120c0f1401b80a600cc07281e1009600940338a03011e03bc00d809b002a050402b826d0306042455c40e5809600cc04780ef0036026c07281811425039607781af1ca6356c73b8e7f0b9e3a02025c053004a00cc0338a03011e03bc04d801102c205040478053004a019c501801100ae0e8c0848105009500ce00d809b00a600941ba8033128a039413681870442283c2148225020637e41c48bb0844b363c1c48b9c84432fcc76a8ed70fae36120f1c9310e35061e1f082b908150396029802506ea00cc4a2809b002227e441c87bf01ca03c60708dee81cb283c21489310dc6368a019c01b013600cc07280f103062ae452d8ac0830739946a58bcb0fae399a078c0e501e208842e040f18136284c00d8a748067026c136401b80a600941e481830066019c0778a0301e206bc00d8225028215642cc84c3087e1fac31285ad0e9e0b344d98603005a061a078c3c901e20d72019c1830792026c019894b05ae03c45098a7b03122b045d840f185a60b0c4a5833d0b8a0bfa019c183013600cc50980f11ba237e43a28bb081e30f240c1805301e2006c4fc8ac281e3014c02e809b030600cc136802501e2242415384eb09e21adc04180ed1e4e034c13c83410dee0c140c884a7095608dc75380d917c103c61e48ac280670f2404d85c501e2078c0198a85021237440a98c3883c703c424741838792026c029882f0be6060c07781610282078c1e48057021236cc6fc8c3905cf082417441e380ae39dc73e888118c1060e2f980e581360fe4054c0a901ca37446d986ab1bf1039655381031b1e1aac6a540a99ce220f4729409b86ea014c01280a903c615a44a283af03c2120c0c1808f01de13c427584d701ca0d74332809b010610fc17383c3077628ec30a8d1f12b605c43e642e783c6023c07783af09ae1ab20f1c411075e03941ac83e105ce078c17b8ba91bd6347c3eb8dec85ef0b6432f86fe83c71044054805306ea00944a283af01ca078c3c88c2b16ca1d1461a41e380a6009417381e309ae038c363851f0ab61b7c1e241e381ca014c0128375015225141d782d90f22078a173c0a900a60d640328909004a0dd44a2841112960ebc0f082d305860cf417382f7114212fc1c680750e4a16021acc411075e07840728053004a0dd4054894506ba102c26b82b907ba07841ae835883c7040c0f14411875e0394029802506ea02a44a2801113f2011c41c840b09ae0f741acc053004a0dd44a2835907871e441ddcc35181e30dc2b084b715aa1fa20f1cc1f0ec630820c0c4f100a60dd42908025128a1714145847f0302078c44c8410875f014c05483af03020eec1f08dbb0786038c29b88a287870f0c45143bb8152014c01283af03020dd44a280e50776040c3c88c2887771e4460943af80a600941ba80a9128a0ebc1dd8a5d06ba102c40d82b989e213ac029802500d2119c41c8a4105721ddc2488a4e877702a41fd84b309ae26ac029802509c50ebe029802506ea) (ReplayFast.packedGroup 6 0x37ba07fc0ff02ea0492126c45d0f1508ee1eb820f10d508de22b887883ff2dfc5b988af1709062e1b980bc82af277c5eb413f8a6e10e428e88d30fc6140a050c5d900c6005c21e842b13c607fc0ab818b027e291c24680a083ff176421e842b02ae15d417841fb8b8a009c30f41bb841e0f643b841af841e19c20cac25307ce274460284270f1e017c6778b7d06e6208a0b7c0270b8a158c18141619f1637620a9c45919f904c6075876681c3289c6f840c7936e37d2055ce9b0ebe2f6203ac4550df9011611d8c30806b2f5c1c48e92800b0014018c0670516008c17f80310b6204c412282eb06221f3c158804105b60c2441f81fa80630bfc033828b004606542a287b105c218343194005804600142e28045136e00c422380751a8e358c6c58d7f006a055429f80c6806b00c46bf8023136e362c5558aaf0b8a0e8c0558d2102a61d343ad888701c20b5c1028d6f02a206f4090847909ce136c1268035084a10847f54075808a219c002804500ea0602063c529060e1a4443c823708a217c413c81bb13fe0dc44ca4075804626dc50c80538eb6012e10280c6808b001401880e5000a06bc083884d00621f44085852300460dd47cf89b70b8a349c3ad888b0cd2054c3a681ed060a1144607856f00960d8a018c04500a5001600280cd072a001600280750062022e0aa81c30c9d01d60028023006201d44db8161011601943db80231bea375c22a816f07fe1c2c619841f04f213f4074824f0b6603440ce88de82c301943db8de91d663b4c27485931da101d6018800500461f744db80750117040c4578d8a80eb1f646f84031804626dc00281070216349c4cc8d1e800b0a6c00280750062022c74883211c65022e31a808b11fa38e2045c08b0dd101d603a808d06ee07fc0b08ea11d0e0f4c0e9886b18d2083c31e416183fe01d4046800506ee0a1c27e839f020a0582143ca35026a38ec62281d31c5107fe03a808d000a08c43ac8a09145204d40b0c78d1c7503560848e3880eb001450b404d809a042c03a404d9a3a041c6f04005800a0134066cde100eb040c6bb404d872a001600280cd011a008c4db804d13e6035403a40ef8206362a06aca2701aa13a464581d31d7903562c98a1e80eb375c61981d31be10136046804d00ea0232066c08d000a008c066810b004627cc0838d23181e074c68d40cd936e0eb2002c08d12720014026807582060e7a026cdf11b961e3c5d54005927228240468023136e001408580ef00ea023426f8161009a1fe46e640759a4e37443d98dfa800b24e45048023136e00142d880750b2e131c196865302160d646fc8bb10f1e3742002c5b9004626dc034880f12f2001417082db0afa0d7c14381ff056a03542348461080e0d8406683990b2e1a8436243ad820e042c5c38d1b092e1e221d5c4f90e990d762dc835c873f16740638d62872b042c480438d93c235aa1c5cb931af21e3c6af435d898e0e6203ac06900ea11a4444843b083501d60348075087610621acc4df0c6d07de1e983d517dd03c600d80f104a106060468181003606820cfc0270b8a047c2ec82490a960514141846b129e3ebc18788b08117149c54b4053804e26dc2e28839090a119c03481bb12f214342c284fb0a5e13742b981f7082d011601389b700ca0dd47cf85c5090a119c0dd80530a1a011427d8535033e01d40458166856f007c4f94031811a00c20e3c0270b8a071c15b8422867b019c01285d908ce013c218841d10ba2924280838b10710bc600b842b0a8211d20d1c533156502360d183a3011a00720c3c81d0c36215a046c187011a060407382f119a60cf473182e51b5a132c561433d918236b2178c18101ce17644f787df0a6e147c182858705e20c762e182e50d6221cc28d889f1039023607385e9011a398c72d8dad09d2164c73042ff8516091c26584d310a616c417080cb0a890bde035831509a614142d142f19116200a108c211022f176408b40bd802e02f2108c3a30b7213140a588cf149a016c29884ff0a1e0cb2080c10902a902362ec806f0492008c407828b0422224c0f882eb0f9e1184158808d0202225c02042d9895a1eba166c1f104ee152a15cc5d900de0d4c1af829705d50a9e461861709b1039e0738a64854310a4240428585ca07a62a682c481cf039c0d1c1930301039e0f480e70302068c13683a30d520a1408487b909ae13a407184a51c12282c00e428584fe1f146c8426d80da14dc25380e30956135c13640e78346060414280e68537008c4db42858a6e038c26b84a7095601a4136c385075a107c228841684a314dc25380e30a1613fc2bd8818846b0cac0b241a3830e244206dc003000225ec0d180da844b13cc2fb41878302064c0c34221877e13fc2bf8166841726dc35882750b860b94217881d05fa0b520c3c18703d106be08381ae83cb1a042f341e38a6e052a0c3c187030306042a141af821634520c0c107030106b60998792831b11741ca4187874603c4073418388ba26920a0c063028103c6036853701e20632018c8751cbd00760c1801d020e351200ec183035a1d840d6818310fa06b400e8183006206bc0c388950d4e0f4c3ce8d28830f08c40c341af931a082c3538bb2806300740d6818303ca06bc0f185d900d200c20d7c1af00de1764018c031112907960f28231044211744c442218aca)) (q (ReplayFast.packedGroup 6 0x28341268bda824b265c75140bb9382026c4e6408b806602ec045812505ea3b32092c027017b26dc077408b817a04947668e9105ca022a092c027136e3a8c0cf89c08177277c05d404384fe009c2e28043075502ee0928e91049217640848e3300aa07c42a5853505061b2c125830f017504962e28125033e2752092c157004e042430f8e1c817b17142e18ecc806702f44ef803305ca0b041638a0d02162dcc3af8cb2806700cc00b80bd13be042c65b8935196502f63598033002e02f404d8a0d08ba042c3c58ba2817b00cc085810d020e02f43dc84df1ad102f622e80bd0bb207c413c870b1a4d02f63dc84df1a7502ee02081c105b60b1c7d740558bb207c405d894f097500ce01989b7004e21c417282c5060a0b044db8027000e170c40e82fd017a09242ec805480671acc08580331bce277c019810b1b8e176412387df1b320c144464033821600cc517404389ae1bec3854033804e171400b897905ae1a443ad8151040a135c0de83630cb211441e685f50bc20e0200bc01710da005c1008033002e05e2019c0170066010c67981251bae026c0508e86824b3af43dc84e91bad010e00b82010066005c021809b050a1bac6e2409b85ca170c045c06f0492176440e82c1058a0bf402ac289047a07f2021c033002e041c6b9845d021a1c2c697823304f2357418a84f6802f00cc04d8017141a022c0218a37003e004c02a83a31a1e049414c8d0308aa32c41d184e908a62712092cce904a628dc6588d0f074613a422988b313c609c2021ca0d0116007c009805506e60e8c095829900860ac422b83a308a604240aa83b1145209c44548125114d04ae045801f002622e40958109008504ae4ef8e1c824b13a44bf408b803e0dcc0098fad011633140e188311a05022e00f837300263eb40a3808b02a9048626b8916816b0b9437384d7025a04840958917029e1e1a045c109046e37a200bc0170136022c5c08ce90f1e342a045c0330136005c021808b05ca0b14182858917b6358c3bd8ea08117277c04540a184fe117405a87b881172304751404393be372a00bc09b00660e8c05080171a06010c68788af1961005e1d1804301161a1c00b8bab1bd21e7c1278c32802f1a1c4608bf91da61e7c38080171915028604d8033074602840b78043024a162a0b7c5d900de0c542a581f104ee1c5c187832f1f5e21043d34125824a37c40b78baa824b04244608e3e8137026c01981af141a04941528013003e015408681550e521cf41388308824b2834152810b02ea0492184c3a308a6042c65b8cb30bfa137c45942a5803e278c009801f1172042c086850903820b1c161830513fa36520d7c09b0026007c1b98fad01ca026c0a3c01f0549026e04d8033035e051a17fcd050ff22dfa0d7c1af05fe042c659878f16e50bfe5bc8ca909c21fe467541af850a042c6e68ba302df0f5c41941478136051c349810b13be37420a3c6b3030600ca04dc0330746010c019810b020e349c26f87b912b22dc41eb8c9c80972df45468be88087170c0a3403380961a8c02582eb0096272c013809b0d0a00cc0218b811962342c1078a01181204243948cc4808705bc16b89cb021632cc65b8b730d22083c0d781bf196a0b1c2dc867e8067009c2e2803307ca153c4f180428137272c17f870d1396009c2e2810b196632dc5b9861f041e026c65742ff8b8a29cc01942eb99e608060858caa82c3040c64d4157821238ca04cc70b080609e404c88bc817b042c2c48dc6809702f4025816102ae277c74841578eda0b9450682c10402055a0b0c5c3028e0baa05ec04b017a05847558a8d1d59058605e804b02c207347618e910b9a3b320e6ca8d0f95058605e804b02c23b2c76183211d99058605e804b039a05845468ec8839b0dcc00f80131f5a03920b0c04b017a2a347628be902c2083c3c280610496046c13c87f510a622f20b0cec517d2073463c40bd80960bac05e8161003e004c45c82ff1d22221471942ff82160bfc15b86c285ff1b046e34161817a05847658e910f1e2faa0b0c0bd020e0e2a05ec06f06ee02f441180a118f63b2c0e68bea817b01bc1bb8823021602f42a58de3174e092c3c240bd821a3662025c027136e012c05e816105fe3acc75e85cd1d0d0bfe0858dc5139e37520b0c16105fe3b4c4e78ea285ff058417f8dcb139e37a217fc161004e0bfc2e689d485ff3a6404781090612320a0b0c2ff004e042c0b0810d06131ca40aa40bd809602f40bc8eb31d7a1d6c22c86bd040a1c2c44d81bd038f09e4125885282f3042c5468dd4817b012c0138375038e0c247698179085a02f46454309861237a46f8832188b224a2184c75b040a04240df81bd02aa0b1c12581ed9f5e07b442941c78096071c17fc10b151a37ba0e3c04b0216009c1ba80bd02c31d6c10282e9151a30c2025c0270b8a071c4e581611d7a187c3ad804b1d0d05860e381610216377410d8dd882c3042c6e280270b8a047c0a2827908a205820e3c9df004e17144e58447038e278c17f830904e23a847518a290d2217f445f4309833e047c13c8309021237c408d8df4861338ec08d8e3e85ff272c2e2802713c6217c0858c2b0066373412d878517450bc62928dde85d7219475642b193be3a6214dc6810bc90a2e24088ff0866301a143c4570df9093e00b870082eb115c24e41258306) (ReplayFast.packedGroup 6 0xcc05e80170176031c02181931a0a341c12985fd03c9031e02b81030386326205dc0170066006c67d8d0119fe2a6c0ca80568133026405d80c7006632a40198017003632b465b84550e1609e443c86fd00ae2ff4021831509a6099c4f540c7806632ba05dc099014300cc00b80bb0db5026601980170142031c04c80d5115e33b206ac01701a7249c04540998036026467240c781420fec5618016814300cc00b80a1017a339c68484e90d22054416b82c509960c1449f86790d02341a05ec017015602ee00d814101e102ae01981f88143006c67d808f9a0224b46724043803624244af814b119e14cc27f859f0ab6112c1ae40338156005c050804300660a1404787b909ae038c28f86bd046637ba047c01b011d02ae00b80a1008600cc05e80ab05ca132c04d8dc88157010c0198017014202f43dc84d701c6147c0458dc907fa3742045c0e30a6612942a883150996134c03580ab05c21e9c4d9808b02c902ae18a84cb09a601ac28287a7046a0b52050c0a100970b9416286b1058e170c13a881d05fa012c19f8289062d02860508043006622141198da28143005c0198043014205543bf86b88143010c00b80bb09ae038c28f84130fbe0c14445871a8087010c0508032811f01b429b837d099a15340b640438066005c02186b105ca2834163808f016a135c084805709961b9c05540b585ca295c162409b8d62170c172881d05fa09d405a892a811f005c02182e5058a1ac416382750136011418b833f009707bc0fe40458d62144c2e1801b0a6e04bc339804b0f02050444e40438066005c0218045018e023c0c98e9e811f0c5426584d300d61414170812f01a6135c07185330f4e023c0b240d38dce1ffa063c101008b00cc00b8045017b14dc07184d70f7101160218033008a042422e83a907a6390a05dc7b90065011602188f1002e1f7c18289ef0a3e00cc0848e2f04221f92021c8c10067005c02180bb017a0dec01983fb08b221e402b80c7008902ee02180bd00660fec00b810900ae0dec06380ba808700cc00b80d30086035205ec017017a0394077820b008903be00d8dd281cb02f4019801701a6035600d88cb1b8d034e00b809900660fec00b8ab100ad02f601983fb002e010c0848057017a006c75880c78d62170c28986bf009502f600b820b0177006c0818d7c808700cc00b80430132232c00d81031abd026603583150996134c097850505c2023c0d1816a811f0cac020808b89922272021c01700660fec5614033802e006c0198ddf0086023a022c01b1bcd010e00d892d13be371a019c017003601140198ec90d6228341638be90ebe3b12019c04500860dec00b801b006606a429b806d094e12ac025890f0115012e07184a70a1604bc35882e5103a187426a40338036012c01982f501a901160218017008a277c00d892d0c5a00cc29b806d094e243c255808b83a2105a021c0170036010c0458ddf002e023e047805300360bd46f3408f803627bc3ef85d90b0e0c746f3408b8086005c00d8ddf002e006c49680531ba6005c00d8141011e30ba029c01b1b8d010e00b801b0086014c755820b1d91014e00b804b00a60264084808a813306a429b84a701321ac413a82e5103a0bf405ac61d05a9026629b84a700da006c758890f0fc2105a045c01b05ea38e2029c01b1d06082c74b404b82121f7c4f785870a6e006c0f082231c72016c35882e5030d010e00b8043008b006c0818d74808718b400d892d008614dc036837d121e105c266832502da3a0c18289fc808724b400d8033021238940a0808f188500ce00d81091c35005e02280171962005c0228160802f010c0228033002e0b946f488f502aa1ac4265851301a6372a00bc0450086005c6fa4043806601140218017009603bc17285c30746069450680b480973b4c17281e91d32132c0804017802e00cc022804b09de37a2025c8c100870114021804b1d9a378417281091c66132c162854d1d21012e01389b7008a010c6fa80270086011405e4043808a010c6f080270b8a005c01980450086248c6f44043808a00cc021804b02a6173404c8e908097010c55a8016808701140198ec30eb6081408481bd037e055412582c703da010c74c40458d66012c522804b002e00cc0228a0d021609345d440458096011401986eb1bdd012e019804b136e009c0e6404b808a042c51740458306277c02285c50c6a171401982af02aa042c1784045809601140858dc7003e005c01983751b92043453c8155076230aa022c04b002e00cc085808b008a005c00f8922808b005c1ba881100660112025c033002e042c025805300660abc072408b89de377a025c10b0066005c02580539b9237345d184590806126c06c404b8066005c029804b151a06ec7624053802e00cc1bd80270406135c27c837f120608ac2548faf01c900ce045803300a6343c1728a0d05822e04163875f1a15014e019808b1962022c019805319fa031c00b4053811600cc0138053136e343a029c0330116005c05d805319d102ee05d8cfd013632c468780c789d2164c68540bb8bb21714013811f028a18e413c84510e16343a045c0bb011600cc00b845d114a37c205dc08b006602ec6f08033004e031a05dc9df0066022c05d80331b9502ee0fd8de0811700cc00b808b118202ec14280ee8177230405d81250136))) (q (q (ReplayFast.packedGroup 6 0x52205cc09100f2182405283fb014f23ec12e40a580ae1852048c1a5012201e408280a5129616ec16982d7058615a41888567108e010412f847d10fd024603c805700520244053810518361eec6c040a787f61824082825d09ae22042c98c1e812301e4048810500ae35b2048c3fb0c12249c12e4079817601e4008801b0122029c05c8615063209bc66040b9803638942f98e371a6212dc01482df1885029e03c8091123e29bc30a8011063209bc3a983d3198d024604881a4814b0424692409180f200440148349012204143a9826f07a632743c883191b0102460828751183d01e603c80910036235a048c1a500f301e404886a50171024648f80798692042408286a5170d00d608488d08053078400a803500be00cc01485bd0546141c2d484bd059e0b2c03c819f06820c4c0b6853307da1b940414079802a024409f80790067017c00a8687062a15a41c384cb115a05841a2804080530054023803505760de401484fd02be065c29b801b006602947478d5f12763a52052c119028900a601a82bb002a011c00d8029032e14dc0528e8f1abe3a5449d8e82814b0aec0bc8d5d17aa371401c8e888053005402381e1006a25d400d8029112206bc13480d701d614dc2968195088a0b5c07680a4806b005401a85bd0b520b3c16581a3025a09940308a4b03161a7401d82b500821cb4188828d115900d600a81e1006a018c09681390fbe0994449871705960c4414a88ab052d00d600a8047006a04b409c826500c20b3c3b381a304ba068407a80a709da13cc36b4145828a3a6a019ce831d1a3a146e2803319c504c66b0877f192504b615d80bb8826040c0848d2c806b00d400a8047034102566af81031b8d00d6448801b0576005402381e104ba135c01a82c505860b8c16781310052280c03081a8806b224400a804704ba13b433681e1006a04e4188830b04ca018415e813103461d9c05380bb012900d615d846f003604b401a8e8e8353006c23781a9176e1e2470d41a98212104a045c0150b7a022c151415f802a011c1bc84fd14a61c7402f801b112204f40d7826902be0b0c167819f0082072c07980a3035201620afc30d02be01040798f80837b3bac67841af85c6061a0d6ccf519ee25a467c41a98ab60fba0d2c01b0e3d068e2e584768343065c00d89b504b9065e25386e1013102967c0817d111e0292075c7051f2605f40758040832b0b1423d815f119105fe00d890a82b70b5c77840d7802a0de44a28047094e1c7437081270aba02643be8704814b05fc02e80a3014a1114253848702b6035a07dc5db01f504c602e801504d204c402040f1832a040c0cb40a58dba02947c0880d1f25029612e83f10e32049c05240a18b7a02762d482c7054612ac3874091803600a44ba4079802a16f42d482cb059e0a8c25e850700ba0244020826901d609cc3b38079055202842fb84cd0af6035a048c0150b7a16a416782a3097a006c1bc835712a209cc04883f101e202842ed85b70b8e0b8c279897c81230d0402e85bd002a0a8c25e884906260684048809d086e028406b8489073906861a083130a663ea20cfc04104d2117a0cbcd7b144618620cac70f1bc9061e18982c481bb302c0498c4680ff35d40918c1880070004001865d085a1bf413c80dd00fd04be00c849282331dfc097405183b60da408c8050830737243bf8ca882f31a943a88bdc82eb299c662416f998a311471982870c29059617c8e3281df03bc63d416184be076c15482428273105413280610b4216b40eb8139048a0b0417989a90899055e06c8cb282a72e9c06c8de28297121c23641478f5e30120a2cdc9142a3a7a01ac427006905064ab8d04825f08fc675412d825a1a940c98bd8825b064c742412b9d0a09bc678412584d2076a08fc653137903c602e84410e7503be6448565181103962ec82cc81ab253467540d396de2fdc3978bec818f07740ed82c7049620a205ec01b067902160098084817716c43fd40b5919a10d2055c2170451028600d84428137006c48c409980360df204bc05d07d1023e4668abe811710f40cb4005800a005a02bc9ef0fbe147c38a404b85ae0afa022c6730f01010e04681a0807b13a43fc403389d21b9a00bc181002e00f435882c7141a00cc00d804b002e00cc01e8a0d016a135c021804501360bfa025cb7d0ebe33fa021c04b007b005c02b80430066022c01e80bb011e32bc3c8809701422ff2047c08f0175022e04580170066010c02b803d0132023c0558d090f22025c60680c5170902ae27486a5077207fc37880c5180d023e67885dd19f1022e019801700ae023c654808b196d023e00b801b0066010c02b803d011e02ac05e8d0901a633b205ec01b09d2164c2f781f48157005c019805700363404672808b89961c94045408f99de33c467c845503ea32aa01ec01b0e6614dc036868901c6129c255850b0442094448782b7007a0bec20f809d011e0e1467c8cab192a2dec34882530359023e2ec808f19c61a945bc40578066005c0558057017a02ac0218033002e006c6558cad0de21a945fe82b716e502f600b8033015602f402bc0570176070c65740bd995224b465b408f8036023a050c0c516e5010e0198043196e005c0198043014202f42ee8cae817b010c01980170177006c65640a18086028204cc0170066006c36940438132) (ReplayFast.packedGroup 6 0x185469a893b1c7900b60358038804b009402380070b7a1a1c48a4025804a011c003802d0bb20e4c0148915008e1dcc03f856900820c4412a824b0bb20e4c014809307b60f0414a8279000e06cc03b808502c6107c2ec8393142e03bc0488f0911e5024671f88351b3900b6012807f008e00b42068569040a067c18888ad04f2079a016c025008e001c014802d113600a4003876518e63cc475940858c9a024415f402d800e011c016802900fe025443089650109025650b80a6805b004402383730ed100a63b9802d091500960148a170049024e2b4889309ee097c1764029808e012c4cb80288097005413280610ad2012c2d686870e9e091409c88ab0171012e030856904ca00541c3840d00661d9c15a80410622259c4564029804a00a4023804b0d0e1d92025c0250052011c025876500d701ac13c8f15099501ae18a81cf10a5012e023876500730c54035848b02c200b62b48315099614144c94029808e07842de8095000e16f400c8039005a1c0c023803f059e00a40498a16805b16f400c804704c6001c01c803f0052024c1258107021a304469c872f0c2900960238007004a00b413281b111262f9413c881f1d7500b602380250bb2001c0168d6f020a38a418a848b0a9607c413c834b03d6231c025402d800e011c2de8163083e06c412580a1005a078400c80a4805b001c02381b104be092c0b1841f0ad217641658041062213dc13c802d103e32243cd8d0a814313645fb4025800e21b42de804703c2009404ac0a10829009600c85bd03c200940524093862a02a2012c007012a011c0f0809304e608144a882a910a603340678067004a1832067c8f502e902a6035816a8127001c12580d30126011c16582cf04be010418888070311029e47a816e812b00642de81e1012a029620284b505e60b0204ac007008e078405080948127024c64440a1859e00642de840d04ca01844a882b500661d9a04ac095040e3b4403a8c88812b2fb403a8b6e81273b443978ed8808f011c083804705762132023c2bb008d02461e7872a8113165c28a8647044d01de01080110b7a02241f2823110c201dc0da851710aa03f2043c0a9181d01fe165821e80a7041c024c10b1a45011e00388c4808b00642de87db065600a201fc69f0a7100e62678087074100a61c783910741001e014803f0122001c18a848b0a0a0d04266804104be214c14a81a6800f00fc0488029003600e402380450a6e01b407184a712e227dc2b384ab071e059c12c8251000e029c0248e830f5e3192024c4a705f6006c38e8127082e033c2328c7f183230bc5b6868104fa04cc3cb40458072006c0228d5f0206014a022c01b005200e402380490be601fc02280930f06129a049c0290072011c024803f0022024c25580d6808b3b1c0228d74800f02440d788910082087417d838f0022001a022c0b118f1001e049801b01c6011428580070f55012601c801b008e00a404a84a70a3e01247418e8f1f46319203fceab18e2048c75740498072011c01f80910ace0254113801b00520e3402480a1096e01fa04ac0390036029404a40d7803609bc0a38cee8093006c02440a5807e024425585670072011c050894b0b760b4c05289d6814300a400d838d014201260248d7a814301fc08181528093040c6f240478b7a00642d482c70546011c01c801b095603c201cc03f007216f400c82a30982028429b806d0fc2038c1ce8049082d028605080390b7a00642d482c7054612ac023870f01ad03760818dce814307841bc801b014200e42de80fa814300fc01c85bd00320a8c17d80a1012216f400c85a9059606bc02082a3098221541f5822507d902862de80190b520b1c151804702b612ac4be84d70e1e02843fc8d8d020637da050cb9b02062eba01cc03f012200a400d80390a6e01b4071856704a20284053c94b05a619144de4039807200a400d837903c20aec05380dd0b7603ea06ece8b1d3a1f5463640a7857600e401f8091014e035e6e781031acd02ee21685c90801029e4a582d3014b16ec1bc85670bb626f432185b6807300fc30480390a6e01b4050c0e30e3a135c093829d082d00e601f803908de02940088093014100e601f8143005200e413780a50022024c14580dd0f223412052c6a50ea60f4c0fb893b173100e601f8029014a004401c40a584de00e404981bd02561724601403986b629dc0918b6b182e00e461640a18262040c0c14091859e169201fc03f0036235c01f81a480b731f43f48c80807f016c01f80190b7a16a416382a30956011c387898e80b700fc2de801905460284048806f13de016c2f68a468123024401f8019008e04143538d66813b006404e40a1807e00640238091038601e2048c03f0032028203cc1051b0500fe00d8091007e34c47128029188601e45dd85f3016238da03cc03f0036024403c80a50c2a1f7c4f781b70bb20c1428f88c31c6e252c2dd82d310fe155c52c86430661029601f801b012238940148c4308520e2471a403f812201e40148379007e00443b485f3014a029c3ef89ef060a147c461898e81730b2c02040a78176185405383d31501029665f8e2d0efe029201fc09100f2006c05c87c301ae01bc2ec803e81af02e404880c30c2902ee30a8c4905423902053c609014d02e60488079177238ac1eb80b91c5a0b4c2b48567023e)) (q (ReplayFast.packedGroup 6 0x15dc00d80330b2a00e41fd81bf003900e626284a509ae1fe44958d808067131425384a50ae616e4217801b136e13fc3f589870a1e189c1688646805736f408489971c21003e39989aa801735640818dc0801313f40048379004900261bc80330012002c4d3837900662892005c3790066025a004c2bb001216d4123837506ee002c007845908ba3a3a007c2bb06ea0ddc366400b8b6a091c15d800906f20dd41bb800b19ce339424e8ce88017002401e837506ee0a640574009807a00241ba800b06ee003c0748f2901a2160c039803906ca002401e800b01d203440ce8f2908a20de4019800f00e200ac161880b0196028c20f85b5048e0de41ba83770082024c04bc10b134d024e15d88ba8083010415d81ab1d222294750404187fe39e201cc009007a002c07480d1033a003c04982c30a0a01040be83290071024e004803d001603a40688f290b060dd41bb800f00e705640a58096807b16d41238379006600f4148803d0b6a091c1bc8033001e01cc1478041061a05f4383803880e7002400782a901e61e6201ec345030d00ce2d785b306de0012017c03300e61ac4049869b005e00f4351409382161a6a039c0330d3600bc351809305ca01ca049c01700661a6c01786a300e6021e16782d310ae02a41624073821600f65c08d0b007a343a019c017003f2334008801f042e00cc167879901262334170845b07be0102019c8cd014a0b0419c80b705c209a2017c017005e16f42dd84a10e120b84039808700660302043c8cd094609a419c4033805e005c4e585bb0b7a1714013809b0b3e005c05f898b05d6042c0194073805e128417080170b761c242de89cb004e233416382cf03aa072c020899505561e6405a402f802e272c2e2836f010e1c2401782c700e602d605a80c199622dcc65584b102ad02d606380b50e121fa43418681035901ce00b827b0c0e0f3410280730182175c5c182ef193903065c282ef194100be00b802f0c0e081413d83cd010e1c244e580730182175c063c10b1a1d030600b89cb010e1c24017827b079a181c1028073016b042c6854073996e175c659402f805e092c00b80870e12233403982e104d20bac05a810b05b22ff205ac7090bbe1362039c02f002e009c1bf81c503e500be00b88cd1396021c0ec8667042617141b781df002a03e4102870309a21c2401382c1058604ec16b82e10d160304193860b0136167c05a802f0b2e113a017c5c5004e026c0178659079a01ca05ac709016a19c467a40738d060e0a017c4d10e12143454486830d0201cc0178b6081370fd43fb809a810f272c01385c5119a0b4c06380871142188c22487f2818f05743508658817316f405c40bf84d6009c2e282ad08e6163c32883f4816b005c05a8cf88173006406340a78d76090a048c2110f5a134c41340558122236c003818100aa082446e40558122236c05380d300a9029e04888db000e060415d80bf19d6324c3d287088123005c04880190b7a16a415184ab058e02e438787088123024446d8017119a02e438480cf01ae0b041628351014e1ad43528383096e2dc2053c09111b6035c1628017119a0b041a880cf066a33d45bd87f90242029a06bc0cf0122236c05c870905ae0b9406b8cf519561b4467c40d78122236c17282d7019e035c65988371a21035e04888db01720b94067870907a608e464685ff1941033e00d87268173005c05f82191295024600d80b9019e198400381810036024467f40cf8172001c0c080cf19ea0824069890d019f035c13680c3019d035e0038181026e1c4a069c00703021eb426940cf800e060409b8d04819b16e446784c5062a012a05fc0bd0172236a05ec0170b760b4c19a82c3137a0e6c31340b9800e060415d813719d502c64a582d30b4a0b9401440a9869a0d0c34c81fc814f33e467a83d70bfe32aa052c21710290286018809f839215a44668a3c812b265c05e404f80ce154c233804f132e107429d8a490af202fc26e409386a20b12018c031002d021e2de80868123298c26940898216267a043c3310e0502166aa807f820636f203ec25b135901de4bb8c9680d714dc0cb4035806a34740828d9880c3001c0c0405d82ee12e202ac1f90db5009650b8024808720f4021404b858a0b0c32282d10ace1882023c0491b0d00ee33184bf0c4100e602e809e805b005409240259386286a003c025008e0b4c2698a17000d00a616982c3129616ec0164007800e011c012802905a6134c4a582d7143a0624483402d93ae0e6c323859712d900a616985bb00221dcc03f81df04c60cc40208089062205ec3354025808e001c01280290d0e012c01d4029808e00e43b9807f005200b42b48711008100ee50b88f500ed00a60238039005200441328061072610342b485b50ece00ec54540338d06177c1c24029806600a201cc025008e001c025803900d6015403e810d020e34e416c8c1080fb01dc0828d89183a2e5c64d80df086601f40a682a680ef311469a80b11c7901562ec848b0a9607c41a588c71f5e1e9c29a805480d7011c01c85d900de0094003806b017a01dc05e85d900de041c0868b8905f234c203bc077020a2e5c17c8d7680ef05945de406b808e265c01cc047009600b60128007005a00e4085806a805b011c025802c80d700e4083810d010e185201cc039020a35fc4408c1c8073) (q (ReplayFast.packedGroup 6 0x840098015037200ac00b8041006601740338e8c80bb0054010802b00ba06e40378041002e004c2fe823b00be018c6338c6f0d2211542fa40638bfa096c0f2405f802608c45b487c7171d01760dc8017008200cc0098e8b00de31b403e8e9d046208ec04b40338372004c00d8379003a3a346ae823b17aa25cc004807d04b609c474282510d1238640c2869102e21ed2015c013005611bc009801d01ba00ca027c01300bd00ae015804f00262ab2027c0130412299c027402b80260de40158e69041208ec17489728057004c02e806305ce01f440d82310055018e62b82091612305202ec009002604dc015c23b17990086009801506f23a24010802b011a01740388a09129a296c737405d802600747528c6b0f8e3592015c013000e00647378a09101e31ac03a8e9a8043004c00a8e8919d6008407387c10032004c3dc870109ae3a6c28e859a8043004c675801d1d4a3594164870f13021ee200ac01300ba1d4400a80211d363734084826d1c3d00860098379084e1d2418d80d4802b0aec3a88aa300f21d4402e8015002e0de4004802102061a944ae40218d4a2eb200ac37b00f201041bc803b00aa290c00a80c500d6008200ac07914860dec020819700560de401d80150342018c15b852b01fe107c04084d711de1292040c7b900a901e63a8805d13e901de41e808c80bb01dc12b805d0866136203bc081086601dc24080788103129c21988ee80bb10cc4778433070201741e98077094e01e628f8fa300263a6c29b8e1e80bb10cc12b80810f5e01dc24c87ef063e10cc1c083d1022a152402e40778212004c0828d19060e1d2a037ca09002d019e0098e890d223a2c300865505ae18dc16084d7058e28cc2524061802611ba02dc05b18fd01064db82e50d62021c020405980360fda02bc5910de5013e5848c9280931a64016403b80462512019c013012500863bf81f70ea5004e0198021001e004c1fd8007003600ec36781548077134c16380470042003c00d8f3d1bc500e626984cb058e0b5c0e081c703d500ce0c980128043040c01c4013804201240078007011a003c02780a10026015c1048bee802700cc0098d6d02060162009c0590076003c003837900261da404d810080b337ac09b800e80af2c245ca40338066083402740338066013e007803b000e013c26982c706ce2fc404d80090f2a321a027c03b001e001c03c81548077003c02481371b0200ec76a804f031a0152027cd81001e001c033804f020a0c540aa404f8586141416382d1052a029a01dc01d001e001c16e813d020a0554343831509a6132c48481af1286297c16382d105ae159c79e81bf06ce00ec102808306f23ad45f780f700b20f343a08f3b02810126024801b125d01262ec8247003600d2023c061001d008600780070302012400d85d9001e001c0f0804704820084418804f057201da023c0390092003c023801b00de176404a83b300ae041c5de407781ca0092024c5d9048e012401a4057801e078415c85d9000e152c0f880e504c2238c14b40498072003c003808d020a1764123800f026e0c02023c1050073011c01c808f1b0d011e04780488073006c0478d79008e023c6c080c30072023c6b8404793de14dc04780468067028c01c801b013e35ac01980571ae900ce00d800f06f21e4460c807700663cea04fc039013e015c0c98d6c813f003c00381810c12028c0478057013e23fc5ca8c1b0012026c68f810906d9027e12d84330f5e070430885ea8073027c007808f000e060460f803900ce1edc3b58b988073023c01c8c9c813f003c00d808f013e0a046bc845d0e163cec3dc8d8f05ae135c4be409f801e001c0c0808f00e2027a051c00f000e0604050ca5b001d027e1bc800f193a296c4ae408f801e001c09b81808073003c79d80331b0200e4023c6311a6d00e62ec8733008d00ce14084590ede17ec43c8669025215c419b8199021e1b62018c3bd100100ae2c8859f02fd003e015800f011e0b8418882c4805700c4007c00f0066041c03f800f8036236401c80a100561764007402b813e0284015409f8932028c04f800481471f7c18a872280030004075403d86aa00f2017c055005d026e00b82f6812f2f7c00e8bd4812700746b3405f80be39a2048c5830afe0d8a02fc01d0015003673b822d0d22024412b8c591486005400586810cf219dc1828307045e147c706805f02da05ac1a783330e62244c00680c90525024673b86910122002c34086c1026a236c70686790cee0194182851f02da067437b409185a6281a039cedd1d7a2fe43d08d8a8097163408e40418046005a01ec353068e0ed201cc193103500ce6aa810b1a2d007600e8033022e033401e403380720b4426284a50b7200ca00ec4c500720b4425285b9085e00744db80338fd6261c323401d898a00e416884a50b720dcc2b386210fd619042db85db098a12942dc803905a2159c3f584a7009606441b986210c8216dc31f850f0aee053c00e84930ae6078c2078735087618ac1cc80db092a00ca01ec4c5094e12942b98577003624fc2d5853d093e246a019c0550166044c056401d80720b1c00e80328073131425385b90c520fcc16140338aee257c5b1812f171600cc01886f1171d00ce09785771716006c5c98b8d0b2a0aec0488b8e803b04bc00d801d1af21d7c6a1401d825e) (ReplayFast.packedGroup 6 0x84009800300020012001c1b9000606040038009011200040038085001300540048a09001607a401740098002001400f8001001600142de800d0012006c162400d801a042c0208026801b00040128001000a00641b9891d001600341818009003a00ac3fc8041005e125c0838022801b0054018800b800200141b9800b00322474008400b801e000400285bd00160b840068017008a00440008005003224cc2de801b00da05a401f85730aea0d8a005c00b0002007c002400b8002002400285bd00820b84017800d0016008c013c02b0002007408183d70bfe362a011c001002a37c45d58d2118660f5c06f8257006e044403d400b80020024085801d0056041c24b87f880070604011802900160004004801f0082000c00e83d5070612bc08585ff00e5000e001801080170604011802900020054005801f0066009c12b8433005a27445fa402d87b200aa013c02706ea007c0058033005a00045b783d9191100ce00587410002009c1ba80110df222da016c6f90021002e00f810702162e1c000800b005a00aa018c2790e4100b625780d88057000402980e0805328ac000886c804706040118181000e0222011c001000e3554000800700fd008615d8014803b000447288e6802b0054007c0470002009401c800e8037181c10a8213004e171400c86ed006225841db4017804e1714048803d034d005645d80011189004e0448001010900460008024801b23341cb82cf0091002e16982c3008202ac43f832300510026000804c8007000405880048003006c000800905762364000800d00aa0104001800b003216f415184ab0b520b1c004801d0036004402d808b002a004c4e78ec6802b000c005801b000200642de85a9058e007402082a30956004402d808b001a015400489cf1d89004e001800b0036000400c85bd0b520b1c00e8041054612ac008805b0116003402a80090fd2273c7644011801a015455b8008801b002c01980028017006c021800980360004001801d00261a347498e95001239ac0038e570f4a357a004c01d0036004c74a80411d2e19544e382050ba20f34004801700de395c63286c3041e26b402f8e8e801309cc0c786568007006c005804100060024000800d00aa005c13f88cd0b12273c18282c3058a3ddc167868b005a16b401a87331d92046c762400d8036002c001800906f200ec02140038036002c02080090002000c02a800d18fa086c640400d8006015455b80088007006c0058041001200041bc868900220cec006891d00ca005428f80030956129402b86030046008400d87911d8a3b242fe84330d2226e2011c01b1d5602ec63840038012000400d80231d56000c63840238002006c3d780219e3231e200ac01b094e038c4fb80990a160884186804a801b002c02080090002006c00a851f094e12ac0068eb11c4a2a6c755400d8002006c00685290f5e31e200ac01b00420034183888b19023cc4764400d80360032008c041003601a4407825112e2005428f801100433ac454b8e248023006c008888b060e00360068e348023006c0088ece802b010404c40118036004c0068307026a095c3618c8100221a445b686790bc60e22006cc4304ae10cc4e8400b8012000400d82bb11b10026000801b00263a4c0048055001639ac2388007163a0602005c0090002004c00d8e831d26005c0058c65086602f414d8e948017004c00d80411d2e3a0c5218e951abe1a0432a84b70c250026000801b00263a4c741868d06f2002c632800917ae0034735803b0376395a006c01300363a4c5eb83d90ba9002e000801300363a4c038800b1cd6001c72b86c3053d002e00d800100263a0c21980711d26008c0e983891cae002c5eb4001800201040068021002a00ac02a827f08ba0daa015c001001a008400b8055003216f42d482cf04fe1c8436082e104961a2c139400d800200ac0068033808228240118379003216f4005880f123a0a8c019859113ca0262019c5bd00320a8c26080590896195a015c001004200541bc8041001a00ec0158ebf18ee35cc2fe825703ca041476080b11c5d00ae00a802100020104344800d06f200ec011800b003605cc19a802b18ea35c405d81051d6a0944715402b8d2217f42fa802b074a0f5c0a88a9d17ce0b5c4a5402b8bfa1a442ff886b1342267410286550c0a0acc43f8dda801b01dc010400b919a004c0088217016e04f4028400180420054005802b0066013c02e8e750bfa0de4006868103ca22442f2824b04ae36dc20f8c590212251470681af0001017601985bd013a002a027c0330056005401088db08ba09fc2fc83a90d820f3449e82570bfa206c73a894118b900ce010808d04a600ac005808d03ca3e7428c400b802a00ac005801d134500ae15d8021802600ac07380330b7a00840038015008202740274021802600cc01580e70032001c010837900ba01846768e710076203c63780751d3d018600980210056039c019805d002a006400e80130bfa018403385d100c6195422a8e9d101e1c22033c5fd0b7a004c1e683d70cae107c4e8824b04e6066c10289c7012d018e4c283a680c317f4003804f138e081405c405d800e004c030805d1ce1018600e801300ba3aa422e899b17c2085c05c405d88ba20cc3dc85fd0bea0f3431786570ba6107c102894713a100ce00a80608057)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34857 : (runProg 6 (evenMask 217) (s34857,get4 s34857 0) p34857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h55 h57 h61 h74 h75 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u54 (R u49 Z2682 49) 54) 55)
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s34857 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5286,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z986 u81 81),Z5867,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6889,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u55 (R u54 Z2844 54) 55),Z7402,(R u55 (R u54 Z2844 54) 55),(R u55 (R u54 Z2844 54) 55)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5429,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u55 Z1167 55),Z6144,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u48 Z2047 48),Z7007,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u61 (R u54 Z3163 54) 61),Z7630,(R u61 (R u54 Z3163 54) 61),(R u61 (R u54 Z3163 54) 61)⟩⟩,⟨⟨Z405,Z5576,Z405,Z405⟩,⟨(R u96 Z1457 96),(R Z6380 u116 116),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u75 75),Z7143,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3763⟩,⟨⟨Z707,Z5763,Z707,Z707⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z6741,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2435 112),(R (R Z7266 u74 74) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4912⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5334,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1036,Z5984,Z1036,Z1036⟩,⟨Z1925,(R Z6914 u74 74),Z1925,Z1925⟩,⟨(R Z2993 u121 121),Z7431,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z295,Z5476,Z295,Z295⟩,⟨(R u32 Z1218 32),(R Z6196 u74 74),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2110,(R Z7051 u74 74),Z2110,Z2110⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7667 u116 116),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R u9 Z516 9),Z5643,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u96 Z1546 96),Z6464,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u61 Z2303 61),(R (R Z7181 u74 74) u75 75),(R u61 Z2303 61),(R u61 Z2303 61)⟩,Z4620⟩,⟨⟨(R Z771 u75 75),Z5787,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1763,(R Z6765 u75 75),Z1763,Z1763⟩,⟨(R u112 Z2482 112),(R Z7304 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z5030⟩⟩,⟨⟨⟨Z178,Z5373,Z178,Z178⟩,⟨Z1083,(R Z6038 u75 75),Z1083,Z1083⟩,⟨Z1963,Z6936,Z1963,Z1963⟩,⟨Z3033,(R Z7476 u116 116),Z3033,Z3033⟩⟩,⟨⟨Z336,Z5506,Z336,Z336⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R Z6244 u75 75),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2167,Z7073,Z2167,Z2167⟩,⟨Z3397,Z7766,Z3397,Z3397⟩⟩,⟨⟨(R Z617 u74 74),Z5704,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1601 96),(R Z6578 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2347 u125 125),(R Z7205 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4751⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5819,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1811,Z6790,Z1811,Z1811⟩,⟨(R u113 Z2615 113),(R Z7329 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z5179⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5404,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,Z6092,Z1124,Z1124⟩,⟨Z2007,Z6969,Z2007,Z2007⟩,⟨Z3078,(R Z7540 u116 116),Z3078,Z3078⟩⟩,⟨⟨Z366,Z5548,Z366,Z366⟩,⟨(R u89 Z1397 89),Z6300,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2204,Z7105,Z2204,Z2204⟩,Z3589⟩,⟨⟨Z660,Z5738,Z660,Z660⟩,⟨(R u96 Z1650 96),Z6713,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2389 112),(R Z7230 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z4860⟩,⟨⟨Z936,Z5848,Z936,Z936⟩,⟨Z1845,Z6827,Z1845,Z1845⟩,⟨(R u54 Z2750 54),(R Z7363 u75 75),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z5227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5303,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,Z5872,Z993,Z993⟩,⟨Z1901,Z6894,Z1901,Z1901⟩,⟨Z2946,Z7409,Z2946,Z2946⟩⟩,⟨⟨Z282,Z5441,Z282,Z282⟩,⟨Z1185,Z6164,Z1185,Z1185⟩,⟨(R u112 Z2061 112),(R Z7016 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3205 u118 118) u125 125),(R Z7646 u116 116),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5581,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R Z1487 u25 25),Z6404,(R Z1487 u25 25),(R Z1487 u25 25)⟩,⟨(R u48 Z2261 48),Z7150,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3859⟩,⟨⟨Z721,Z5767,Z721,Z721⟩,⟨Z1750,(R Z6749 u74 74),Z1750,Z1750⟩,⟨(R u48 Z2458 48),(R Z7275 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4929⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5338,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1040 u116 116),Z5996,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1931,(R Z6919 u75 75),Z1931,Z1931⟩,⟨(R Z2997 u121 121),Z7446,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z299,Z5484,Z299,Z299⟩,⟨(R u96 Z1232 96),(R Z6204 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7056 u75 75),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7685,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u9 Z524 9),Z5668,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1556 96),Z6488,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u61 Z2315 61),(R Z7188 u74 74),(R u61 Z2315 61),(R u61 Z2315 61)⟩,Z4708⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5794,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6771 u75 75),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2487 112),(R Z7310 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5056⟩⟩,⟨⟨⟨Z184,Z5380,Z184,Z184⟩,⟨(R Z1094 u81 81),Z6046,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R Z1973 u118 118),Z6943,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z3046 u121 121),Z7491,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z343,Z5526,Z343,Z343⟩,⟨Z1327,(R Z6258 u75 75),Z1327,Z1327⟩,⟨Z2179,Z7079,Z2179,Z2179⟩,⟨Z3434,Z7774,Z3434,Z3434⟩⟩,⟨⟨Z622,Z5713,Z622,Z622⟩,⟨(R u96 Z1605 96),Z6604,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),(R (R Z7209 u74 74) u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z4774⟩,⟨⟨Z923,Z5826,Z923,Z923⟩,⟨Z1815,Z6798,Z1815,Z1815⟩,⟨Z2645,(R Z7335 u75 75),Z2645,Z2645⟩,Z5188⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5409,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R Z6106 u75 75),Z1133,Z1133⟩,⟨Z2018,Z6975,Z2018,Z2018⟩,⟨Z3101,Z7568,Z3101,Z3101⟩⟩,⟨⟨Z380,Z5557,Z380,Z380⟩,⟨(R u32 Z1420 32),Z6320,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2209,Z7111,Z2209,Z2209⟩,Z3620⟩,⟨⟨(R Z667 u73 73),Z5742,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1654 96),Z6719,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2404 48),(R Z7236 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4875⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5854,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1853,Z6848,Z1853,Z1853⟩,⟨(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R Z7370 u75 75),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182)⟩,Z5234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5308,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1015,(R Z5930 u116 116),Z1015,Z1015⟩,⟨Z1912,(R Z6902 u74 74),Z1912,Z1912⟩,⟨Z2965,Z7416,Z2965,Z2965⟩⟩,⟨⟨Z287,Z5459,Z287,Z287⟩,⟨(R Z1196 u119 119),(R Z6176 u74 74),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u112 Z2071 112),(R Z7040 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u61 (R u55 Z3222 55) 61),Z7653,(R u61 (R u55 Z3222 55) 61),(R u61 (R u55 Z3222 55) 61)⟩⟩,⟨⟨(R u9 Z460 9),Z5585,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u89 Z1503 89),Z6420,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2275 112),(R Z7161 u116 116),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3863⟩,⟨⟨Z739,Z5777,Z739,Z739⟩,⟨Z1754,(R Z6754 u74 74),Z1754,Z1754⟩,⟨(R u112 Z2474 112),(R Z7293 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4957⟩⟩,⟨⟨⟨Z160,Z5357,Z160,Z160⟩,⟨(R (R (R Z1064 u17 17) u53 53) u149 149),(R Z6006 u116 116),(R (R (R Z1064 u17 17) u53 53) u149 149),(R (R (R Z1064 u17 17) u53 53) u149 149)⟩,⟨(R u54 Z1941 54),(R Z6924 u75 75),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z3006,Z7453,Z3006,Z3006⟩⟩,⟨⟨Z310,Z5492,Z310,Z310⟩,⟨(R u96 Z1241 96),(R Z6208 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2146,(R Z7061 u75 75),Z2146,Z2146⟩,⟨Z3333,Z7739,Z3333,Z3333⟩⟩,⟨⟨Z565,Z5681,Z565,Z565⟩,⟨(R u96 Z1560 96),Z6544,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2332,(R Z7193 u74 74),Z2332,Z2332⟩,Z4732⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5807,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1797,(R Z6777 u75 75),Z1797,Z1797⟩,⟨(R u113 Z2511 113),(R (R Z7314 u75 75) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z5068⟩⟩,⟨⟨⟨Z188,Z5389,Z188,Z188⟩,⟨Z1101,Z6062,Z1101,Z1101⟩,⟨Z1977,Z6949,Z1977,Z1977⟩,⟨(R Z3051 u121 121),(R Z7495 u116 116),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z347,Z5534,Z347,Z347⟩,⟨(R u89 Z1340 89),(R Z6266 u75 75),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2186 u74 74),Z7085,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3452,(R Z7797 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u9 Z630 9),Z5723,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1642 32),Z6622,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),(R Z7218 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z4816⟩,⟨⟨Z927,Z5830,Z927,Z927⟩,⟨Z1820,(R Z6812 u116 116),Z1820,Z1820⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7341 u75 75),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5196⟩⟩,⟨⟨⟨Z247,Z5414,Z247,Z247⟩,⟨(R Z1144 u118 118),Z6120,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z2026 u119 119),Z6992,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u61 Z3109 61),Z7576,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z389,Z5561,Z389,Z389⟩,⟨(R u96 Z1440 96),Z6344,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2226,Z7129,Z2226,Z2226⟩,Z3708⟩,⟨⟨Z676,Z5747,Z676,Z676⟩,⟨(R u96 Z1658 96),(R Z6731 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),(R (R Z7251 u74 74) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4882⟩,⟨⟨Z969,Z5858,Z969,Z969⟩,⟨Z1866,Z6860,Z1866,Z1866⟩,⟨(R u55 Z2797 55),(R (R Z7377 u75 75) u116 116),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5323,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1021,Z5960,Z1021,Z1021⟩,⟨Z1920,(R Z6908 u74 74),Z1920,Z1920⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),Z7424,(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z291,Z5464,Z291,Z291⟩,⟨(R Z1200 u119 119),(R Z6184 u74 74),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2083,(R Z7045 u74 74),Z2083,Z2083⟩,⟨(R u55 Z3229 55),Z7660,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z472,Z5608,Z472,Z472⟩,⟨(R u32 Z1523 32),Z6444,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R (R Z7176 u74 74) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z4316⟩,⟨⟨Z747,Z5782,Z747,Z747⟩,⟨Z1759,(R (R Z6758 u74 74) u116 116),Z1759,Z1759⟩,⟨(R u112 Z2478 112),(R Z7298 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z5001⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5363,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1070,Z6030,Z1070,Z1070⟩,⟨Z1954,(R Z6930 u75 75),Z1954,Z1954⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),Z7459,(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z330,Z5502,Z330,Z330⟩,⟨(R u96 Z1247 96),(R Z6228 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2159,Z7068,Z2159,Z2159⟩,⟨Z3341,Z7746,Z3341,Z3341⟩⟩,⟨⟨Z591,Z5694,Z591,Z591⟩,⟨(R u32 Z1581 32),Z6564,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2342 u125 125),(R Z7199 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z4737⟩,⟨⟨Z883,Z5813,Z883,Z883⟩,⟨Z1801,Z6783,Z1801,Z1801⟩,⟨(R u113 Z2556 113),(R Z7323 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z5137⟩⟩,⟨⟨⟨Z192,Z5395,Z192,Z192⟩,⟨(R u54 Z1113 54),Z6072,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u55 Z1993 55),Z6961,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z3067,(R Z7506 u116 116),Z3067,Z3067⟩⟩,⟨⟨Z351,Z5540,Z351,Z351⟩,⟨Z1380,(R Z6284 u75 75),Z1380,Z1380⟩,⟨Z2193,Z7095,Z2193,Z2193⟩,⟨Z3463,(R Z7820 u116 116),Z3463,Z3463⟩⟩,⟨⟨Z647,Z5728,Z647,Z647⟩,⟨(R u96 Z1646 96),Z6648,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),(R Z7224 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z4825⟩,⟨⟨(R Z931 u81 81),Z5834,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1834,Z6821,Z1834,Z1834⟩,⟨(R u113 Z2726 113),(R (R Z7356 u75 75) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z5213⟩⟩,⟨⟨⟨Z267,Z5420,Z267,Z267⟩,⟨Z1148,Z6134,Z1148,Z1148⟩,⟨(R u48 Z2039 48),Z7001,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),Z7605,(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3127 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z400,Z5565,Z400,Z400⟩,⟨(R u96 Z1450 96),Z6364,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2237 u75 75),Z7135,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3759⟩,⟨⟨Z695,Z5757,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6736,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),(R (R Z7259 u74 74) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4900⟩,⟨⟨Z980,Z5862,Z980,Z980⟩,⟨(R Z1870 u116 116),Z6867,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R Z7386 u75 75) u116 116),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183)⟩,Z5274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5288,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z988 u81 81),Z5869,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6891,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2887 u116 116) u118 118) u119 119),Z7404,(R (R (R Z2887 u116 116) u118 118) u119 119),(R (R (R Z2887 u116 116) u118 118) u119 119)⟩⟩,⟨⟨Z276,Z5430,Z276,Z276⟩,⟨Z1175,(R Z6146 u116 116),Z1175,Z1175⟩,⟨(R u48 Z2048 48),Z7009,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u61 (R u54 Z3166 54) 61),Z7643,(R u61 (R u54 Z3166 54) 61),(R u61 (R u54 Z3166 54) 61)⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5577,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u96 Z1458 96),Z6392,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z7145,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3764⟩,⟨⟨(R Z718 u74 74),Z5764,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6742 u116 116),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2436 112),(R Z7269 u74 74),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4921⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5335,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1037 u116 116),Z5990,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u54 Z1927 54),(R Z6915 u74 74),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R Z2994 u121 121),Z7432,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z296,Z5477,Z296,Z296⟩,⟨(R u32 Z1219 32),(R Z6198 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2130 u121 121),(R Z7053 u75 75),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3264,Z7671,Z3264,Z3264⟩⟩,⟨⟨Z518,Z5646,Z518,Z518⟩,⟨(R u96 Z1547 96),Z6468,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u61 Z2312 61),(R (R (R Z7182 u74 74) u75 75) u116 116),(R u61 Z2312 61),(R u61 Z2312 61)⟩,Z4632⟩,⟨⟨(R Z773 u75 75),Z5788,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1765,(R Z6767 u75 75),Z1765,Z1765⟩,⟨(R u112 Z2483 112),(R Z7305 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z5040⟩⟩,⟨⟨⟨Z179,Z5374,Z179,Z179⟩,⟨(R Z1089 u81 81),(R Z6040 u75 75),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1968,Z6937,Z1968,Z1968⟩,⟨Z3034,(R Z7477 u116 116),Z3034,Z3034⟩⟩,⟨⟨Z340,Z5508,Z340,Z340⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R Z6246 u75 75),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2168,Z7074,Z2168,Z2168⟩,⟨Z3399,Z7769,Z3399,Z3399⟩⟩,⟨⟨Z618,Z5706,Z618,Z618⟩,⟨(R u96 Z1602 96),(R Z6580 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),(R Z7206 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z4761⟩,⟨⟨Z920,Z5823,Z920,Z920⟩,⟨Z1812,Z6791,Z1812,Z1812⟩,⟨(R u113 Z2616 113),(R Z7330 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z5183⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5406,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1126,Z6096,Z1126,Z1126⟩,⟨Z2010,Z6972,Z2010,Z2010⟩,⟨Z3081,Z7544,Z3081,Z3081⟩⟩,⟨⟨Z377,Z5549,Z377,Z377⟩,⟨(R u89 Z1399 89),Z6304,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2205,Z7108,Z2205,Z2205⟩,Z3617⟩,⟨⟨Z664,Z5739,Z664,Z664⟩,⟨(R u96 Z1651 96),(R Z6714 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2390 112),(R Z7231 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4865⟩,⟨⟨Z941,Z5849,Z941,Z941⟩,⟨Z1846,Z6840,Z1846,Z1846⟩,⟨(R u54 Z2754 54),(R (R Z7364 u75 75) u116 116),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z5228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5305,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z999,Z5906,Z999,Z999⟩,⟨Z1905,(R Z6895 u116 116),Z1905,Z1905⟩,⟨Z2958,Z7411,Z2958,Z2958⟩⟩,⟨⟨Z284,Z5453,Z284,Z284⟩,⟨Z1186,(R (R Z6170 u74 74) u75 75),Z1186,Z1186⟩,⟨(R u112 Z2064 112),Z7020,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3206 u118 118) u125 125),Z7649,(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z5582,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u89 Z1497 89),Z6412,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2269 112),(R Z7152 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3860⟩,⟨⟨(R Z723 u74 74),Z5772,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1751,(R Z6750 u74 74),Z1751,Z1751⟩,⟨(R u48 Z2471 48),(R Z7276 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4931⟩⟩,⟨⟨⟨Z141,Z5339,Z141,Z141⟩,⟨(R Z1041 u116 116),Z5998,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u54 Z1932 54),(R Z6920 u75 75),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2998,(R Z7447 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z300,Z5486,Z300,Z300⟩,⟨(R u96 Z1235 96),(R Z6205 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R Z7058 u75 75),Z2136,Z2136⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7733,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u9 Z525 9),Z5669,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1557 96),Z6534,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,(R Z7189 u74 74),Z2326,Z2326⟩,Z4712⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5798,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6772 u75 75),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2506 113),(R Z7311 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z5058⟩⟩,⟨⟨⟨Z185,Z5381,Z185,Z185⟩,⟨Z1095,Z6048,Z1095,Z1095⟩,⟨(R Z1974 u118 118),Z6944,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3047 u121 121),Z7492,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z344,Z5529,Z344,Z344⟩,⟨(R u89 Z1335 89),(R Z6260 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2183,Z7080,Z2183,Z2183⟩,⟨Z3436,(R Z7776 u116 116),Z3436,Z3436⟩⟩,⟨⟨(R u9 Z624 9),Z5714,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1606 96),(R Z6606 u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),(R Z7213 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z4775⟩,⟨⟨Z924,Z5827,Z924,Z924⟩,⟨Z1817,Z6804,Z1817,Z1817⟩,⟨Z2646,(R Z7336 u75 75),Z2646,Z2646⟩,Z5189⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5411,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1138,(R Z6108 u75 75),Z1138,Z1138⟩,⟨Z2021,(R Z6976 u116 116),Z2021,Z2021⟩,⟨(R Z3103 u116 116),Z7569,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z382,Z5558,Z382,Z382⟩,⟨(R u32 Z1426 32),Z6324,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2217,(R Z7112 u116 116),Z2217,Z2217⟩,Z3656⟩,⟨⟨(R Z669 u73 73),Z5743,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1655 96),Z6721,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2405 48),(R Z7248 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4876⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5855,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1857,Z6849,Z1857,Z1857⟩,⟨(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R Z7371 u75 75) u116 116),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182)⟩,Z5252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5309,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,Z5942,Z1016,Z1016⟩,⟨Z1917,(R Z6904 u74 74),Z1917,Z1917⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R Z7417 u116 116),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z288,Z5460,Z288,Z288⟩,⟨(R Z1197 u119 119),(R Z6178 u74 74),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u112 Z2073 112),(R Z7041 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u61 Z3223 61),(R Z7654 u116 116),(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩,⟨⟨(R u9 Z463 9),Z5586,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u89 Z1504 89),Z6424,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2279 112),(R (R Z7173 u74 74) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3864⟩,⟨⟨Z741,Z5778,Z741,Z741⟩,⟨Z1755,(R Z6755 u74 74),Z1755,Z1755⟩,⟨(R u112 Z2475 112),(R Z7294 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4965⟩⟩,⟨⟨⟨Z161,Z5359,Z161,Z161⟩,⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6008 u116 116),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u54 Z1943 54),(R Z6925 u75 75),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3009,Z7454,Z3009,Z3009⟩⟩,⟨⟨Z320,Z5495,Z320,Z320⟩,⟨(R u96 Z1242 96),(R (R Z6212 u74 74) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2154,(R (R Z7062 u75 75) u116 116),Z2154,Z2154⟩,⟨Z3335,Z7741,Z3335,Z3335⟩⟩,⟨⟨Z567,Z5683,Z567,Z567⟩,⟨(R u96 Z1561 96),(R Z6546 u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2334,(R Z7194 u74 74),Z2334,Z2334⟩,Z4733⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5809,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1798,Z6779,Z1798,Z1798⟩,⟨(R u113 Z2513 113),(R Z7318 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z5072⟩⟩,⟨⟨⟨Z189,Z5391,Z189,Z189⟩,⟨(R u54 Z1102 54),Z6064,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R u55 Z1980 55),Z6950,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z3052,Z7499,Z3052,Z3052⟩⟩,⟨⟨Z348,Z5537,Z348,Z348⟩,⟨(R u89 Z1342 89),(R Z6268 u75 75),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2187 u74 74),Z7087,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3454,Z7801,Z3454,Z3454⟩⟩,⟨⟨(R u9 Z631 9),Z5724,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1643 96),Z6624,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),(R Z7219 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z4818⟩,⟨⟨Z928,Z5831,Z928,Z928⟩,⟨Z1821,Z6815,Z1821,Z1821⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7353 u75 75),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5202⟩⟩,⟨⟨⟨Z261,Z5415,Z261,Z261⟩,⟨(R Z1145 u118 118),Z6124,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z2027 u119 119),Z6994,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u61 Z3115 61),Z7589,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z391,Z5562,Z391,Z391⟩,⟨(R u96 Z1444 96),Z6352,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2227,Z7130,Z2227,Z2227⟩,Z3710⟩,⟨⟨Z689,Z5748,Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6732 u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2428 112),(R Z7255 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4887⟩,⟨⟨Z971,Z5859,Z971,Z971⟩,⟨(R Z1867 u116 116),Z6861,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u55 Z2807 55),(R Z7380 u75 75),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z5264⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5329,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1023,(R Z5964 u74 74),Z1023,Z1023⟩,⟨Z1922,(R Z6909 u74 74),Z1922,Z1922⟩,⟨Z2987,Z7425,Z2987,Z2987⟩⟩,⟨⟨Z292,Z5469,Z292,Z292⟩,⟨(R u32 Z1206 32),(R Z6186 u74 74),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u9 Z2090 9),(R Z7046 u74 74),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7661 u116 116),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z475,Z5621,Z475,Z475⟩,⟨(R u32 Z1533 32),Z6456,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),(R (R Z7178 u74 74) u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z4392⟩,⟨⟨Z748,Z5784,Z748,Z748⟩,⟨Z1760,(R Z6761 u74 74),Z1760,Z1760⟩,⟨(R u112 Z2479 112),(R Z7299 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z5008⟩⟩,⟨⟨⟨Z173,Z5369,Z173,Z173⟩,⟨Z1076,Z6032,Z1076,Z1076⟩,⟨Z1955,Z6932,Z1955,Z1955⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7468 u116 116),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z332,Z5503,Z332,Z332⟩,⟨Z1250,(R Z6234 u75 75),Z1250,Z1250⟩,⟨Z2162,Z7069,Z2162,Z2162⟩,⟨Z3393,(R Z7748 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5695,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u32 Z1582 32),Z6570,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2344 u125 125),(R Z7200 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z4742⟩,⟨⟨Z894,Z5814,Z894,Z894⟩,⟨Z1808,Z6784,Z1808,Z1808⟩,⟨(R u113 Z2557 113),(R Z7324 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z5143⟩⟩,⟨⟨⟨Z193,Z5396,Z193,Z193⟩,⟨(R u54 Z1114 54),Z6074,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u55 Z1994 55),Z6963,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z3074,Z7523,Z3074,Z3074⟩⟩,⟨⟨Z352,Z5541,Z352,Z352⟩,⟨(R u89 Z1388 89),(R Z6286 u75 75),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2199,Z7097,Z2199,Z2199⟩,⟨Z3512,(R Z7821 u116 116),Z3512,Z3512⟩⟩,⟨⟨Z648,Z5730,Z648,Z648⟩,⟨(R u96 Z1647 96),(R Z6664 u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2386 112),(R Z7225 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z4843⟩,⟨⟨(R Z932 u81 81),Z5835,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1839,Z6822,Z1839,Z1839⟩,⟨(R (R (R Z2731 u118 118) u119 119) u125 125),(R Z7359 u75 75),(R (R (R Z2731 u118 118) u119 119) u125 125),(R (R (R Z2731 u118 118) u119 119) u125 125)⟩,Z5217⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5422,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1160,Z6136,Z1160,Z1160⟩,⟨(R u48 Z2041 48),Z7002,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),(R Z7606 u116 116),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3130 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z401,Z5572,Z401,Z401⟩,⟨(R u96 Z1451 96),Z6368,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2238 u75 75),Z7137,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3760⟩,⟨⟨Z697,Z5758,Z697,Z697⟩,⟨Z1712,Z6738,Z1712,Z1712⟩,⟨(R u112 Z2432 112),(R Z7262 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4901⟩,⟨⟨(R Z983 u81 81),Z5863,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1871,(R Z6872 u116 116),Z1871,Z1871⟩,⟨(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R Z7395 u75 75),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183)⟩,Z5283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5289,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z5870,Z989,Z989⟩,⟨Z1899,Z6892,Z1899,Z1899⟩,⟨(R (R (R Z2888 u116 116) u118 118) u119 119),(R Z7405 u116 116),(R (R (R Z2888 u116 116) u118 118) u119 119),(R (R (R Z2888 u116 116) u118 118) u119 119)⟩⟩,⟨⟨Z277,Z5436,Z277,Z277⟩,⟨Z1177,(R Z6148 u116 116),Z1177,Z1177⟩,⟨(R u48 Z2050 48),(R Z7010 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u61 (R u54 Z3167 54) 61),Z7644,(R u61 (R u54 Z3167 54) 61),(R u61 (R u54 Z3167 54) 61)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5579,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1466,Z6396,Z1466,Z1466⟩,⟨(R u48 Z2254 48),(R Z7146 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3830⟩,⟨⟨(R Z719 u74 74),Z5765,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),Z6746,(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2437 112),(R Z7270 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z4923⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5336,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u116 116),Z5992,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1929,(R Z6917 u75 75),Z1929,Z1929⟩,⟨(R Z2995 u121 121),Z7444,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z297,Z5480,Z297,Z297⟩,⟨(R u32 Z1221 32),(R Z6200 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7054 u75 75),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7675 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z519,Z5649,Z519,Z519⟩,⟨(R u96 Z1548 96),(R Z6472 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2313,(R (R Z7185 u74 74) u75 75),Z2313,Z2313⟩,Z4676⟩,⟨⟨Z774,Z5791,Z774,Z774⟩,⟨Z1770,(R Z6769 u75 75),Z1770,Z1770⟩,⟨(R u112 Z2484 112),(R Z7307 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z5051⟩⟩,⟨⟨⟨Z180,Z5377,Z180,Z180⟩,⟨(R Z1091 u81 81),Z6042,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1971 u118 118),Z6939,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3035,Z7486,Z3035,Z3035⟩⟩,⟨⟨Z341,Z5513,Z341,Z341⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R Z6248 u75 75),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2170,Z7075,Z2170,Z2170⟩,⟨Z3405,(R Z7770 u116 116),Z3405,Z3405⟩⟩,⟨⟨(R u9 Z619 9),Z5707,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1603 96),Z6592,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),(R Z7207 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z4768⟩,⟨⟨Z921,Z5824,Z921,Z921⟩,⟨Z1813,Z6793,Z1813,Z1813⟩,⟨(R u113 Z2617 113),(R Z7333 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z5186⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5407,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1127,(R Z6102 u74 74),Z1127,Z1127⟩,⟨Z2014,Z6973,Z2014,Z2014⟩,⟨(R Z3099 u116 116),(R Z7555 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z378,Z5550,Z378,Z378⟩,⟨(R u89 Z1401 89),Z6312,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2207,Z7109,Z2207,Z2207⟩,Z3618⟩,⟨⟨(R Z665 u73 73),Z5740,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1652 96),(R Z6715 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2402 48),(R (R Z7232 u74 74) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4869⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),Z5852,(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨Z1848,Z6841,Z1848,Z1848⟩,⟨(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R Z7367 u75 75),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182)⟩,Z5231⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5306,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1002,Z5914,Z1002,Z1002⟩,⟨Z1906,Z6899,Z1906,Z1906⟩,⟨Z2959,Z7413,Z2959,Z2959⟩⟩,⟨⟨Z285,Z5455,Z285,Z285⟩,⟨Z1188,(R (R Z6172 u74 74) u75 75),Z1188,Z1188⟩,⟨(R u112 Z2065 112),(R (R Z7037 u74 74) u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3207 u125 125),Z7650,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5583,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u89 Z1498 89),Z6416,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2273 112),Z7155,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3861⟩,⟨⟨Z724,Z5774,Z724,Z724⟩,⟨Z1752,(R Z6751 u74 74),Z1752,Z1752⟩,⟨(R u112 Z2472 112),(R (R Z7280 u74 74) u116 116),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4940⟩⟩,⟨⟨⟨Z158,Z5353,Z158,Z158⟩,⟨Z1042,Z6000,Z1042,Z1042⟩,⟨(R u54 Z1934 54),(R Z6922 u75 75),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2999,Z7450,Z2999,Z2999⟩⟩,⟨⟨Z308,Z5487,Z308,Z308⟩,⟨(R u96 Z1236 96),(R Z6206 u74 74),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2144,(R Z7059 u75 75),Z2144,Z2144⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7734,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u9 Z528 9),Z5671,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1558 96),Z6536,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2328,(R Z7190 u74 74),Z2328,Z2328⟩,Z4716⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5803,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z6773 u75 75) u116 116),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2507 113),(R Z7312 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z5062⟩⟩,⟨⟨⟨Z186,Z5386,Z186,Z186⟩,⟨Z1096,Z6052,Z1096,Z1096⟩,⟨(R Z1975 u118 118),Z6946,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3048 u121 121),Z7493,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z345,Z5531,Z345,Z345⟩,⟨(R u89 Z1337 89),(R Z6262 u75 75),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2184 u74 74),Z7082,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3437,Z7780,Z3437,Z3437⟩⟩,⟨⟨(R u9 Z625 9),Z5716,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1607 96),(R Z6608 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),(R Z7215 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z4780⟩,⟨⟨Z925,Z5828,Z925,Z925⟩,⟨Z1818,Z6806,Z1818,Z1818⟩,⟨Z2647,(R (R Z7337 u75 75) u116 116),Z2647,Z2647⟩,Z5190⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5412,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,Z6112,Z1142,Z1142⟩,⟨(R Z2024 u119 119),Z6979,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z3104 u116 116),Z7570,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z383,Z5559,Z383,Z383⟩,⟨(R u32 Z1431 32),(R Z6328 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2218,Z7116,Z2218,Z2218⟩,Z3660⟩,⟨⟨(R Z670 u73 73),Z5745,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1656 96),Z6722,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2407 48),(R Z7249 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4879⟩,⟨⟨Z967,Z5856,Z967,Z967⟩,⟨Z1859,Z6856,Z1859,Z1859⟩,⟨(R u55 Z2795 55),(R Z7374 u75 75),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z5255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5312,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1017,Z5956,Z1017,Z1017⟩,⟨Z1918,(R Z6905 u74 74),Z1918,Z1918⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),Z7420,(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z289,Z5462,Z289,Z289⟩,⟨(R Z1198 u119 119),(R Z6180 u74 74),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2074 112),(R Z7043 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u61 (R u55 Z3225 55) 61),Z7657,(R u61 (R u55 Z3225 55) 61),(R u61 (R u55 Z3225 55) 61)⟩⟩,⟨⟨(R u9 Z466 9),Z5597,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u89 Z1509 89),(R Z6428 u116 116),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2280 112),(R (R Z7174 u74 74) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3875⟩,⟨⟨Z742,Z5779,Z742,Z742⟩,⟨Z1756,(R Z6756 u74 74),Z1756,Z1756⟩,⟨(R u112 Z2476 112),(R Z7295 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4971⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5360,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z6020,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1946,(R (R Z6926 u75 75) u116 116),Z1946,Z1946⟩,⟨Z3018,(R Z7455 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5499,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1244 96),(R Z6224 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2155,(R Z7065 u75 75),Z2155,Z2155⟩,⟨Z3337,(R Z7742 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z588,Z5684,Z588,Z588⟩,⟨(R u32 Z1575 32),(R Z6548 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,(R Z7195 u74 74),Z2336,Z2336⟩,Z4734⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5811,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1799,Z6780,Z1799,Z1799⟩,⟨(R u113 Z2516 113),(R Z7320 u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z5101⟩⟩,⟨⟨⟨Z190,Z5393,Z190,Z190⟩,⟨(R u54 Z1104 54),Z6068,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨(R u55 Z1989 55),Z6952,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨Z3054,Z7502,Z3054,Z3054⟩⟩,⟨⟨Z349,Z5538,Z349,Z349⟩,⟨(R Z1359 u74 74),(R (R Z6270 u75 75) u116 116),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2188 u74 74),(R Z7089 u116 116),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3458,(R Z7806 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z634,Z5726,Z634,Z634⟩,⟨(R u96 Z1644 96),(R Z6632 u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),(R Z7220 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z4819⟩,⟨⟨Z929,Z5832,Z929,Z929⟩,⟨Z1822,Z6819,Z1822,Z1822⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R Z7354 u75 75),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z5204⟩⟩,⟨⟨⟨Z262,Z5416,Z262,Z262⟩,⟨(R Z1146 u118 118),Z6130,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z2028 u119 119),(R Z6995 u116 116),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u61 Z3121 61),(R Z7591 u116 116),(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z392,Z5563,Z392,Z392⟩,⟨(R u96 Z1445 96),Z6356,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,(R Z7131 u116 116),Z2229,Z2229⟩,Z3715⟩,⟨⟨Z690,Z5749,Z690,Z690⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6733,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2429 112),(R Z7257 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4888⟩,⟨⟨Z972,Z5860,Z972,Z972⟩,⟨(R Z1868 u116 116),(R Z6863 u116 116),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R Z7381 u75 75),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2808 u51 51) u53 53) 55) u183 183)⟩,Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5330,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,(R Z5968 u75 75),Z1027,Z1027⟩,⟨Z1923,(R Z6910 u74 74),Z1923,Z1923⟩,⟨Z2988,Z7427,Z2988,Z2988⟩⟩,⟨⟨Z293,Z5472,Z293,Z293⟩,⟨(R u32 Z1209 32),(R Z6188 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u9 Z2096 9),(R (R Z7047 u74 74) u116 116),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R (R Z3259 u119 119) u125 125),Z7664,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z478,Z5624,Z478,Z478⟩,⟨(R u32 Z1534 32),Z6460,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),(R (R Z7179 u74 74) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z4512⟩,⟨⟨Z764,Z5785,Z764,Z764⟩,⟨Z1761,(R Z6762 u74 74),Z1761,Z1761⟩,⟨(R u112 Z2480 112),(R Z7300 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z5017⟩⟩,⟨⟨⟨Z174,Z5370,Z174,Z174⟩,⟨Z1077,(R Z6034 u74 74),Z1077,Z1077⟩,⟨Z1957,Z6933,Z1957,Z1957⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7471,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z333,Z5504,Z333,Z333⟩,⟨(R u89 Z1281 89),(R Z6236 u75 75),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2164,Z7070,Z2164,Z2164⟩,⟨Z3394,Z7752,Z3394,Z3394⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5698,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1599 96),Z6572,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2345 u125 125),(R Z7202 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z4743⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5815,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1809,Z6786,Z1809,Z1809⟩,⟨(R u113 Z2558 113),(R Z7325 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z5147⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5399,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1116,Z6076,Z1116,Z1116⟩,⟨(R u55 Z1996 55),(R Z6965 u116 116),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3075,Z7529,Z3075,Z3075⟩⟩,⟨⟨Z353,Z5543,Z353,Z353⟩,⟨(R u89 Z1390 89),(R Z6288 u75 75),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2202,Z7099,Z2202,Z2202⟩,⟨Z3515,Z7830,Z3515,Z3515⟩⟩,⟨⟨Z652,Z5731,Z652,Z652⟩,⟨(R u96 Z1648 96),(R Z6668 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2387 112),(R Z7228 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z4846⟩,⟨⟨(R Z933 u81 81),Z5836,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1843,(R Z6823 u116 116),Z1843,Z1843⟩,⟨(R u54 Z2748 54),(R Z7360 u75 75),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z5221⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5423,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u55 Z1161 55),Z6138,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R u48 Z2044 48),(R Z7003 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),Z7610,(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3131 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z403,Z5573,Z403,Z403⟩,⟨(R u96 Z1452 96),Z6372,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2239 u75 75),Z7138,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3761⟩,⟨⟨Z705,Z5759,Z705,Z705⟩,⟨Z1723,Z6739,Z1723,Z1723⟩,⟨(R u112 Z2433 112),(R Z7263 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4903⟩,⟨⟨(R Z984 u81 81),Z5864,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z6885 u75 75),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u55 (R u54 Z2841 54) 55),Z7398,(R u55 (R u54 Z2841 54) 55),(R u55 (R u54 Z2841 54) 55)⟩,Z5284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5291,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z992,Z5871,Z992,Z992⟩,⟨Z1900,Z6893,Z1900,Z1900⟩,⟨(R (R Z2892 u116 116) u118 118),Z7408,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z281,Z5440,Z281,Z281⟩,⟨Z1180,Z6160,Z1180,Z1180⟩,⟨(R u112 Z2058 112),Z7013,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u54 Z3176 54),Z7645,(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5580,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u61 Z1486 61),Z6402,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u48 Z2259 48),Z7149,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3858⟩,⟨⟨(R Z720 u74 74),Z5766,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1749,(R (R Z6748 u74 74) u75 75),Z1749,Z1749⟩,⟨(R u48 Z2457 48),(R (R Z7272 u74 74) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z4925⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5337,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1039 u116 116),Z5994,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u54 Z1930 54),(R Z6918 u75 75),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z2996 u121 121),Z7445,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z298,Z5482,Z298,Z298⟩,⟨(R u96 Z1229 96),(R Z6202 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7055 u75 75),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7676 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z522,Z5652,Z522,Z522⟩,⟨(R u96 Z1549 96),Z6484,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u61 Z2314 61),(R (R Z7186 u74 74) u75 75),(R u61 Z2314 61),(R u61 Z2314 61)⟩,Z4696⟩,⟨⟨(R Z775 u75 75),Z5792,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6770 u75 75),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2485 112),(R Z7308 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z5053⟩⟩,⟨⟨⟨Z183,Z5378,Z183,Z183⟩,⟨(R Z1093 u81 81),Z6044,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1972,(R Z6940 u116 116),Z1972,Z1972⟩,⟨Z3045,Z7489,Z3045,Z3045⟩⟩,⟨⟨Z342,Z5524,Z342,Z342⟩,⟨Z1307,(R Z6254 u75 75),Z1307,Z1307⟩,⟨Z2176,(R Z7076 u116 116),Z2176,Z2176⟩,⟨Z3433,Z7773,Z3433,Z3433⟩⟩,⟨⟨Z621,Z5709,Z621,Z621⟩,⟨(R u96 Z1604 96),Z6596,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R Z7208 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z4769⟩,⟨⟨Z922,Z5825,Z922,Z922⟩,⟨Z1814,Z6794,Z1814,Z1814⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z7334 u75 75),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩,Z5187⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5408,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R Z6104 u74 74),Z1129,Z1129⟩,⟨Z2016,Z6974,Z2016,Z2016⟩,⟨(R Z3100 u116 116),Z7564,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z379,Z5555,Z379,Z379⟩,⟨(R Z1411 u75 75),Z6316,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2208,Z7110,Z2208,Z2208⟩,Z3619⟩,⟨⟨(R Z666 u73 73),Z5741,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1653 96),Z6716,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2403 48),(R Z7235 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4874⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5853,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1851,Z6845,Z1851,Z1851⟩,⟨(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R Z7368 u75 75),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182)⟩,Z5233⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5307,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5922,Z1005,Z1005⟩,⟨Z1911,(R (R Z6901 u74 74) u75 75),Z1911,Z1911⟩,⟨Z2962,Z7414,Z2962,Z2962⟩⟩,⟨⟨Z286,Z5456,Z286,Z286⟩,⟨Z1195,(R Z6174 u74 74),Z1195,Z1195⟩,⟨(R u112 Z2067 112),(R Z7038 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3208 u118 118) u125 125),Z7652,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R (R u9 Z429 9) u25 25),Z5584,(R (R u9 Z429 9) u25 25),(R (R u9 Z429 9) u25 25)⟩,⟨Z1500,Z6418,Z1500,Z1500⟩,⟨(R u112 Z2274 112),Z7156,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3862⟩,⟨⟨Z735,Z5775,Z735,Z735⟩,⟨Z1753,(R Z6752 u74 74),Z1753,Z1753⟩,⟨(R u112 Z2473 112),(R (R Z7281 u74 74) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4948⟩⟩,⟨⟨⟨Z159,Z5355,Z159,Z159⟩,⟨Z1044,Z6004,Z1044,Z1044⟩,⟨(R u54 Z1936 54),(R Z6923 u75 75),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z3005,Z7451,Z3005,Z3005⟩⟩,⟨⟨Z309,Z5491,Z309,Z309⟩,⟨(R u96 Z1238 96),(R Z6207 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2145,(R Z7060 u75 75),Z2145,Z2145⟩,⟨Z3331,Z7738,Z3331,Z3331⟩⟩,⟨⟨Z531,Z5679,Z531,Z531⟩,⟨(R u96 Z1559 96),Z6540,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2330,(R Z7192 u74 74),Z2330,Z2330⟩,Z4720⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5805,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1796,(R Z6776 u75 75),Z1796,Z1796⟩,⟨(R u113 Z2509 113),(R Z7313 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z5064⟩⟩,⟨⟨⟨Z187,Z5388,Z187,Z187⟩,⟨(R u54 Z1099 54),Z6056,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨(R Z1976 u118 118),Z6947,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z3049 u121 121),Z7494,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z346,Z5532,Z346,Z346⟩,⟨(R u89 Z1338 89),(R Z6264 u75 75),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2185 u74 74),Z7083,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3451,(R Z7785 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z628,Z5721,Z628,Z628⟩,⟨(R u96 Z1608 96),Z6620,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),(R Z7217 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z4793⟩,⟨⟨Z926,Z5829,Z926,Z926⟩,⟨Z1819,Z6810,Z1819,Z1819⟩,⟨Z2648,(R Z7340 u75 75),Z2648,Z2648⟩,Z5192⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5413,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1143 u118 118),Z6116,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z2025,Z6980,Z2025,Z2025⟩,⟨(R u61 Z3108 61),(R Z7572 u116 116),(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z386,Z5560,Z386,Z386⟩,⟨(R u32 Z1432 32),Z6340,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2223,Z7128,Z2223,Z2223⟩,Z3672⟩,⟨⟨Z671,Z5746,Z671,Z671⟩,⟨(R u96 Z1657 96),Z6724,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2409 48),(R Z7250 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z4880⟩,⟨⟨Z968,Z5857,Z968,Z968⟩,⟨(R Z1865 u116 116),(R Z6857 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u55 Z2796 55),(R Z7375 u75 75),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5313,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,Z5958,Z1018,Z1018⟩,⟨Z1919,(R Z6907 u74 74),Z1919,Z1919⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),Z7421,(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z290,Z5463,Z290,Z290⟩,⟨(R Z1199 u119 119),(R Z6182 u74 74),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2076 112),(R Z7044 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u61 (R u55 Z3226 55) 61),Z7658,(R u61 (R u55 Z3226 55) 61),(R u61 (R u55 Z3226 55) 61)⟩⟩,⟨⟨Z471,Z5604,Z471,Z471⟩,⟨(R Z1516 u125 125),Z6440,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2281 112),(R (R Z7175 u74 74) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3881⟩,⟨⟨Z743,Z5780,Z743,Z743⟩,⟨Z1757,(R Z6757 u74 74),Z1757,Z1757⟩,⟨(R u112 Z2477 112),(R Z7297 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4977⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5362,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6024,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1951,(R Z6929 u75 75),Z1951,Z1951⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),Z7458,(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z329,Z5501,Z329,Z329⟩,⟨(R u96 Z1245 96),(R Z6226 u74 74),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2156,(R Z7066 u75 75),Z2156,Z2156⟩,⟨Z3339,Z7745,Z3339,Z3339⟩⟩,⟨⟨Z590,Z5692,Z590,Z590⟩,⟨(R u32 Z1578 32),Z6560,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R (R Z7196 u74 74) u116 116),Z2339,Z2339⟩,Z4736⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5812,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1800,Z6781,Z1800,Z1800⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z7322 u75 75),(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,Z5107⟩⟩,⟨⟨⟨Z191,Z5394,Z191,Z191⟩,⟨(R u54 Z1105 54),Z6070,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z1990,Z6959,Z1990,Z1990⟩,⟨Z3066,Z7503,Z3066,Z3066⟩⟩,⟨⟨Z350,Z5539,Z350,Z350⟩,⟨Z1360,(R (R Z6272 u75 75) u116 116),Z1360,Z1360⟩,⟨Z2189,Z7093,Z2189,Z2189⟩,⟨Z3460,Z7815,Z3460,Z3460⟩⟩,⟨⟨(R u9 Z637 9),Z5727,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1645 96),Z6644,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),(R (R Z7221 u74 74) u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z4822⟩,⟨⟨(R Z930 u81 81),Z5833,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1828,Z6820,Z1828,Z1828⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7355 u75 75),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z5208⟩⟩,⟨⟨⟨Z263,Z5417,Z263,Z263⟩,⟨(R Z1147 u118 118),Z6132,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2029 u119 119),Z6999,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),Z7595,(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189),(R (R u61 (R (R Z3126 u53 53) u57 57) 61) u189 189)⟩⟩,⟨⟨Z398,Z5564,Z398,Z398⟩,⟨(R u96 Z1446 96),Z6362,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,Z7134,Z2236,Z2236⟩,Z3758⟩,⟨⟨Z694,Z5751,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6734,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2430 112),(R Z7258 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z4899⟩,⟨⟨Z979,Z5861,Z979,Z979⟩,⟨(R Z1869 u116 116),Z6866,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R Z7385 u75 75) u116 116),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183)⟩,Z5269⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5332,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,Z5980,Z1029,Z1029⟩,⟨Z1924,(R (R Z6911 u74 74) u116 116),Z1924,Z1924⟩,⟨Z2992,(R Z7428 u116 116),Z2992,Z2992⟩⟩,⟨⟨Z294,Z5473,Z294,Z294⟩,⟨(R u32 Z1215 32),(R Z6194 u74 74),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2104 u33 33) u57 57) u169 169),(R Z7050 u74 74),(R (R (R Z2104 u33 33) u57 57) u169 169),(R (R (R Z2104 u33 33) u57 57) u169 169)⟩,⟨(R Z3260 u125 125),Z7665,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u9 Z513 9),Z5628,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u32 Z1535 32),Z6462,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R (R Z7180 u74 74) u75 75),Z2295,Z2295⟩,Z4572⟩,⟨⟨Z765,Z5786,Z765,Z765⟩,⟨Z1762,(R Z6764 u75 75),Z1762,Z1762⟩,⟨(R u112 Z2481 112),(R (R Z7301 u75 75) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z5028⟩⟩,⟨⟨⟨Z177,Z5372,Z177,Z177⟩,⟨Z1082,(R Z6036 u74 74),Z1082,Z1082⟩,⟨Z1959,Z6934,Z1959,Z1959⟩,⟨Z3031,Z7472,Z3031,Z3031⟩⟩,⟨⟨Z335,Z5505,Z335,Z335⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6240 u75 75),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2165,Z7072,Z2165,Z2165⟩,⟨Z3395,(R Z7757 u116 116),Z3395,Z3395⟩⟩,⟨⟨(R Z616 u75 75),Z5702,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1600 96),Z6576,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u125 125),(R Z7203 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z4745⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5816,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1810,(R Z6787 u116 116),Z1810,Z1810⟩,⟨(R (R Z2574 u116 116) u118 118),(R (R Z7326 u75 75) u116 116),(R (R Z2574 u116 116) u118 118),(R (R Z2574 u116 116) u118 118)⟩,Z5158⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5403,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1122,(R Z6080 u116 116),Z1122,Z1122⟩,⟨Z2004,Z6968,Z2004,Z2004⟩,⟨Z3077,Z7532,Z3077,Z3077⟩⟩,⟨⟨Z354,Z5547,Z354,Z354⟩,⟨Z1395,Z6296,Z1395,Z1395⟩,⟨Z2203,(R Z7101 u116 116),Z2203,Z2203⟩,Z3528⟩,⟨⟨Z654,Z5734,Z654,Z654⟩,⟨(R u96 Z1649 96),Z6704,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2388 112),(R Z7229 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z4848⟩,⟨⟨(R Z934 u81 81),Z5837,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1844,Z6826,Z1844,Z1844⟩,⟨(R u54 Z2749 54),(R Z7362 u75 75),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z5225⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5427,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u55 Z1164 55),Z6140,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨(R u48 Z2045 48),Z7006,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3158,(R Z7621 u116 116),Z3158,Z3158⟩⟩,⟨⟨Z404,Z5574,Z404,Z404⟩,⟨(R u96 Z1456 96),Z6376,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2240 u75 75),(R Z7139 u116 116),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3762⟩,⟨⟨Z706,Z5760,Z706,Z706⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),Z6740,(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2434 112),(R Z7265 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4906⟩,⟨⟨(R Z985 u81 81),Z5865,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6887,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u55 (R u54 Z2843 54) 55),Z7401,(R u55 (R u54 Z2843 54) 55),(R u55 (R u54 Z2843 54) 55)⟩,Z5285⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34857 ok34857)
