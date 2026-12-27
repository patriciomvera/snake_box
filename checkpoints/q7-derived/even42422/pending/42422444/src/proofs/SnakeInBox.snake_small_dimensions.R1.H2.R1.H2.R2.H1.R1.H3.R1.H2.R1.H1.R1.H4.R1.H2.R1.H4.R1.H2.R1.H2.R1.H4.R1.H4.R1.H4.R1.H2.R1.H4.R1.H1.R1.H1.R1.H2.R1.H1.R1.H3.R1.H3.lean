import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s20737 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 9298140911126400680014) (lf 2113540) (lf 2113540)) (node (lf 16174686381) (lf 747672313121783816) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066907) (lf 135247849947158) (lf 122610245066907) (lf 122610245066907)) (lf 3457353)) (node (node (lf 43433863553039) (lf 88520216100878) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124085) (lf 891789699415851020) (lf 4094124085) (lf 4094124085)) (node (lf 16712081577) (lf 1098968476816916516) (lf 16712081577) (lf 16712081577)) (lf 5756068777307456864272)) (node (node (lf 1270064576834273307) (lf 90168611422244) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 117661570236615) (lf 891790799732785166) (lf 117661570236615) (lf 117661570236615)) (node (lf 9445854497302812229816) (lf 108859033698354) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9297870667660967264284)) (node (node (lf 100617059360903) (lf 630578716099051528) (lf 100617059360903) (lf 100617059360903)) (node (lf 185823505596499) (lf 108859033698324) (lf 185823505596499) (lf 185823505596499)) (lf 3440913) (lf 9371765739143089799212))) (node (node (node (lf 13356032135) (lf 725156514947497992) (lf 13356032135) (lf 13356032135)) (node (lf 134702591025317) (lf 945830695786921992) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832804045) (lf 738675009471676442) (lf 14832804045) (lf 14832804045)) (lf 3424599)) (node (node (lf 7600842271574581174406) (lf 108862456250388) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16980091037) (lf 738668406630416398) (lf 16980091037) (lf 16980091037)) (node (lf 62129856700463) (lf 945846088949710884) (lf 62129856700463) (lf 62129856700463)) (lf 8043699229632225706000)) (node (node (lf 33537050976269) (lf 141300532297778) (lf 33537050976269) (lf 33537050976269)) (node (lf 1486237360290627659) (lf 90162369576980) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1153060609204125884) (lf 8188166194) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 7600977378459460927516)) (node (node (lf 12416524455) (lf 74768267247624) (lf 12416524455) (lf 12416524455)) (node (lf 16443416787) (lf 134148204118036) (lf 16443416787) (lf 16443416787)) (lf 3522841) (lf 9372026949020989390894))) (node (node (node (lf 110512261243017) (lf 141296371859464) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802102669479) (lf 891789696731086860) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038159) (lf 9002902905366661087258) (lf 14967038159) (lf 14967038159)) (lf 3482023)) (node (node (lf 29138736029701) (lf 108862456250390) (lf 29138736029701) (lf 29138736029701)) (node (lf 516145) (lf 7748326143371455447054) (lf 516145) (lf 516145)) (node (lf 7852433461) (lf 91266713272358) (lf 7852433461) (lf 7852433461)) (lf 7895918115857467949080)) (node (node (lf 86441664234464075638292494) (lf 141300532609094) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 61028197556239) (lf 1107970178647539732) (lf 61028197556239) (lf 61028197556239)) (node (lf 1056893) (lf 1098987168917782598) (lf 1056893) (lf 1056893)) (lf 6862999530218191224862)) (node (node (lf 90673421238059478307602444) (lf 74771756924936) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 135804653068499) (lf 90167201529878) (lf 135804653068499) (lf 135804653068499)) (lf 3326247) (lf 9298086854736732602422))) (node (node (node (lf 42334217805837) (lf 1157540562351046668) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416639145) (lf 7305658327697637818380) (lf 12416639145) (lf 12416639145)) (node (lf 2105567) (lf 9076897047244492931098) (lf 2105567) (lf 2105567)) (lf 3195259)) (node (node (lf 1252047979033067543) (lf 747686059164614682) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 2105521) (lf 747675608435441678) (lf 2105521) (lf 2105521)) (node (lf 140204444672215) (lf 945847188595556390) (lf 140204444672215) (lf 140204444672215)) (lf 8043744270026546003992)) (node (node (lf 1351717) (lf 115456103563297) (lf 1351717) (lf 1351717)) (node (lf 7583965201) (lf 91266713174036) (lf 7583965201) (lf 7583965201)) (node (lf 3350935) (lf 1098993765584846930) (lf 3350935) (lf 3350935)) (lf 9371864810638310735902)) (node (node (lf 12819226767) (lf 7305649318299359805448) (lf 12819226767) (lf 12819226767)) (node (lf 14564384981) (lf 7248166934) (lf 14564384981) (lf 14564384981)) (lf 3359035) (lf 8855419042361449857082)))) (node (node (node (node (lf 9799024774) (lf 9372081009808703979598) (lf 9799024774) (lf 9799024774)) (node (lf 32439284441139) (lf 74774038855688) (lf 32439284441139) (lf 32439284441139)) (node (lf 122060489244826) (lf 8188182550) (lf 122060489244826) (lf 122060489244826)) (lf 3260747)) (node (node (lf 1216014783430770703) (lf 141296774512654) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8389107765) (lf 76973062307852) (lf 8389107765) (lf 8389107765)) (node (lf 16644964520) (lf 7748524313849688014884) (lf 16644964520) (lf 16644964520)) (lf 8043465042451602014224)) (node (node (lf 102814874558611) (lf 891803996489564198) (lf 102814874558611) (lf 102814874558611)) (node (lf 1646665) (lf 78073513459726) (lf 1646665) (lf 1646665)) (node (lf 69827243499579) (lf 7248363570) (lf 69827243499579) (lf 69827243499579)) (lf 8043555121041219354652)) (node (node (lf 100067236438150) (lf 7305541231908302716936) (lf 100067236438150) (lf 100067236438150)) (node (lf 117661972979858) (lf 7248363540) (lf 117661972979858) (lf 117661972979858)) (lf 3178773) (lf 9298140892434703007788))) (node (node (node (lf 40134925950981) (lf 141296371138568) (lf 40134925950981) (lf 40134925950981)) (node (lf 134153036562613) (lf 1098953083654602760) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832738461) (lf 747682207786909722) (lf 14832738461) (lf 14832738461)) (lf 3440993)) (node (node (lf 82208726765350394861289480) (lf 10805411860) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 4228309039) (lf 1098956382188765198) (lf 4228309039) (lf 4228309039)) (node (lf 1974385) (lf 945846089889234980) (lf 1974385) (lf 1974385)) (lf 9371873810140984098832)) (node (node (lf 103914386186381) (lf 17247862834) (lf 103914386186381) (lf 103914386186381)) (node (lf 181425459019851) (lf 115454224023572) (lf 181425459019851) (lf 181425459019851)) (node (lf 69827243729007) (lf 134148606820402) (lf 69827243729007) (lf 69827243729007)) (lf 8043744272225569259548)) (node (node (lf 12416524453) (lf 74770146295816) (lf 12416524453) (lf 12416524453)) (node (lf 1761367) (lf 738675003700232214) (lf 1761367) (lf 1761367)) (lf 3391773) (lf 9371864822732938641460))) (node (node (node (lf 900812294652502150) (lf 88519813840904) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 135252682408119) (lf 1107962482066096140) (lf 135252682408119) (lf 135252682408119)) (node (lf 14966972575) (lf 84669643702298) (lf 14966972575) (lf 14966972575)) (lf 3211639)) (node (node (lf 46732801187861) (lf 115459526115350) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564857) (lf 693632416128122894) (lf 1564857) (lf 1564857)) (node (lf 136905641074869) (lf 891803992932794406) (lf 136905641074869) (lf 136905641074869)) (lf 7600842268271616311320)) (node (node (lf 999903581619609754) (lf 1157559257941311558) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 122059751022790) (lf 891802890870751252) (lf 122059751022790) (lf 122059751022790)) (node (lf 2105597) (lf 1098993765584617546) (lf 2105597) (lf 2105597)) (lf 7379535385880762466334)) (node (node (lf 12684992653) (lf 1107960283042856968) (lf 12684992653) (lf 12684992653)) (node (lf 999917878962176198) (lf 90168141053974) (lf 999917878962176198) (lf 999917878962176198)) (lf 3391789) (lf 9298122883533751631926))) (node (node (node (lf 112710479093899) (lf 88520215658510) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622745) (lf 9002758782482003574796) (lf 12416622745) (lf 12416622745)) (node (lf 2105565) (lf 747687703063347236) (lf 2105565) (lf 2105565)) (lf 3309947)) (node (node (lf 84628054252200188107210772) (lf 141297579835418) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 14228750536) (lf 9002758783581515202574) (lf 14228750536) (lf 14228750536)) (node (lf 139654621749430) (lf 91266847965222) (lf 139654621749430) (lf 139654621749430)) (lf 9372080980121890029592)) (node (node (lf 10773132750418941878276) (lf 141301338030162) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14027448465) (lf 91267652698132) (lf 14027448465) (lf 14027448465)) (node (lf 3514795) (lf 8188182636) (lf 3514795) (lf 3514795)) (lf 8043744273325080887326)) (node (node (lf 3288719377) (lf 738665113061720072) (lf 3288719377) (lf 3288719377)) (node (lf 16711885013) (lf 108858899480598) (lf 16711885013) (lf 16711885013)) (lf 3375425) (lf 9372026955618059157562)))) (node (node (node (node (lf 1409392645) (lf 9372026971011221946454) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 7748524298456525225992) (lf 1482805) (lf 1482805)) (node (lf 6241820749) (lf 738675004639838234) (lf 6241820749) (lf 6241820749)) (lf 3457357)) (node (node (lf 113811198713999) (lf 141296774627342) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107373) (lf 9002956940865608237068) (lf 12685107373) (lf 12685107373)) (node (lf 8389533805) (lf 9076689887159191650340) (lf 8389533805) (lf 8389533805)) (lf 6862900443329807499280)) (node (node (lf 6862900449933387776138) (lf 91270270517286) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1646791) (lf 78072708431886) (lf 1646791) (lf 1646791)) (node (lf 1702429936633724986) (lf 8187887666) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 7379535384781250838556)) (node (node (lf 31338833174537) (lf 9076428662987640897544) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135158293) (lf 115455969345556) (lf 64327135158293) (lf 64327135158293)) (lf 3211543) (lf 8043618181331607306286))) (node (node (node (lf 9740061028098951421956) (lf 747686057956655112) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1499191) (lf 74774978871304) (lf 1499191) (lf 1499191)) (node (lf 8523604059) (lf 891797393312727066) (lf 8523604059) (lf 8523604059)) (lf 3539297)) (node (node (lf 114908697059469) (lf 141303619682324) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819325111) (lf 78072573509646) (lf 12819325111) (lf 12819325111)) (node (lf 2007157) (lf 1098968476817408036) (lf 2007157) (lf 2007157)) (lf 6346382606463792283672)) (node (node (lf 1302559) (lf 141303753916466) (lf 1302559) (lf 1302559)) (node (lf 12249124504285802504204) (lf 8187461652) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 69826975227999) (lf 1107994367903744070) (lf 69826975227999) (lf 69826975227999)) (lf 9371927859933582409756)) (node (node (lf 1433773) (lf 74774038609928) (lf 1433773) (lf 1433773)) (node (lf 47834326425623) (lf 84669643309078) (lf 47834326425623) (lf 47834326425623)) (lf 3522847) (lf 9372080995515052818484))) (node (node (node (lf 1155211) (lf 88520081457164) (lf 1155211) (lf 1155211)) (node (lf 3825655833) (lf 945832893064855564) (lf 3825655833) (lf 3825655833)) (node (lf 778321) (lf 945840591391571994) (lf 778321) (lf 778321)) (lf 3375481)) (node (node (lf 10182981059645284720644) (lf 10805428246) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1548473) (lf 7748371179367729233934) (lf 1548473) (lf 1548473)) (node (lf 138554908508340) (lf 891803993872318502) (lf 138554908508340) (lf 138554908508340)) (lf 7527109335172172431384)) (node (node (lf 270367) (lf 115459526115402) (lf 270367) (lf 270367)) (node (lf 999913480378695822) (lf 90167335747604) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 3195139) (lf 134148204101706) (lf 3195139) (lf 3195139)) (lf 7896044219945569435678)) (node (node (lf 1433647) (lf 693629112761401352) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 91266713174038) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3162419) (lf 9372026953419035902006))) (node (node (node (lf 774704907479523466) (lf 725164211931660302) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1531963) (lf 945832893065084940) (lf 1531963) (lf 1531963)) (node (lf 1777825) (lf 9002758795676143108132) (lf 1777825) (lf 1777825)) (lf 3416479)) (node (node (lf 118759605141657) (lf 891802896977936420) (lf 118759605141657) (lf 118759605141657)) (node (lf 1630279) (lf 78070292037646) (lf 1630279) (lf 1630279)) (node (lf 13872528070710259515480) (lf 1098969576329035814) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 6862900449926877265948)) (node (node (lf 12081004709) (lf 10805526636) (lf 12081004709) (lf 12081004709)) (node (lf 16174948553) (lf 7248166932) (lf 16174948553) (lf 16174948553)) (lf 3211529) (lf 9371927861033094037534)) (node (node (lf 3288670225) (lf 747672308289945608) (lf 3288670225) (lf 3288670225)) (node (lf 67626206978123) (lf 115454224449558) (lf 67626206978123) (lf 67626206978123)) (lf 3506497) (lf 9372026965513663807564)))) (node (node (node (node (lf 11208302727) (lf 9372063014101892137072) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412517) (lf 945830694042025992) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369885) (lf 738675008532152346) (lf 8389369885) (lf 8389369885)) (lf 3277139)) (node (node (lf 6420178585566483398790) (lf 90170758299668) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12685058205) (lf 76974002110476) (lf 12685058205) (lf 12685058205)) (node (lf 8389501005) (lf 90167336058916) (lf 8389501005) (lf 8389501005)) (lf 9371765723749927010320)) (node (node (lf 8043618171440365453450) (lf 1157560355305472038) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13490512009) (lf 1098956382189502478) (lf 13490512009) (lf 13490512009)) (node (lf 68727329366077) (lf 115456908869682) (lf 68727329366077) (lf 68727329366077)) (lf 9150422815860589019164)) (node (node (lf 101716168335525) (lf 639585917232857096) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564368595) (lf 7382859796) (lf 14564368595) (lf 14564368595)) (lf 3408153) (lf 8043708253324154880046))) (node (node (node (lf 92918464454791) (lf 1157533965012746248) (lf 92918464454791) (lf 92918464454791)) (node (lf 65424633258023) (lf 76967290503180) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523603999) (lf 891797393581326362) (lf 8523603999) (lf 8523603999)) (lf 3342703)) (node (node (lf 14161240211) (lf 141298250317846) (lf 14161240211) (lf 14161240211)) (node (lf 17114325175) (lf 6051225688587089690638) (lf 17114325175) (lf 17114325175)) (node (lf 66528305913909) (lf 1107975676474867748) (lf 66528305913909) (lf 66528305913909)) (lf 8043483061248158040088)) (node (node (lf 34636696870927) (lf 141300532330566) (lf 34636696870927) (lf 34636696870927)) (node (lf 1695823) (lf 891797393312530452) (lf 1695823) (lf 1695823)) (node (lf 1153061708849987774) (lf 108859034009670) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 8043537107742221467678)) (node (node (lf 102266259734666) (lf 74774978134024) (lf 102266259734666) (lf 102266259734666)) (node (lf 103367511432038939215151126) (lf 90163309215766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211559) (lf 7896134305132256542774))) (node (node (node (lf 1155085) (lf 747686058225090572) (lf 1155085) (lf 1155085)) (node (lf 3825541145) (lf 693631315676971020) (lf 3825541145) (lf 3825541145)) (node (lf 106390194915959185433296928) (lf 1098962979259252762) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3473785)) (node (node (lf 47832447000599) (lf 135250735710230) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515697) (lf 9076536752677232869390) (lf 1515697) (lf 1515697)) (node (lf 66528440148023) (lf 1098969576328740902) (lf 66528440148023) (lf 66528440148023)) (lf 9298077831044803428376)) (node (node (lf 1319071) (lf 135250735710282) (lf 1319071) (lf 1319071)) (node (lf 7583965261) (lf 91262820859924) (lf 7583965261) (lf 7583965261)) (node (lf 3260675) (lf 135248118464586) (lf 3260675) (lf 3260675)) (lf 9297996769550045495326)) (node (node (lf 11879702671) (lf 9076491713382424199176) (lf 11879702671) (lf 11879702671)) (node (lf 5973385241) (lf 91267652698134) (lf 5973385241) (lf 5973385241)) (lf 3326259) (lf 8043708259921224646714))) (node (node (node (lf 918828892453732493) (lf 88520215904270) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11585104751533025091610) (lf 76974001635340) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 958573) (lf 90164919943204) (lf 958573) (lf 958573)) (lf 3359103)) (node (node (lf 32437673631771) (lf 945846092506480676) (lf 32437673631771) (lf 32437673631771)) (node (lf 118211393167559) (lf 1098956382189010958) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712130805) (lf 1107976775986495526) (lf 16712130805) (lf 16712130805)) (lf 7895918118056491204636)) (node (node (lf 161631833538599) (lf 17247977582) (lf 161631833538599) (lf 161631833538599)) (node (lf 50033618231379) (lf 8187691028) (lf 50033618231379) (lf 50033618231379)) (lf 3211535) (lf 9371765736944066543656)) (node (node (lf 11879702697) (lf 747672312182259720) (lf 11879702697) (lf 11879702697)) (node (lf 50033349713947) (lf 115455969345558) (lf 50033349713947) (lf 50033349713947)) (lf 3227975) (lf 9150548944137946316878))))) (node (node (node (node (node (lf 1138823) (lf 9371927887421373104206) (lf 1138823) (lf 1138823)) (node (lf 11879653521) (lf 891787497708077064) (lf 11879653521) (lf 11879653521)) (node (lf 122060556427474) (lf 8188166166) (lf 122060556427474) (lf 122060556427474)) (lf 3539273)) (node (node (lf 43433863667727) (lf 141296774234126) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094124061) (lf 9002902897670079692812) (lf 4094124061) (lf 4094124061)) (node (lf 16174882985) (lf 1107975676205875236) (lf 16174882985) (lf 16174882985)) (lf 6346364587667236257808)) (node (node (lf 1270064576834289691) (lf 141298250924068) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 113263121064070) (lf 78072573935630) (lf 113263121064070) (lf 113263121064070)) (node (lf 69827377979483) (lf 1098987168514752562) (lf 69827377979483) (lf 69827377979483)) (lf 9371657643955939688476)) (node (node (lf 100067236446375) (lf 6051162634893771505672) (lf 100067236446375) (lf 100067236446375)) (node (lf 120410953392339) (lf 1098987168514752532) (lf 120410953392339) (lf 120410953392339)) (lf 3457297) (lf 8043618180232095678508))) (node (node (node (lf 1122313) (lf 1157502079175065608) (lf 1122313) (lf 1122313)) (node (lf 134702859460773) (lf 945830695921139720) (lf 134702859460773) (lf 134702859460773)) (node (lf 16980353237) (lf 7305658335394219212826) (lf 16980353237) (lf 16980353237)) (lf 3318163)) (node (node (lf 7600842271574514024582) (lf 141300532297748) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228341815) (lf 747675606019375118) (lf 4228341815) (lf 4228341815)) (node (lf 69826438094895) (lf 945846089083928612) (lf 69826438094895) (lf 69826438094895)) (lf 9298077826646756917264)) (node (node (lf 85837127663781805736280084) (lf 10805133362) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1486237360290627659) (lf 91262015422484) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 140754468700348) (lf 134148204118066) (lf 140754468700348) (lf 140754468700348)) (lf 8043699236229295472668)) (node (node (lf 11342766217) (lf 693629111150739464) (lf 11342766217) (lf 11342766217)) (node (lf 16443449557) (lf 135247849963540) (lf 16443449557) (lf 16443449557)) (lf 3244315) (lf 9372080992216517935150))) (node (node (node (lf 756688309946753158) (lf 141296371875848) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 135802505322663) (lf 945832893064839180) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587351) (lf 9076689881661633511450) (lf 17114587351) (lf 17114587351)) (lf 3506545)) (node (node (lf 46730922074117) (lf 141300532297750) (lf 46730922074117) (lf 46730922074117)) (node (lf 499761) (lf 693632415188598798) (lf 499761) (lf 499761)) (node (lf 13724936103172250435636) (lf 1098969576328544294) (lf 13724936103172250435636) (lf 13724936103172250435636)) (lf 8043492068447412797464)) (node (node (lf 86441664369572614550798358) (lf 108862456578118) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 61028197523471) (lf 84670582833172) (lf 61028197523471) (lf 61028197523471)) (node (lf 1056889) (lf 1107994368172539974) (lf 1056889) (lf 1056889)) (lf 8043591150937750011934)) (node (node (lf 11879686309) (lf 945830694041600008) (lf 11879686309) (lf 11879686309)) (node (lf 135804116164807) (lf 90167335747606) (lf 135804116164807) (lf 135804116164807)) (lf 3424553) (lf 9371900852629469298742))) (node (node (node (lf 9887797121270329483268) (lf 141296640294924) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12416639129) (lf 747674508923813900) (lf 12416639129) (lf 12416639129)) (node (lf 1826977) (lf 1107970178916728858) (lf 1826977) (lf 1826977)) (lf 3219847)) (node (node (lf 1252047979033116695) (lf 891801247240732698) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 2105505) (lf 7748380186566983991310) (lf 2105505) (lf 2105505)) (node (lf 140204444672183) (lf 9002956955159259398182) (lf 140204444672183) (lf 140204444672183)) (lf 9371927857734559154200)) (node (node (lf 3557105701) (lf 115457378861138) (lf 3557105701) (lf 3557105701)) (node (lf 14027448525) (lf 91266847391764) (lf 14027448525) (lf 14027448525)) (node (lf 3416479) (lf 1108000964973805650) (lf 3416479) (lf 3416479)) (lf 8043708244528061857822)) (node (node (lf 105015105872015) (lf 738665110645800968) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564384969) (lf 7382384662) (lf 14564384969) (lf 14564384969)) (lf 3506491) (lf 9150566947541339553850)))) (node (node (node (node (lf 872488965) (lf 9372026969911710318676) (lf 872488965) (lf 872488965)) (node (lf 168228903354419) (lf 74774173073416) (lf 168228903354419) (lf 168228903354419)) (node (lf 6241869909) (lf 1108019656671526934) (lf 6241869909) (lf 6241869909)) (lf 3293515)) (node (node (lf 87420906365063) (lf 141296774529038) (lf 87420906365063) (lf 87420906365063)) (node (lf 8389107757) (lf 1098955282677579788) (lf 8389107757) (lf 8389107757)) (node (lf 16107765928) (lf 891802893421166628) (lf 16107765928) (lf 16107765928)) (lf 5829873768000938803216)) (node (node (lf 120407060603027) (lf 1157533967026012198) (lf 120407060603027) (lf 120407060603027)) (node (lf 1477229061658451976) (lf 945833994321805326) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1702429936701104218) (lf 7382581298) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 6862999529118679597084)) (node (node (lf 1384489) (lf 7748263089678137262088) (lf 1384489) (lf 1384489)) (node (lf 119860996235410) (lf 134148203823124) (lf 119860996235410) (lf 119860996235410)) (lf 3277077) (lf 9372026947921477763116))) (node (node (node (lf 22541666230281) (lf 88519813021704) (lf 22541666230281) (lf 22541666230281)) (node (lf 134152768102564) (lf 1107960283043561480) (lf 134152768102564) (lf 134152768102564)) (node (lf 16980353181) (lf 9002758790178584969242) (lf 16980353181) (lf 16980353181)) (lf 3473761)) (node (node (lf 82209907429036952849072140) (lf 17247862804) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228309023) (lf 738668406630432782) (lf 4228309023) (lf 4228309023)) (node (lf 13577380161132323012656) (lf 90167336337444) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 9372026932528314974224)) (node (node (lf 121506572230797) (lf 17247879218) (lf 121506572230797) (lf 121506572230797)) (node (lf 1679437) (lf 7247937556) (lf 1679437) (lf 1679437)) (node (lf 69827243728959) (lf 135248118464562) (lf 69827243728959) (lf 69827243728959)) (lf 8855419025868775440412)) (node (node (lf 11342749833) (lf 891787497707831304) (lf 11342749833) (lf 11342749833)) (node (lf 48934106587207) (lf 747682203089190934) (lf 48934106587207) (lf 48934106587207)) (lf 3440925) (lf 9298086853637220974644))) (node (node (node (lf 900812294652559497) (lf 725157614727577612) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 135252279746726) (lf 747674506507763724) (lf 135252279746726) (lf 135252279746726)) (node (lf 17114587295) (lf 84669777920026) (lf 17114587295) (lf 17114587295)) (lf 3252619)) (node (node (lf 46732801122309) (lf 141301337702422) (lf 46732801122309) (lf 46732801122309)) (node (lf 1564849) (lf 738668407570071566) (lf 1564849) (lf 1564849)) (node (lf 138555110105300) (lf 891803993067012134) (lf 138555110105300) (lf 138555110105300)) (lf 7600878297068635340824)) (node (node (lf 8191210140627843104910) (lf 1157560357452955718) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 999913480378695822) (lf 90164919828500) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2105593) (lf 1108000964973576266) (lf 2105593) (lf 2105593)) (lf 7527109338470707314718)) (node (node (lf 97318390243469) (lf 74774978150408) (lf 97318390243469) (lf 97318390243469)) (node (lf 1108007568621101266) (lf 891803990382395414) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3506477) (lf 9371909859828724056118))) (node (node (node (lf 95118293082253) (lf 141296773791758) (lf 95118293082253) (lf 95118293082253)) (node (lf 16711622837) (lf 747674512145039372) (lf 16711622837) (lf 16711622837)) (node (lf 1810593) (lf 7748380198661611896868) (lf 1810593) (lf 1810593)) (lf 3342715)) (node (node (lf 84628054252200188107210760) (lf 88521021800474) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1671368) (lf 9076545759876487626766) (lf 1671368) (lf 1671368)) (node (lf 136356019486902) (lf 1098969576329019430) (lf 136356019486902) (lf 136356019486902)) (lf 6346391615862070296604)) (node (node (lf 99517413531813) (lf 10805428332) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027432137) (lf 108856349179924) (lf 14027432137) (lf 14027432137)) (node (lf 3547567) (lf 134148606820460) (lf 3547567) (lf 3547567)) (lf 8855419026968287068190)) (node (node (lf 7583703087) (lf 9002749773083725561864) (lf 7583703087) (lf 7583703087)) (node (lf 14564368537) (lf 1098987168514752534) (lf 14564368537) (lf 14564368537)) (lf 3408193) (lf 9372026963314640552008)))) (node (node (node (node (lf 2483134469) (lf 9372081014206750490710) (lf 2483134469) (lf 2483134469)) (node (lf 31339638579237) (lf 891787500258377736) (lf 31339638579237) (lf 31339638579237)) (node (lf 8389369941) (lf 7305649328194964455450) (lf 8389369941) (lf 8389369941)) (lf 3490125)) (node (node (lf 96217938911367) (lf 10804707348) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685107357) (lf 9076743917160580661260) (lf 12685107357) (lf 12685107357)) (node (lf 68727060930637) (lf 891802894360690724) (lf 68727060930637) (lf 68727060930637)) (lf 8043492064049366286352)) (node (node (lf 8043492070650799079562) (lf 141298385141798) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13490512009) (lf 1098956382189486094) (lf 13490512009) (lf 13490512009)) (node (lf 2072701) (lf 115455969345586) (lf 2072701) (lf 2072701)) (lf 7527109337371195686940)) (node (node (lf 10920724719606218145800) (lf 639585915219591176) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 64327403610133) (lf 115456103563284) (lf 64327403610133) (lf 64327403610133)) (lf 3277079) (lf 9297996778346138517550))) (node (node (node (lf 9740205143287027277828) (lf 88519813251080) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 31339772796967) (lf 1098953084057321480) (lf 31339772796967) (lf 31339772796967)) (node (lf 6376087583) (lf 84667361804314) (lf 6376087583) (lf 6376087583)) (lf 3211631)) (node (node (lf 7674638256168252850316) (lf 10805526548) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325179) (lf 78072707727374) (lf 17114325179) (lf 17114325179)) (node (lf 8389599349) (lf 90168141660196) (lf 8389599349) (lf 8389599349)) (lf 6862891440528599253016)) (node (node (lf 17044242358287) (lf 10805526578) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027432077) (lf 738675003700232212) (lf 14027432077) (lf 14027432077)) (node (lf 115457138711704186634616894) (lf 945864780647383110) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9372026939125384740892)) (node (node (lf 1532077) (lf 74774172827656) (lf 1532077) (lf 1532077)) (node (lf 65426781003799) (lf 1098962979258581014) (lf 65426781003799) (lf 65426781003799)) (lf 3178789) (lf 8043618185729653817398))) (node (node (node (lf 10403045515) (lf 141296639590412) (lf 10403045515) (lf 10403045515)) (node (lf 3825639465) (lf 76973061881868) (lf 3825639465) (lf 3825639465)) (node (lf 761945) (lf 945840591525789722) (lf 761945) (lf 761945)) (lf 3408249)) (node (node (lf 10182981059645553156100) (lf 17247879190) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1548465) (lf 738668411462385678) (lf 1548465) (lf 1548465)) (node (lf 2023543) (lf 945847186716442662) (lf 2023543) (lf 2023543)) (lf 8043618169236979400728)) (node (node (lf 270365) (lf 10805428298) (lf 270365) (lf 270365)) (node (lf 122059683840142) (lf 1098968476816801812) (lf 122059683840142) (lf 122059683840142)) (node (lf 3219847) (lf 135247849947210) (lf 3219847) (lf 3219847)) (lf 8043618172535514284062)) (node (node (lf 61027123585063) (lf 7305604282303086018568) (lf 61027123585063) (lf 61027123585063)) (node (lf 5973401685) (lf 91266847391766) (lf 5973401685) (lf 5973401685)) (lf 3195187) (lf 9372062982216054931510))) (node (node (node (lf 918820095555379338) (lf 738678859104550926) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 67624059232307) (lf 76973062111244) (lf 67624059232307) (lf 67624059232307)) (node (lf 2105553) (lf 9076545771971115532324) (lf 2105553) (lf 2105553)) (lf 3473789)) (node (node (lf 972878685320454280) (lf 1157533966891794468) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 179225630408775) (lf 945833992576712718) (lf 179225630408775) (lf 179225630408775)) (node (lf 113643749955258445950812216) (lf 91267653287974) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7379409283991684235292)) (node (node (lf 1368103) (lf 17247977580) (lf 1368103) (lf 1368103)) (node (lf 14027399313) (lf 7382384660) (lf 14027399313) (lf 14027399313)) (lf 3195149) (lf 9372026940224896368670)) (node (node (lf 7583703081) (lf 7305658325498614562824) (lf 7583703081) (lf 7583703081)) (node (lf 52232909905995) (lf 7248363542) (lf 52232909905995) (lf 52232909905995)) (lf 3522881) (lf 9372062994310682837068)))) (node (node (node (node (lf 13355786375) (lf 9372081028500401651824) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412501) (lf 74774039052296) (lf 64324987412501) (lf 64324987412501)) (node (lf 14832853205) (lf 738675008666370074) (lf 14832853205) (lf 14832853205)) (lf 3293523)) (node (node (lf 7600770206283894702214) (lf 90168610816020) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16980091061) (lf 1098955282677874700) (lf 16980091061) (lf 16980091061)) (node (lf 68726792233005) (lf 1098968476817113124) (lf 68726792233005) (lf 68726792233005)) (lf 7527109330774125920272)) (node (node (lf 8043618172539877081226) (lf 91270270631974) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1712329) (lf 78073513754638) (lf 1712329) (lf 1712329)) (node (lf 114852675792889672658288700) (lf 7382859826) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9297996768450533867548)) (node (node (lf 92919941079177) (lf 7748272096877392019464) (lf 92919941079177) (lf 92919941079177)) (node (lf 134704738771155) (lf 134148204101652) (lf 134704738771155) (lf 134704738771155)) (lf 3424537) (lf 9150512897748741242926))) (node (node (node (lf 110510650499207) (lf 88519813447688) (lf 110510650499207) (lf 110510650499207)) (node (lf 65424633258007) (lf 738667307118788620) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967070935) (lf 7748524308352129875994) (lf 14967070935) (lf 14967070935)) (lf 3375473)) (node (node (lf 14094123155) (lf 91270269943830) (lf 14094123155) (lf 14094123155)) (node (lf 17114325167) (lf 6125012664882062114830) (lf 17114325167) (lf 17114325167)) (node (lf 8389566549) (lf 891803990382493734) (lf 8389566549) (lf 8389566549)) (lf 6641539518842936737816)) (node (node (lf 52228882915343) (lf 945864784204152902) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535523139655) (lf 84667361607700) (lf 44535523139655) (lf 44535523139655)) (node (lf 140754602934462) (lf 1098987168515063878) (lf 140754602934462) (lf 140754602934462)) (lf 6862963501421172195358)) (node (node (lf 1417261) (lf 693629111150755848) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 891802890870751254) (lf 119311441748167) (lf 119311441748167)) (lf 3227943) (lf 8043708257722201391158))) (node (node (node (lf 24740957921293) (lf 88520081686540) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120639529) (lf 738667308058443788) (lf 8120639529) (lf 8120639529)) (node (lf 1827037) (lf 1107970178648211482) (lf 1827037) (lf 1827037)) (lf 3506553)) (node (node (lf 47832447049751) (lf 141303753916438) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515681) (lf 738668412401909774) (lf 1515681) (lf 1515681)) (node (lf 69826975031351) (lf 1107976775717699622) (lf 69826975031351) (lf 69826975031351)) (lf 9371864807339775852568)) (node (node (lf 1319069) (lf 141303753916490) (lf 1319069) (lf 1319069)) (node (lf 5436448785) (lf 891803990382395412) (lf 5436448785) (lf 5436448785)) (node (lf 3293443) (lf 115456103776338) (lf 3293443) (lf 3293443)) (lf 9371783745845017919518)) (node (node (lf 97318524477583) (lf 693629117593239560) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120901705) (lf 108856349179926) (lf 8120901705) (lf 8120901705)) (lf 3391797) (lf 9298086856935755857978))) (node (node (node (lf 1171471) (lf 141296774037518) (lf 1171471) (lf 1171471)) (node (lf 12685107355) (lf 891789696999931916) (lf 12685107355) (lf 12685107355)) (node (lf 892965) (lf 945846087204618276) (lf 892965) (lf 892965)) (lf 3383707)) (node (node (lf 50029859676187) (lf 945846090358997028) (lf 50029859676187) (lf 50029859676187)) (node (lf 113812943986823) (lf 78073513263118) (lf 113812943986823) (lf 113812943986823)) (node (lf 16712130777) (lf 108856617779250) (lf 16712130777) (lf 16712130777)) (lf 8043492070646436053020)) (node (node (lf 100617059377319) (lf 141303619731572) (lf 100617059377319) (lf 100617059377319)) (node (lf 1522266157846528083) (lf 108856617779220) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3244303) (lf 8043618178033072422952)) (node (node (lf 16174686383) (lf 747672312316477448) (lf 16174686383) (lf 16174686383)) (node (lf 67626072694811) (lf 1098993765584617494) (lf 67626072694811) (lf 67626072694811)) (lf 3260743) (lf 9298122896727891165262))))) (node (node (node (node (node (lf 1204359) (lf 9372026966613175435342) (lf 1204359) (lf 1204359)) (node (lf 16174686377) (lf 74771757154312) (lf 16174686377) (lf 16174686377)) (node (lf 122060556427418) (lf 134148204118038) (lf 122060556427418) (lf 122060556427418)) (lf 3195211)) (node (node (lf 1216014782356914191) (lf 945844441963970574) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8389107771) (lf 9076689873965052117004) (lf 8389107771) (lf 8389107771)) (node (lf 16711753897) (lf 90168141168676) (lf 16711753897) (lf 16711753897)) (lf 7526956208386795044880)) (node (node (lf 87421711769747) (lf 91270270042150) (lf 87421711769747) (lf 87421711769747)) (node (lf 117661167575174) (lf 78072708153358) (lf 117661167575174) (lf 117661167575174)) (node (lf 69827377979451) (lf 108859839004722) (lf 69827377979451) (lf 69827377979451)) (lf 6862945485923151052828)) (node (node (lf 95668787273862) (lf 6124949611188743929864) (lf 95668787273862) (lf 95668787273862)) (node (lf 118211795902611) (lf 108859839004692) (lf 118211795902611) (lf 118211795902611)) (lf 3490065) (lf 7600977387255553949740))) (node (node (node (lf 22541666164741) (lf 1157503178686709768) (lf 22541666164741) (lf 22541666164741)) (node (lf 103366442524836) (lf 9002956938666584981512) (lf 103366442524836) (lf 103366442524836)) (node (lf 14832803997) (lf 747682205505208346) (lf 14832803997) (lf 14832803997)) (lf 3375457)) (node (node (lf 1187857) (lf 10805133332) (lf 1187857) (lf 1187857)) (node (lf 4228341791) (lf 78070291791886) (lf 4228341791) (lf 4228341791)) (node (lf 1648379043718479918) (lf 9002956954059747770404) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 9371864802941729341456)) (node (node (lf 85837127663781805736280076) (lf 115459526115378) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 181424653697099) (lf 3355623444) (lf 181424653697099) (lf 181424653697099)) (node (lf 1153060609204125884) (lf 135247849963570) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 9298077833243826683932)) (node (node (lf 97318121808009) (lf 738665108095533064) (lf 97318121808009) (lf 97318121808009)) (node (lf 16443482325) (lf 1108019656671526932) (lf 16443482325) (lf 16443482325)) (lf 3277083) (lf 9371765743541136310324))) (node (node (node (lf 900803498022609030) (lf 1157559253780561928) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 104465954168998) (lf 76973061865484) (lf 104465954168998) (lf 104465954168998)) (node (lf 14967038111) (lf 891797396802551834) (lf 14967038111) (lf 14967038111)) (lf 3539313)) (node (node (lf 46732801155093) (lf 10805133334) (lf 46732801155093) (lf 46732801155093)) (node (lf 96718788214909369626001440) (lf 693632415322816526) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 139104933028053) (lf 891803990651093030) (lf 139104933028053) (lf 139104933028053)) (lf 7527046284777389129752)) (node (node (lf 86441664369572614550798350) (lf 141300532625478) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 114912858267791) (lf 747687700647411732) (lf 114912858267791) (lf 114912858267791)) (node (lf 1056881) (lf 115455969345610) (lf 1056881) (lf 1056881)) (lf 7600878300367170224158)) (node (node (lf 12684992677) (lf 74774038626312) (lf 12684992677) (lf 12684992677)) (node (lf 135804653068487) (lf 1098968476816801814) (lf 135804653068487) (lf 135804653068487)) (lf 3457321) (lf 8043744286519220420662))) (node (node (node (lf 9887797121271134789636) (lf 88520082276364) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16711622839) (lf 7748380185467472363532) (lf 16711622839) (lf 16711622839)) (node (lf 1810649) (lf 747687701452734500) (lf 1810649) (lf 1810649)) (lf 3244411)) (node (node (lf 1253401) (lf 88521021407258) (lf 1253401) (lf 1253401)) (node (lf 9445588753034933305504) (lf 747675610717143054) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 136905775308983) (lf 9076743931454231822374) (lf 136905775308983) (lf 136905775308983)) (lf 9298239960631389061144)) (node (node (lf 2751766533) (lf 141301337931858) (lf 2751766533) (lf 2751766533)) (node (lf 14027448521) (lf 1098969576328445972) (lf 14027448521) (lf 14027448521)) (node (lf 3449251) (lf 115456909099090) (lf 3449251) (lf 3449251)) (lf 9371873817837565493278)) (node (node (lf 855780697969049742) (lf 7748371176069194350600) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16711885015) (lf 8187691030) (lf 16711885015) (lf 16711885015)) (lf 3522875) (lf 9298140900131284402234)))) (node (node (node (node (lf 1409359877) (lf 9372081013107238862932) (lf 1409359877) (lf 1409359877)) (node (lf 168229171789875) (lf 74774978379784) (lf 168229171789875) (lf 168229171789875)) (node (lf 8389369947) (lf 134148606820374) (lf 8389369947) (lf 8389369947)) (lf 3342667)) (node (node (lf 96216999387271) (lf 1157560353694859278) (lf 96216999387271) (lf 96216999387271)) (node (lf 8389107741) (lf 945832894810177548) (lf 8389107741) (lf 8389107741)) (node (lf 16644636840) (lf 891802893555384356) (lf 16644636840) (lf 16644636840)) (lf 6862891436130552741904)) (node (node (lf 102814874558603) (lf 91270270238758) (lf 102814874558603) (lf 102814874558603)) (node (lf 14027399367) (lf 945833994456023054) (lf 14027399367) (lf 14027399367)) (node (lf 1702429936701104186) (lf 134148203823154) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 8043591149838238384156)) (node (node (lf 22542605918217) (lf 630578721870413832) (lf 22542605918217) (lf 22542605918217)) (node (lf 119861130453138) (lf 135247849668628) (lf 119861130453138) (lf 119861130453138)) (lf 3293461) (lf 9372080991117006307372))) (node (node (node (lf 40133852274697) (lf 725164211529007112) (lf 40133852274697) (lf 40133852274697)) (node (lf 134153036538020) (lf 74774978854920) (lf 134153036538020) (lf 134153036538020)) (node (lf 6376087639) (lf 9076545766473557393434) (lf 6376087639) (lf 6376087639)) (lf 3490145)) (node (node (lf 82209907429036952849055752) (lf 10805428244) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228243487) (lf 78068681195534) (lf 4228243487) (lf 4228243487)) (node (lf 13577380161132188794928) (lf 1107975676206350372) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 9372080975723843518480)) (node (node (lf 990895282853224602) (lf 141303619682354) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 59928551710733) (lf 134148203397140) (lf 59928551710733) (lf 59928551710733)) (node (lf 69827243663455) (lf 108858899513414) (lf 69827243663455) (lf 69827243663455)) (lf 9150566931048665137180)) (node (node (lf 6789194545579406164104) (lf 74771756908552) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 52232641470535) (lf 84667361607702) (lf 52232641470535) (lf 52232641470535)) (lf 3359007) (lf 8043744285419708792884))) (node (node (node (lf 9597722763) (lf 88520081440780) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974287311014) (lf 76969169567756) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9371950412022486253726) (lf 1098962979258974234) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277175)) (node (node (lf 10182836931263069331460) (lf 10805411862) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564833) (lf 7305649321597894688782) (lf 1564833) (lf 1564833)) (node (lf 138555110105268) (lf 9002902911963730853926) (lf 138555110105268) (lf 138555110105268)) (lf 7896026202248525037592)) (node (node (lf 999903581619609742) (lf 108862456676422) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 114363102445710) (lf 945846087204503572) (lf 114363102445710) (lf 114363102445710)) (node (lf 2105585) (lf 115456908869706) (lf 2105585) (lf 2105585)) (lf 7600896314765679738910)) (node (node (lf 103915460010125) (lf 6051225685288554807304) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108004270019068102) (lf 91264431472662) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3359023) (lf 9150566945342316298294))) (node (node (node (lf 112711552868493) (lf 88520215674894) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416524441) (lf 891789696731332620) (lf 12416524441) (lf 12416524441)) (node (lf 1777873) (lf 747687705345048612) (lf 1777873) (lf 1777873)) (lf 3375485)) (node (node (lf 84628054252200188107194376) (lf 747687708901818404) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1736904) (lf 747675611656667150) (lf 1736904) (lf 1736904)) (node (lf 139654554370230) (lf 1107976775717978150) (lf 139654554370230) (lf 139654554370230)) (lf 6641539521041959993372)) (node (node (lf 11544101029) (lf 17247879276) (lf 11544101029) (lf 11544101029)) (node (lf 16174948557) (lf 4966465556) (lf 16174948557) (lf 16174948557)) (node (lf 3383707) (lf 135248118464620) (lf 3383707) (lf 3383707)) (lf 9150566932148176764958)) (node (node (lf 3288702993) (lf 9076536749378697986056) (lf 3288702993) (lf 3288702993)) (node (lf 16711885001) (lf 1107994367903711254) (lf 16711885001) (lf 16711885001)) (lf 3440961) (lf 9372081006510169096264)))) (node (node (node (node (lf 2483200005) (lf 9372026973210245202010) (lf 2483200005) (lf 2483200005)) (node (lf 33538661834789) (lf 9002902895471056437256) (lf 33538661834789) (lf 33538661834789)) (node (lf 6241820701) (lf 738675006250450970) (lf 6241820701) (lf 6241820701)) (lf 3195219)) (node (node (lf 113810124955783) (lf 17247158292) (lf 113810124955783) (lf 113810124955783)) (node (lf 16980091067) (lf 76973196804108) (lf 16980091067) (lf 16980091067)) (node (lf 68727060930605) (lf 945846087204814884) (lf 68727060930605) (lf 68727060930605)) (lf 7600842263873569800208)) (node (node (lf 8043618172539944263826) (lf 1157559255793827878) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 14027399367) (lf 1107963581578444814) (lf 14027399367) (lf 14027399367)) (node (lf 68727732084845) (lf 115456103563314) (lf 68727732084845) (lf 68727732084845)) (lf 8043618171436002656284)) (node (node (lf 10920724719606218129416) (lf 6051171642093026263048) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 64327672045589) (lf 1098993765584617492) (lf 64327672045589) (lf 64327672045589)) (lf 3293463) (lf 9371783754641110941742))) (node (node (node (lf 9740205152083120300036) (lf 141296371384328) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 34638307680295) (lf 1107960283312078856) (lf 34638307680295) (lf 34638307680295)) (node (lf 8523604055) (lf 84669643505690) (lf 8523604055) (lf 8523604055)) (lf 3244399)) (node (node (lf 7674638256168252850312) (lf 88521021014038) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292335) (lf 1098956382188781582) (lf 12819292335) (lf 12819292335)) (node (lf 68727597867093) (lf 9076897052742051069988) (lf 68727597867093) (lf 68727597867093)) (lf 7526974227183351070744)) (node (node (lf 34636696870935) (lf 17247977522) (lf 34636696870935) (lf 34636696870935)) (node (lf 14832738445) (lf 747682203089190932) (lf 14832738445) (lf 14832738445)) (node (lf 140204310257855) (lf 9076743949046417866822) (lf 140204310257855) (lf 140204310257855)) (lf 9372080982320913285148)) (node (node (lf 12550791307) (lf 1098953083653881864) (lf 12550791307) (lf 12550791307)) (node (lf 52232641372183) (lf 1107970178647539734) (lf 52232641372183) (lf 52232641372183)) (lf 3309861) (lf 9297996782744185028662))) (node (node (node (lf 1171595) (lf 725164211797442572) (lf 1171595) (lf 1171595)) (node (lf 3825639449) (lf 1098955282677153804) (lf 3825639449) (lf 3825639449)) (node (lf 1056857) (lf 9076743924857162055706) (lf 1056857) (lf 1056857)) (lf 3424633)) (node (node (lf 30238650343447) (lf 134151224066070) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548449) (lf 738668411596603406) (lf 1548449) (lf 1548449)) (node (lf 69827109511255) (lf 91266713468966) (lf 69827109511255) (lf 69827109511255)) (lf 8043681219631762702360)) (node (node (lf 270361) (lf 17247879242) (lf 270361) (lf 270361)) (node (lf 5436465229) (lf 1107975676205760532) (lf 5436465229) (lf 5436465229)) (node (lf 3227907) (lf 8188166218) (lf 3227907) (lf 3227907)) (lf 8855274911780210950174)) (node (node (lf 61026049777679) (lf 693629114372014088) (lf 61026049777679) (lf 61026049777679)) (node (lf 5973401625) (lf 1098969576328445974) (lf 5973401625) (lf 5973401625)) (lf 3277107) (lf 9372080996614564446262))) (node (node (node (lf 918828891648401546) (lf 747686058359308302) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 67624193450035) (lf 76973196328972) (lf 67624193450035) (lf 67624193450035)) (node (lf 1712289) (lf 747687706284572708) (lf 1712289) (lf 1712289)) (lf 3506557)) (node (node (lf 972878685320454280) (lf 90170758610980) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 179226167279687) (lf 78072573739022) (lf 179226167279687) (lf 179226167279687)) (node (lf 13872528070710259286072) (lf 9076897053841562697766) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 7526983236581629083676)) (node (node (lf 161631296618535) (lf 141303619682414) (lf 161631296618535) (lf 161631296618535)) (node (lf 16174948497) (lf 134148203626516) (lf 16174948497) (lf 16174948497)) (lf 3244301) (lf 9372080983420424912926)) (node (node (lf 7583703057) (lf 747672309900558344) (lf 7583703057) (lf 7583703057)) (node (lf 67626341195851) (lf 134148203823126) (lf 67626341195851) (lf 67626341195851)) (lf 3547567) (lf 9372081008709192351820)))) (node (node (node (node (lf 11208351879) (lf 9372081032898448162936) (lf 11208351879) (lf 11208351879)) (node (lf 64324987297813) (lf 1098953083654324232) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832853197) (lf 9002749782979330211866) (lf 14832853197) (lf 14832853197)) (lf 3342675)) (node (node (lf 7600842263877932630150) (lf 91270269943828) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12684992669) (lf 1107962482066833420) (lf 12684992669) (lf 12684992669)) (node (lf 69826572574799) (lf 1107975676206071844) (lf 69826572574799) (lf 69826572574799)) (lf 8043618164838932889616)) (node (node (lf 1286173) (lf 141298385240102) (lf 1286173) (lf 1286173)) (node (lf 1777865) (lf 9076897040647423164430) (lf 1777865) (lf 1777865)) (node (lf 114852675792889672121417788) (lf 134148204101682) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9371783744745506291740)) (node (node (lf 11342766245) (lf 639585921259388936) (lf 11342766245) (lf 11342766245)) (node (lf 14832804051) (lf 135247849947156) (lf 14832804051) (lf 14832804051)) (lf 3473689) (lf 9371873826633658515502))) (node (node (node (lf 110512261111943) (lf 945844441561317384) (lf 110512261111943) (lf 110512261111943)) (node (lf 65424633159703) (lf 747674506507747340) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967070927) (lf 891797395863027738) (lf 14967070927) (lf 14967070927)) (lf 3408241)) (node (node (lf 29139004497941) (lf 141298384551958) (lf 29139004497941) (lf 29139004497941)) (node (lf 17114325151) (lf 7305604285601620901902) (lf 17114325151) (lf 17114325151)) (node (lf 8389566517) (lf 91264431570982) (lf 8389566517) (lf 8389566517)) (lf 6862900447727854010392)) (node (node (lf 52231030431771) (lf 1157540566243360838) (lf 52231030431771) (lf 52231030431771)) (node (lf 61028197556295) (lf 84669643309076) (lf 61028197556295) (lf 61028197556295)) (node (lf 2105473) (lf 108859839316038) (lf 2105473) (lf 2105473)) (lf 8043555122140730982430)) (node (node (lf 59926403915789) (lf 738665108095549448) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804250415315) (lf 90164919828502) (lf 135804250415315) (lf 135804250415315)) (lf 3260711) (lf 8855364996966898057270))) (node (node (node (lf 42333143965709) (lf 88520081883148) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639513) (lf 7305649320498383061004) (lf 8120639513) (lf 8120639513)) (node (lf 1827033) (lf 84670583504922) (lf 1827033) (lf 1827033)) (lf 3539321)) (node (node (lf 1252030385236410391) (lf 10805526550) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 2105529) (lf 747675606824828942) (lf 2105529) (lf 2105529)) (node (lf 1684412239320891446) (lf 91267652993062) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 7896134288639582126104)) (node (node (lf 1319065) (lf 17247977546) (lf 1319065) (lf 1319065)) (node (lf 7583965257) (lf 91264431472660) (lf 7583965257) (lf 7583965257)) (node (lf 3318163) (lf 1098993765584830546) (lf 3318163) (lf 3318163)) (lf 8043681222930297585694)) (node (node (lf 12819226791) (lf 6125057697579801018376) (lf 12819226791) (lf 12819226791)) (node (lf 5973286937) (lf 4966465558) (lf 5973286937) (lf 5973286937)) (lf 3424565) (lf 9371873833230728282170))) (node (node (node (lf 25840603766799) (lf 891801246435426318) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325083) (lf 7748524300655548481548) (lf 12819325083) (lf 12819325083)) (node (lf 958501) (lf 90167201644580) (lf 958501) (lf 958501)) (lf 3506559)) (node (node (lf 50031738724379) (lf 141298250907684) (lf 50031738724379) (lf 50031738724379)) (node (lf 118210990497927) (lf 891790798793261070) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712130745) (lf 945864778902454322) (lf 16712130745) (lf 16712130745)) (lf 8855148809891132719132)) (node (node (lf 96218610196615) (lf 135250735743094) (lf 96218610196615) (lf 96218610196615)) (node (lf 185823237144659) (lf 945864778902454292) (lf 185823237144659) (lf 185823237144659)) (lf 3375377) (lf 9372026945722454507560)) (node (node (lf 11879686313) (lf 9002758780282980319240) (lf 11879686313) (lf 11879686313)) (node (lf 67626072629275) (lf 7382859798) (lf 67626072629275) (lf 67626072629275)) (lf 3293511) (lf 9371909873022863589454))))) (node (node (node (node (node (lf 1204363) (lf 9372062995410194464846) (lf 1204363) (lf 1204363)) (node (lf 16174686353) (lf 945830694041829384) (lf 16174686353) (lf 16174686353)) (node (lf 120960977617050) (lf 135247849963542) (lf 120960977617050) (lf 120960977617050)) (lf 3244363)) (node (node (lf 1216014783430656015) (lf 88520216379406) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094074909) (lf 891789700221157388) (lf 4094074909) (lf 4094074909)) (node (lf 16644964552) (lf 891802891139465252) (lf 16644964552) (lf 16644964552)) (lf 7895891089861657165840)) (node (node (lf 102815008792731) (lf 141298384650278) (lf 102815008792731) (lf 102815008792731)) (node (lf 117661570228358) (lf 1107963581578166286) (lf 117661570228358) (lf 117661570228358)) (node (lf 68727731871803) (lf 115454224449586) (lf 68727731871803) (lf 68727731871803)) (lf 8043537106642709839900)) (node (node (lf 100066833784966) (lf 630578717978099720) (lf 100066833784966) (lf 100066833784966)) (node (lf 119861130461395) (lf 115454224449556) (lf 119861130461395) (lf 119861130461395)) (lf 3522833) (lf 9371864818334892130348))) (node (node (node (lf 40133852209157) (lf 88519813005320) (lf 40133852209157) (lf 40133852209157)) (node (lf 1098981675520925860) (lf 9076743914961557405704) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16980353229) (lf 7748380193164053757978) (lf 16980353229) (lf 16980353229)) (lf 3408225)) (node (node (lf 9346855575561) (lf 115459526115348) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341883) (lf 78072573493262) (lf 8523341883) (lf 8523341883)) (node (lf 1648386740299874350) (lf 9076743930354720194596) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 8043708236831480463376)) (node (node (lf 85837127663781805736230924) (lf 10805411890) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 181425459003467) (lf 108856348950548) (lf 181425459003467) (lf 181425459003467)) (node (lf 2089087) (lf 8188182578) (lf 2089087) (lf 2089087)) (lf 9371864809538799108124)) (node (node (lf 11879653541) (lf 747672307484491784) (lf 11879653541) (lf 11879653541)) (node (lf 1098999269854716114) (lf 134148606820372) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3375389) (lf 8043618184630142189620))) (node (node (node (lf 900812294115631238) (lf 1107974028146950152) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1107989974287311014) (lf 1098955282677137420) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 17114587343) (lf 945840589646675994) (lf 17114587343) (lf 17114587343)) (lf 3342709)) (node (node (lf 29139004465157) (lf 17247584278) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564861) (lf 9076491716680959082510) (lf 1564861) (lf 1564861)) (node (lf 139104933028021) (lf 7748524314949199642662) (lf 139104933028021) (lf 139104933028021)) (lf 8043555118842196099096)) (node (node (lf 86441664369572614550765582) (lf 1098987171535028294) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 122609439662223) (lf 90163309215764) (lf 122609439662223) (lf 122609439662223)) (node (lf 2105599) (lf 115456103563338) (lf 2105599) (lf 2105599)) (lf 8043600158137004769310)) (node (node (lf 11611185293) (lf 74774172844040) (lf 11611185293) (lf 11611185293)) (node (lf 9076798002144061571270) (lf 1107975676205760534) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3506473) (lf 8855401025763917086774))) (node (node (node (lf 95118293049483) (lf 141296640409612) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416622761) (lf 747674511205515276) (lf 12416622761) (lf 12416622761)) (node (lf 1810641) (lf 7305658340891777351716) (lf 1810641) (lf 1810641)) (lf 3277179)) (node (node (lf 13745439023113) (lf 88521021685786) (lf 13745439023113) (lf 13745439023113)) (node (lf 14295867593) (lf 747675610851360782) (lf 14295867593) (lf 14295867593)) (node (lf 139654621749462) (lf 945847189400862758) (lf 139654621749462) (lf 139654621749462)) (lf 9372026936926361485336)) (node (node (lf 3557072901) (lf 1157560358258262098) (lf 3557072901) (lf 3557072901)) (node (lf 16174948559) (lf 1107976775717404692) (lf 16174948559) (lf 16174948559)) (node (lf 3482023) (lf 134148204118124) (lf 3482023) (lf 3482023)) (lf 8043735266125826129950)) (node (node (lf 3288719401) (lf 738665112927502344) (lf 3288719401) (lf 3288719401)) (node (lf 14564368585) (lf 945864778902454294) (lf 14564368585) (lf 14564368585)) (lf 3350935) (lf 9371927876426256826426)))) (node (node (node (node (lf 2483101701) (lf 9150666042126304673878) (lf 2483101701) (lf 2483101701)) (node (lf 168229171806259) (lf 891787497976676360) (lf 168229171806259) (lf 168229171806259)) (node (lf 6241869853) (lf 6125057707475405668378) (lf 6241869853) (lf 6241869853)) (lf 3391821)) (node (node (lf 113809185431687) (lf 88520216494094) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685107381) (lf 945832894944395276) (lf 12685107381) (lf 12685107381)) (node (lf 136355549610152) (lf 9002902910864219226148) (lf 136355549610152) (lf 136355549610152)) (lf 8043483056850111528976)) (node (node (lf 102815008776339) (lf 945847192018108454) (lf 102815008776339) (lf 102815008776339)) (node (lf 14564270279) (lf 9002956941965119864846) (lf 14564270279) (lf 14564270279)) (node (lf 1702428837122097210) (lf 135247849668658) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 9371765730346996776988)) (node (node (lf 26940786663433) (lf 9002641686692668473352) (lf 26940786663433) (lf 26940786663433)) (node (lf 1744981) (lf 8187887636) (lf 1744981) (lf 1744981)) (lf 3162391) (lf 7600878309163263246382))) (node (node (node (lf 40134926082057) (lf 738678858701897736) (lf 40134926082057) (lf 40134926082057)) (node (lf 1098981675520925860) (lf 1107960283043577864) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6376087631) (lf 747682208726433818) (lf 6376087631) (lf 6376087631)) (lf 3514795)) (node (node (lf 79724190736521) (lf 17247879188) (lf 79724190736521) (lf 79724190736521)) (node (lf 8523341855) (lf 78070291808270) (lf 8523341855) (lf 8523341855)) (node (lf 140753663295664) (lf 90168141643812) (lf 140753663295664) (lf 140753663295664)) (lf 5829873772398985314328)) (node (node (lf 990895282853224588) (lf 135250735710258) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12249052440094493458444) (lf 135247849242644) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69827243663423) (lf 1098987168514785350) (lf 69827243663423) (lf 69827243663423)) (lf 9298140883638609985564)) (node (node (lf 12550791341) (lf 945830694041583624) (lf 12550791341) (lf 12550791341)) (node (lf 65426781003847) (lf 945840589646282774) (lf 65426781003847) (lf 65426781003847)) (lf 3490079) (lf 9372026952319524274228))) (node (node (node (lf 10403029131) (lf 141296639574028) (lf 10403029131) (lf 10403029131)) (node (lf 135252682399910) (lf 891789696731103244) (lf 135252682399910) (lf 135252682399910)) (node (lf 778329) (lf 1107970178647932954) (lf 778329) (lf 778329)) (lf 3309943)) (node (node (lf 10182981046451145187332) (lf 17247862806) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2105535) (lf 738668409180684302) (lf 2105535) (lf 2105535)) (node (lf 136355885252788) (lf 9076689888258703278118) (lf 136355885252788) (lf 136355885252788)) (lf 9371765728147973521432)) (node (node (lf 1318945) (lf 141300532723782) (lf 1318945) (lf 1318945)) (node (lf 122059751022734) (lf 90167201529876) (lf 122059751022734) (lf 122059751022734)) (node (lf 3162371) (lf 7382859850) (lf 3162371) (lf 3162371)) (lf 7822257243650597011486)) (node (node (lf 846773498580074636) (lf 6125012661583527231496) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1108007568621101254) (lf 945847186716147734) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3457327) (lf 9298140897932261146678))) (node (node (node (lf 112711552966797) (lf 141296773808142) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622825) (lf 76970780409868) (lf 16711622825) (lf 16711622825)) (node (lf 2105561) (lf 747687705479266340) (lf 2105561) (lf 2105561)) (lf 3391869)) (node (node (lf 101165808427144) (lf 90170758414372) (lf 101165808427144) (lf 101165808427144)) (node (lf 1736908) (lf 891790796242960398) (lf 1736908) (lf 1736908)) (node (lf 2039929) (lf 91267653271590) (lf 2039929) (lf 2039929)) (lf 6715326497336932417564)) (node (node (lf 12080971941) (lf 141303619682412) (lf 12080971941) (lf 12080971941)) (node (lf 14027432081) (lf 115454224252948) (lf 14027432081) (lf 14027432081)) (lf 3178761) (lf 9298140884738121613342)) (node (node (lf 7583703085) (lf 738665113867026440) (lf 7583703085) (lf 7583703085)) (node (lf 1794139) (lf 108859839004694) (lf 1794139) (lf 1794139)) (lf 3473729) (lf 8043708269816829296716)))) (node (node (node (node (lf 9597689991) (lf 9372081016405773746266) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 9076689871766028861448) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369933) (lf 7748371185964799000602) (lf 8389369933) (lf 8389369933)) (lf 3227987)) (node (node (lf 113811198697607) (lf 88521021014036) (lf 113811198697607) (lf 113811198697607)) (node (lf 12685058221) (lf 1107962482066817036) (lf 12685058221) (lf 12685058221)) (node (lf 62129722466349) (lf 90167201841188) (lf 62129722466349) (lf 62129722466349)) (lf 8043564121643404345360)) (node (node (lf 8043618172539944263818) (lf 1107976778603741222) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14564270279) (lf 78073513738254) (lf 14564270279) (lf 14564270279)) (node (lf 68727329366109) (lf 1098993765584617522) (lf 68727329366109) (lf 68727329366109)) (lf 8855274910680699322396)) (node (node (lf 97318121824421) (lf 6124958618387998687240) (lf 97318121824421) (lf 97318121824421)) (node (lf 12544308438262711230484) (lf 1108000964973576212) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3326231) (lf 7600977388355065577518))) (node (node (node (lf 9740205152083657170948) (lf 891801246032773128) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 30239992635415) (lf 6124958620587021942796) (lf 30239992635415) (lf 30239992635415)) (node (lf 6375989279) (lf 84670583029786) (lf 6375989279) (lf 6375989279)) (lf 3285391)) (node (node (lf 7674638256168252833928) (lf 90170758299670) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819292319) (lf 78073513033742) (lf 12819292319) (lf 12819292319)) (node (lf 68727597867061) (lf 1098968477220110372) (lf 68727597867061) (lf 68727597867061)) (lf 7895909108658213191704)) (node (node (lf 52228882915351) (lf 108862456283206) (lf 52228882915351) (lf 52228882915351)) (node (lf 120960239378572) (lf 84665750994964) (lf 120960239378572) (lf 120960239378572)) (node (lf 140754603131070) (lf 945864781586907206) (lf 140754603131070) (lf 140754603131070)) (lf 6862945487022662680606)) (node (node (lf 1532079) (lf 1107960283042840584) (lf 1532079) (lf 1532079)) (node (lf 65426780905495) (lf 747687700647411734) (lf 65426780905495) (lf 65426780905495)) (lf 3162407) (lf 9371864823832450269238))) (node (node (node (lf 1269899) (lf 738678858970333196) (lf 1269899) (lf 1269899)) (node (lf 8120639541) (lf 7305604284502109274124) (lf 8120639541) (lf 8120639541)) (node (lf 729121) (lf 84669778198554) (lf 729121) (lf 729121)) (lf 3449251)) (node (node (lf 47830836387863) (lf 141303619682326) (lf 47830836387863) (lf 47830836387863)) (node (lf 2105533) (lf 9002749776382260445198) (lf 2105533) (lf 2105533)) (node (lf 69827109511223) (lf 91266847686694) (lf 69827109511223) (lf 69827109511223)) (lf 8043699234030272217112)) (node (node (lf 270353) (lf 134151224066122) (lf 270353) (lf 270353)) (node (lf 5436465169) (lf 90168141053972) (lf 5436465169) (lf 5436465169)) (node (lf 3252619) (lf 8188182602) (lf 3252619) (lf 3252619)) (lf 9150422816960100646942)) (node (node (lf 11142328850567662002190) (lf 9002704737087451774984) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 8120901717) (lf 1107976775717404694) (lf 8120901717) (lf 8120901717)) (lf 3309875) (lf 8043681238323460374586))) (node (node (node (lf 918828892453707914) (lf 1157516373229092878) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 67623924949019) (lf 1098955282677383180) (lf 67623924949019) (lf 67623924949019)) (node (lf 9445732885817342951584) (lf 891802890870865956) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3539325)) (node (node (lf 1269787) (lf 945846087204503585) (lf 1269787) (lf 1269787)) (node (lf 179226167328839) (lf 78072707956750) (lf 179226167328839) (lf 179226167328839)) (node (lf 13872528070710125068344) (lf 1098969576731738150) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 7822131141761518780444)) (node (node (lf 161631833489447) (lf 141303753916526) (lf 161631833489447) (lf 161631833489447)) (node (lf 1728595) (lf 135247849472020) (lf 1728595) (lf 1728595)) (lf 3326221) (lf 7600842277067709333544)) (node (node (lf 11879702701) (lf 7748380183268449107976) (lf 11879702701) (lf 11879702701)) (node (lf 67626072694859) (lf 135247849668630) (lf 67626072694859) (lf 67626072694859)) (lf 3211591) (lf 8043744299713359953998)))) (node (node (node (node (lf 13355835527) (lf 10805583994) (lf 13355835527) (lf 13355835527)) (node (lf 93091568025198314593222676) (lf 1107960283043282952) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14832853149) (lf 9076536759274302636058) (lf 14832853149) (lf 14832853149)) (lf 3391829)) (node (node (lf 7600842271574581174410) (lf 10804936724) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16980091053) (lf 1098955283080577036) (lf 16980091053) (lf 16980091053)) (node (lf 69826572574767) (lf 90168141365284) (lf 69826572574767) (lf 69826572574767)) (lf 7600977371862391160848)) (node (node (lf 15944730714125) (lf 108862456250418) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646729) (lf 84664140349460) (lf 1646729) (lf 1646729)) (node (lf 114852675792886373586534460) (lf 135247849947186) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 8043681221830785957916)) (node (node (lf 11879653543) (lf 9002650693891923230728) (lf 11879653543) (lf 11879653543)) (node (lf 134705007206611) (lf 8188166164) (lf 134705007206611) (lf 134705007206611)) (lf 3490073) (lf 9371909855430677545006))) (node (node (node (lf 110512261177481) (lf 1157540562082611208) (lf 110512261177481) (lf 110512261177481)) (node (lf 93696104730989123407757334) (lf 76969169551372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17114587355) (lf 891797395997245466) (lf 17114587355) (lf 17114587355)) (lf 3457393)) (node (node (lf 46731190542357) (lf 17247387670) (lf 46731190542357) (lf 46731190542357)) (node (lf 516153) (lf 693632412906897422) (lf 516153) (lf 516153)) (node (lf 68727329169461) (lf 945847186716246054) (lf 68727329169461) (lf 68727329169461)) (lf 7600770210677578252312)) (node (node (lf 34636696838159) (lf 108862456561734) (lf 34636696838159) (lf 34636696838159)) (node (lf 43435743043599) (lf 1098962979258581012) (lf 43435743043599) (lf 43435743043599)) (node (lf 1056895) (lf 108859839332422) (lf 1056895) (lf 1056895)) (lf 8043564129339985739806)) (node (node (lf 11068316686594672459788) (lf 747672307484508168) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 122609976631495) (lf 945846087204503574) (lf 122609976631495) (lf 122609976631495)) (lf 3309863) (lf 9150512902146787754038))) (node (node (node (lf 42334217707533) (lf 945844441829752844) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639157) (lf 738667312084975628) (lf 12416639157) (lf 12416639157)) (node (lf 1827025) (lf 1098962979259269146) (lf 1827025) (lf 1827025)) (lf 3187075)) (node (node (lf 1252047977422454807) (lf 738678859909857306) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1450145) (lf 7305658328797149446158) (lf 1450145) (lf 1450145)) (node (lf 1684415537855774774) (lf 945847188461338662) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 8043708241229526974488)) (node (node (lf 1319057) (lf 115459526328402) (lf 1319057) (lf 1319057)) (node (lf 5436416017) (lf 945847186716147732) (lf 5436416017) (lf 5436416017)) (node (lf 3326211) (lf 1108000964973789266) (lf 3326211) (lf 3326211)) (lf 7600977379558972555294)) (node (node (lf 11745419407) (lf 738665109035188232) (lf 11745419407) (lf 11745419407)) (node (lf 8120901657) (lf 115454224252950) (lf 8120901657) (lf 8120901657)) (lf 3359031) (lf 8043735281518988918842))) (node (node (node (lf 43432789811215) (lf 1157533965415399438) (lf 43432789811215) (lf 43432789811215)) (node (lf 104466222637210) (lf 891789699281633292) (lf 104466222637210) (lf 104466222637210)) (node (lf 16712081609) (lf 90167335862308) (lf 16712081609) (lf 16712081609)) (lf 3539327)) (node (node (lf 50031738740763) (lf 90167335747617) (lf 50031738740763) (lf 50031738740763)) (node (lf 118211393151111) (lf 9002902898769591320590) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712114393) (lf 108858899480626) (lf 16712114393) (lf 16712114393)) (lf 9150296715071022415900)) (node (node (lf 100616656707719) (lf 141303753949302) (lf 100616656707719) (lf 100616656707719)) (node (lf 185823505580115) (lf 108858899480596) (lf 185823505580115) (lf 185823505580115)) (lf 3408145) (lf 9372080988917983051816)) (node (node (lf 11879686289) (lf 9076545756577952743432) (lf 11879686289) (lf 11879686289)) (node (lf 121510733439131) (lf 134148204101654) (lf 121510733439131) (lf 121510733439131)) (lf 3342663) (lf 9150566958536455831630))))))
set_option maxRecDepth 524288 in
private def p20737 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3e1e484e68db7152c2a48547103a136440946cf85c20b7416b82cf003237a2352c9311b322462338c54d0a96123a32cc2dd059e09222f5c4b71b3d176e27b85db0ce2194a020c54d0a8e1fc42a487f5092224a402088fd0a8e17ac3d48217115517ae16e82d70449178618f82ea8b5715342a581a3091115fe11b81ee827f151c2a687f10a921fd416b82e10082073c3c3849511fa0b74455813f1251105e2b5858683831784328413f844a085c3d44041808205b40e3841680830bac20b805902c2151c2a487f50a9a1fc42d58023007e1a940ab81f506c202b42bf85630b9201043d4816b0f0e125414581c08083151c2d580410db600fc352854b0fe615243fa84b7027d16ae2a3854b0fe615243fa82dd05ae16ac25884b704521ea22d5c41700b205842a585470fe615243fa847308de0b8c17082dd0bd61a9405a804d0d9e1c9c03b8419051a05ac3d482570b5602f432c45ab82a616aa367c2e3082e151c2a487f50a9a1fc423782dd00d61e1c24a884101ea22ac36d80e7119d17ae20b846905c60b5c05285eb02d601e403a804f025917ae2a3846f05c60b743d48659027f151c052841708d20b8c16b813f017a1c9c096804f038e01d209fc54b0a8e1fcc1ef82570a921fd4144854d0fe20d840fa8157082e01640b0853d08c20b8c167821f0bb6158c2bf85990bd602ac07482c500f604fc0a68760882f151c23482e305ae1b3c20b812f0e4d1b3e2a6854b0911196607a86da882f151c32c87a90a921fd42a687f108e60b8c170816b03561e1c05b84170d491a662a6854b033a122232cc54b0a8e1fcc2a487f5042212dc32c84cd12dd19662a385490fea153424887f08c7f08e40f7463d8b5219c42cc46118ace18fa300c2dd05ae12c41174417823a06ec24a805b00f2218a209c4f706b30c2c32c86410c010cc60b0822e83e706ac0b641ef8a96153424385470a9a1f4420987b706b215243ea8493082e152c3e9853d05ba0b5c34c80590662183c30885630ace18f433984ad058607bc0f9851f0f021de425884b70f4a05ac11746998a8e104c3db8845004611cc17182e1016e1c3c34c441388261b3c4b782e70a96152426546cf8a8e152c3e985490faa12d417387c28827151c2a687d10a921f5424a87811c3a2114011854b0fa614f4237846905c60b7416b82e70f8612d41eb841309ee194c2b1861f072e03d436780bf1c411c3e2a3854d0fa215243ea849310c6017470b870e908b389c4224e1d8a8e152c3e9846f05c60b7412e8e291c3921162a3854b0fa61f0c2a487d5096a0c7c26588449c53096c12e877900821b3a713c5470a9a1f442a487d505ce1edc249831f108138960fa83610959388e144851e9c431c3c037812e9c3f19c43374e1d81ea1b3a2d0c56b0b41386e6f186529c3311bc17182dd01e1385e23482e305ae04ba70ac0570011384e4a7833d12f13846029811a8cbf0e0430cc0010c3218dc2ac45b7806a16dc2b7c65f0add375618482ea8b8317046ea82f49c1f0c441814e0d846e3682705c0b900a60022704c3f706fd052e0fe816b0359043616784610295042608681090011381e0ad812c9c0b0d8c1754e0388b214cc33c86249c03195427a4dff8bee0bd208bc3e7074d045608b800702290c3e21e830f083610741774dfd8bd60b12187c365061e11da366c23b0d990c3e187834a9bf70bec0044b67846e2d9a6fcc04f00e1369e2b586308b23369c2c8462d8aca1952309c6710c3d172e2b4862d08b1126e20b849b03820cc42e5862f0c2519e633d86789bef198c2c84df599520fe464f4df3843e0b142ed86710bd537a60ae8de908de0b922eec485099516ae093821f0b56195c2ee4df182d60a5c11340ef82ba03ba292c4270a4932de6618479198132be65b8479195d370e6e185909bdf0cac1934ded801a2d2a6f5c479192d37a60ae80f28af315e433186048b73370c2dc46178c0e185a6f3c6230cd137966b886049b8f0ec46e382f48af702242dd864b0af5154e17985f70aa6181419245e18cf617822abc57b0aae16ec0ba4de38ce216a26f0c2c50c7e19042f74ddf80a201ca332c6170c9619926eec3110601376e02881c700e137662de85938c6e164a6c7c6230bf9168e0088db90002363c2d1455d8262040a2adc0010aba156a2b0c5610b81375e2e082f71bab15842ff4dd38cc615e26d0cda102f137461bf8dcf871e0bba6b9cd7305e537362fb85530c0a0ca26e5cdc505ed372617b8dc7870237162fb8dc38cc61852303c64b0c0d370611c820e9b7f0c441824dbd823e004403245898cbe16226ddc18b02d936e608f81008f7b128c24f87bc9b6f08346d6837e8c37188c30d4db58c6e18626d9c311090d36c60c581769b5f0e041078dad8c36188c2eb4dab83aa05e26d4c2391b31369e33185d29b4b152c2a382dd059e09142744da382ee36862dc85530ba6083a6cfc0c5116136766b885d29b37082c2e985530b7205da6ccc23711b516ce2e8865f0b65365e2a5854905ba0b5c11284cc9b2b086410645d58c6e17526c9c3271b2300043038d8f8c9615526c6c03b0169362e0578017009a02726c4c4d9100d361e0268d829b0b188c3054d83803e00226c0c33d1aff0ca46bec2f71af735d43024d79802e00226bbc04d001135d633185f69ae70c242434d718cc616e26b7c33d05ed) (ReplayFast.packedGroup 6 0xf7c12e80eb01d2008c05f80b710161aac015802d0efa1fac049816102d61e2c02d81ed05ce01041ad849a812714f416e82d7045e12c427b403d8b32151c2a6854b103200f470c86e6811f14f427b403d84ae054c1ef80bd01d100ee2a485470a9a206c2a5881900b23864373815507be097401e87af011e043404785470a9a024c3b9803b1c321b9c0aa846905c60b5c09680f7009e042410f80090fd219b408582a50ada20542d684330285087e2a485470a9a206c2a58819007a1ebc25b8289007614f4027810900121fa40858815081a141c28d408f8a92151c2a6881b0a96206401e87af096e024c3b9803b1c321b9c12e83df00b214f416e82cf01aa07bc12484d309e6194c2b185a9049a1ccc10f804f001202e4266808e849b055420c80bd024d087e23482e305ae04b20f4c6410b8900f601e82dd05ae1a6411241bf8a9615241d084ca820b013c00440978cae166a049c2dd059e024c124803b08c20b8c167814d1aee151c2a682cf08c20b8c0a480f709a6152c40c8e190dce09741ef815500b2152440d853d012e02e4399808f08320a3425881251c3613ca049c5470a9613a4049408f8a92151c2a6881b0a962064237846905ba0b5c11483a7011d024e0f781050076024c004410d8e66106405e81270c7a03a2083c5ed0589024e2a3854b0a9a2064237846105c60b3c04984d910220f2c05c8148820b0b8c026810c8127151c2a68e190dce11bc23081050172236c1e58092820b118417182cf0291025e23482e305ae0414096403d8076151c2a68e190dce0b7416b803d00a2002404b8229015315342a585490a8e11bc23082dd059e091426581ef01b220441c287790795025e2a6854b0a92151c3d784cd0a92151c2a6881b0a96206425b857e81270364408408f901617ac3d7408b8a9a152c6d9403d917a151c2a582dd059e091445f81ef09d236a201dc5470a9a00f401c801f011e201401d88c311a60cf4463403b8a8e153401e8e190dce00e40458773003a0b7416780d5048a07ba01cc54b0a9a11cc17182e1016a00ec01c848e807b151c2a682e1059e1aac0df80930046005c00d8019007a1fac1af809703ca1e8204bc5470a9a118416782e3029a1dcc2a588191c321b9c12e83df02aa016429e81e900fa02b44378581115615942698e008127024c04ac54d0a96121a049c1bf020e151c2a686ab0a96206470c86e704ba0f7c0aa8549103614f423482e305ba0b5c10f807b003a0254402835701521e840498773086e025c16081ed0f16052c3d784b7017a13dc3998651025a15b407b87c2812f151c2a5854d10323864373825d07be055402c853d05ba0b3c05585810516159415580968153151c2a5854d10323864373825d07be055402c853d05ba0b3c0f480ab0b020a2c2b282a9012f19540f784f509a6093204ac21f003a01ec0df85470a9a386437386ab020e152c40c825d07be055402c8549103614f404a80970ee61e8415681e9051602ac054845106b6039c020814705ce16b4405856d096a194427b428b8a8e152c2a6881904ba0f7c0aa8549103614f416e85810b0615942b386550bde13dc16284b705161ebc0a5878a843f151c2a68e190dce1aac10f847308c20d2c0df85470a9a1aac40285690f420204445887f0b930cf4441456985c20b3c17ec17d03c9087e00280030a9a151c2a5846105c60b3c00f814d0ee60bf424388111bf6035c402807f10dd06fe2a3854d0d5600140018e190dce055402c877d005607c40df8671043e15942c080ad01520d5c03d88051bf6218a10fc1f10056151c2a5854d103209741ef81550a7a166c2e1865501d6087c0c984f502e6134c455421f800a000c2a6854708c20b8c1678dfb003e2014412814d00fe1dca0dfc5470a9a1aac3be81f11c321b9c015854b103209741ef815500b214f400b801b003206fc05685810aca166c32a821f01d506fe2a3854d08e62112083c5470a9a1aac08381bf06ae0d7c40287eb000600146fd847308c20d22083c5470a96153440c8e190dce09741ef81550a7a07a40f881ed0f421df43c5817d020e03b4414859f003615a444a865b043f22ac26984f4837f151c2a686ab0006152c40c8e190dce09741ef80590a92206c17082dd119e008c016802b0fd61df446b81ad020e1e2c03a81bf096a0b9c40541bf8a92151c2a6881b051605842a588191c321b9c12e83df00b214f427b86530ac617240df410780460b7417085470a9a00ac3be88d7035a05842a5881904ba0f7c2a4881b0a7a041c0a587af096e176c10f48d78a9a151c23082e3059e00740be886b029a1e8403e8772820f15242a3854d103611a417182dd05ae0a3414482850e661ebc3f4812d0296041c00e817d0ee621ac03e87a0919f055407680ad0b36195c2c048ab8a9a151c237846105ba0b3c1e7824d102203640f742ff87fa205217ec54d0a8e11cc17182e105fe006c17e8805016a1fac355802d00fe2092431c5470a9a11cc17082e3016a1aac422c46106ae0d2c402484180a200222efc67b0bbd1fce317859e824f0a3409347f1896e388a2bfc92d122a0b7416788d7048a15fa3e9c7b70c491f462cd86570c511f0e2d681448f6f19ec2d647a989be1e962e986498cc619223c3c37d0f0336b410547798a96151c274410d809e04323b0c5bd0baa082a393c1ab02dd)) (q (ReplayFast.packedGroup 6 0x96e008806284af128c250803a849b093434980830d2d093603f80810e7d08762a58547007212cc40341bd82a602fc12c80ec816707fc05941258542148a055c1450b5a19ec2be85a701560b0c092418186d6107423b412f8a8a12aa096c54904d6131c280412382b604ba08bc28d0a39042e22d845f066d03d60a88355010611643e981468127086410e8b6a80d309741ef84590fa203a201cc03900aa00e412b85490a8e0b8c23782dd05ae01a40048017003a03cc37482290afe024c3d8821b117e039c41a40958b8205da049c5470a920b8c16e803908de005c07986e9003a022c2a5881d08c20b3c12287d5012603644098da5079d024e1ef825d02aa14f407488bf117a167c11c862f0cb613d2034c10b04ae15242a3854b103a0b8c23782dd05ae0254458831f01ea1ba4049880d097201a2085c0050a92151c171846f08d20b7416b8095063e03d43748093101a02fc39a8117025d024e12b846f08d20e9c1c281bc8073022c01c406784b6065201cc2570a92151c171847308de11a417082dd05ae048c05a86ad007203d409786e90e6a019c05e806984521ec2033c84f1052029c43540398a92151c01c805908e60b841718123016a1ab42a5881d007611bc16e80f50dd2019c3f6806900561dfc12682c080d3048c41288390302210a033c3df06c207d40ab802d015a0c2c2c385f50c0500e601c85490a8e01a4049877500ce0022049c2e308c20b3c0a640698a92151c17d87ed08e60b841718123016a1ab412b85490a8e0b8c237846908c20b7416b80f5025a1ba405c810b005a0e9c1e48817107e20341bc881280cf151c2a4847305c20b8c09180b50d5a00ec230806700d20d2c3c687f51012125c04942fb8072048c08b82c190d6228c0c088ae822f095c2a4854705c611bc23482dd05ae03d409686e9009e002405c81170452203406287b0820b02e4082424d84ae15242a382dd05ae1cd405f80bd101a1ec4173822f02d601e2091c31f024506062a4854708e611841a183511011048e2a385491c321ba43f680230a9a152c24781ab024615242a3854b103a097412b803b0a7a0b7416b822f0f62060412641238a8e152470c86e908c20b3c171814d0eea1fb40118123117106062a4854708c20b3c171814d0eea087444a81238a92151c2a5881d07b600ec1ae853d08de118412e80d710260f3c269835909e900e62a4854708c20b3c0918019003611cc17080390d5a0d440f28180824715242a381230fda0b8c239846f08c20b8416e82cf016a1ab4160802101e605343748775005a209403e81e50f450b062a3854908e60b8417180b50d5a048c2a6854b08c20b3c247835105fa06062a48547101200ec3d184a10301048e239846102460bec1a541818a92151c40487a30102222a091c5490a8e202409181810d5a0b8c23082cf029a1dd403f888a855318bc2c2418185c611cc1708d8c824715242a3803b0a9611bc23082e1059e12843d181e50d9e060401086e90faa13a4091428b83ea0d84055425784ae0c7c04a4257812a0c442a4854705c60b7423780f50dd206fc12b42898a96151c273425788de11841e481bd8a96151c27385490a8e0b7416781bc82470f3c091424d86ba0f6c20941bd8492048c3ea414386260baa091c5490a8e1b6c0918812827f24c46d789668247036446d404180821cc438e80ff0e050106020875b01f61f9a086c2e7099502a62b585b0811f3784256404181fa03e43b8403d86220bb201dc54d0a8e11a417182d7007600f40978732807b00ec2a3854d08e60b8c17082dd05ae0b3c01e808f016e37a435586e7037a010402e882301ce213a047c03b08e611a409f814302a615242a3854d1036106414680230246023c0928e190dce152c40c83df04ba043405e87af007a00ec23982e305c20b5c02e80610d561e2c0598017039e01540b580090152087e0ef8184828715242a3854d10361064146802302463864373854b10320f7c12e8143021906f6234803b08e60cda09fc337027d023e2a485470a9a206c20c828d0046048c70c86e70a9620641ef825d021a023c2588143817a1ebc16e82d70451023e2d485630ca6151c2a68e190dce152c40c83df04ba023a086c1530219048e2a6854708d2118417182cf01ee05243b980fb080a2052086c0ed0c7a048a049c07f111100f601d8853007a151c2a6803b05ae0b8404981cf0f1606f445c403d8a8e1534049803d0ac619bc2a4881b051a10642a588190a7a1fc428f86010f5d03ae00b81088127024c18f80ea8213015400440eb812606ac33840938a9a151c01e856301d6202c2d4810d0126151c2a682e305ba11bc07a86e7017a1ebc23982e1007602dc35587eb0ce204240b5805b0f1504362a3854d08e60b84171803b016e1aac2a4881b0832054c093805d027e0b9c3f585470a9a11cc17082e3007602dc355846f05ba03d4414802d0dcd03ae2a3854d0c3e152440d84190a96206425a83d7072e15342a3846f05c60b7405f80ea8213151c2a6847305c20b8c01d80b70d5611bc16e8823005a03ae07a86e68127151c2a6847305c20b8c01d80b70d5600f42b1860f0b52152440d828d0832054c234846105ce010402e835b024a0cbc07b8867080a0bfa01ec5490a8e153440d828d02a600ec2a5881908e60b8c17085990ca600f43d78e190dce) (ReplayFast.packedGroup 6 0x49a27bc54309ed13d62a184f489e3150c27844f38a7e14ca056c157015903b60aa80ec81d3055407444d78a82146a26ac5410a3912d62fa85e4895f18bc2d743518bce0d42256c5e70bb112ae2f385968947179c2bb449b8c461652239c6230b1911be32085ce88d3195c31044618c6e169222cc6370b15114632585748827198c2b843db8c6211621e3c62b08b10e16314845886af189c22c43558c4a1162162c5f105890d4e2f782c48003153c00043518abe00021a6c551000105060a88140828b05440a2414782a2051a092c549024902ce0af80b28517055c14542fd8a8a38920a5c26702950b8e2a4852485c3099c6f840b782be02da05ac15f016905260ac814885bb153425740f182ba03c216bc54b0a010b3e2a3853a8587151c29c42c18a8e14da144c5490a45095e2a485208327064c16285ed048f195c2e14227858a11646d385f2843b11ec6a241ef8bd20b120f5c2c50bea17ca0dfc32706fe05fe1958dce829b0ca409fc617070103ce1d783f71b9100ee1a9845f069900e60a6894f007600e42a5854709d215342a4847308c20b7416b834901e61a644798921091216ac6cb894102f605fc4a48227027e086428a887f0b0a1eaa0a6c54b0072151c01d84e905120ea42a6847308c20d240798699091216ac6cb817b02fe04fc0a685a905ee17dc3318605037e13cc70a846908c20b5c167840504fe0b020dfc2d7059e02e42c1838504fe0bbc160832b064a25720a6c2d705ba089c2398461069215244bc892b1116240c4b689750432161428a87aa827f0b8c239846105c20b3c02a8603013a052405b80b91aed03ce6d28039807603cc4a2894f129614a401c81bf129214544a040f385ba0b3c124813f08c211cc0f583510a9a152c171846f059e0f3c0a6821d0b5212b44bf895b11b615b407983ef0652181433185f71ae503ce171846f05ba07bc06c80db0b5603cc35f421d88c211cc1a889771116161425641eb86aa04fe1ed803b0a9a152c2a4847308c20b8416e82cf0692121c24483090316091c12b813f07de07ac0f284130b0a0b0c17985fd0c4616fc17e84ad09ae14a41c181d5043a132c48a42fd923216b40ba42c392ee255426a8d7e83df15240f787c10a061eea12bc2cf05ba091c16141eb88e611841a4846f079e095c4aa897712f20b3c16e8247122617ac0f7852b00f614f4256851f09360cec25181eb0956075c31d867b0b9904fe2398461069211bc09f83cf04af0b3c16e8247096a0d5c25681ef067a14a44ae413f88c200ec23782fd079e0e3201dc03b0a96151c23784610e1d00ee01d854b0a8e11bc230870f078e095c09f43c788c2152c2a3846f0e1e158a12bc46108e60d4423783c705ba0b3c2be85a904ae25fc12484ac84af15f42348461080611bc1e3845104ad15f62348461080611bc1e389770b0e222a2b1c355027f11bc23083c70a9a0b741678563048e04fc48e893512fe166c11c81ef0afa1f1a09fc46f08c20f1c2b182cf05ba091c2378461078e15241ab845103de1f2429485050a0604fa161c91d126a25fc11c82c28c0701540ef801d014512b626a854b0a8e12b22e4c5111bce182a2b6c5470ffa14a42b6895a8b5316142e4456d8ada0bdc1f78dcc86ab196417d425788e611841a4856d0b0a095c19e888312b6077c29483548ab3156400042fb83be00740c442c383de25e42a6854b08e611841a4895d0f7a384c2d442c185820bec2a4854705851806311860b064117ae495823912ed176e02a80a28b8b35d42e945c187f60dfa2d8c3b705ed16b648c81d512ed136e3b2807d0d5113562a5854709aa36240f744d589aa136c3df45558aaa00022d4c5a905fd135e3c7854b0a8e1e7426b879a8b5313543df45a78c6e19322cfc6370ccd12b625687fc8b37253c2cd897e8b0b167c2c289448b3f0d041a189388b370ebc4b4458788c211cc03d835112f225144aa8587067e15b22c3c945075e25922c2c33f12a9160e2348461080a15fe05c84028827104c44842fd859e0b7412382d712f2244c4bb892b12aa08e42bf8965017209fc474827705f915fe0f7854b0a920fdc3e787cd0a0a13546d7457d893e127417f456d8a92151c3fd87fd0a061fda26cc4d905ed15ae32586348ad30fdc2b3cd91065100ee4a2894f129625042948039092200ea2b2c3fd0651158e16782dd048e15244bc891312ee24ac4b28239075e07bc3e485050a0636ba28fc2cf05ba091c1ab81ef0a9225e4489892b09361f242828da0896b0b3c16e824706ae07bc2a4897f12ee2464498895b067a12d428287c089e725ec23c897287b70b3c16e8247128a253c4a5890b07b6248226cc5f90a52192c31a84a6897305e4250c55b0b7d126e4bb83b711a5114622884a11295114624d8450896b15346d087bd03dd12b63dc84d70ff1128e2a6854b101e135c3e344a1927a0ecc461449b875e0edc465449787620d721abc357117a1a9411d890688a3259c1d888da88270b3c16e8247111621dc446887b07b714a431f43d7876e0d7617b835b800217dc331855086b3198c6ff43578d4a08e411e88be86ab256c49c854708de118446383cf076e1e7a197c529094d0c2e331863285ff375c0bc42fd8a9207bc3d985030f690bee284850700710b0e16088030a0a2002160c5490a8e1f643ee85030fb50a863c185050f11))) (q (q (ReplayFast.packedGroup 6 0x11fc3eb835f07ba089a248c46b05aa0a243f2815d0da60f7c25984f6847f053c0f5864502be0f3434e419382b21d4c21c815d0da6057c34e853f029e096412e877b0fc612043f08361090a04bc3eb864307ba172a0a3c46b05aa0a240ac815b00821c74281847505be0b743f0849f0e0611ac16a82890e3a140c23a82df05ba1f840af869d03ea127c29481590ea6056c38a87e5051a10e4157815d0da614fc0a782cd028e07940b981930ef605ec3d980d504a207bc2ef823e832707d401582590325051e0af869d08ea0b7c16e87e103ea056c38a828d02ba1b4c0ac8753029e01ec0ef8147092224446d08926828f035412884af028d1c760ac815b0a12141438e450382b2056c281871b8e361d623eec15f02b60b5416f8ddf039d1e364728855065a239a2e4c27707fa159429485c880df01bc3c647db83fe02da3ecc3a3074a0b42044c34103aa02223eac30506ca0c1a3e9c29704491f4620e83368f9f034c333c0fd04190c4e18986668f9b0d042b347c988960b0a0f0c41d05da0dac3c741d983c2076411641fd856205c40fe816e8db70cf436d8d6e8f8f0e64176466587ee0dfc332850e8f87108c21382ee8b0f0a9413c858702891f06188848a8f7f3754179446f876208dc23747bd8612062c24647bb88f223323dcc21704191ed647c847b12bd1ec627c84cc8f5f05640ad811311691e8e04b81068f430a3426b479f89f21232133c41306990286133825f030d027e04f80030141048e088841f02450c6618c801b06050f4619f835c879b07d41b0812e839b0f4422e83cc8397072c0e6822c8cdf0ec41be419b83360064312816f0cde1e760c382b504be00e23cdc79b05830b041a0834319f50b06685833f1a010a4615c829105811e4e0e187928f372bdc577833d15e11e560ce826b02dd1e4e0e2819d035e060c158816f04be08b23c8c3ed07d20bb23c7c43b05a20f8c1f082ec8eb710ec3ad45e387ee178a331c66309ad1e3621481228f1705c4133816c8f13071c338826702e11dfe0b6829702dd1df60ce816c8ef30084183477387ee0e023b2c1c51bb60a640b84447888e0b3a01bc0e7006d05361fb814c8caf068c32b475b87c606022bcc34106510a46120822c83fb09840fe4089865215e404441fd83fa0a44116473f87fa144239ec19d09191b7600e86dc8e77057c0ae80190336010a39ac15f02b21b760ef80988d830ec46e4468782be05640ae86dd0d0e01fc360473381c60bdc2b9c4ab0bfd018e0318035082615ca320c2370cb116ae1f083830795115e229845508ae141415386408b070a7c1444207840e02da0fbc1a10482061a01cc03903ed11de01c8582861f00e42d5418180720602172c039061d0b4601c8476845b00e4172422b845a0b44115473183aa368238ec6bf0edd1c6e07d871a8e1f183c10747038f261e5428187908dd710e41578e028d6f1be406a86b68dd31bac39e80fd0e751b9e05780448db70ff46e64553867a154a367c3b7047a0252045c30905e500e604580388d7f1f9407c872e8d5b014403a46ab8042061a354c0171c151a9600c80088d33140c3ad4697861219ee19f85528ce3071c0b6466f833605b2317c18b0c5d19b60ea81748ccf006c18246639c3e0d5a09fc3f7027d196625081768caf00640c241fb83f60b7232ac0210311194e1ad82f28ca30cf4192464d8b8a082a325c3b30aa1128e251860c8c83135c70f8dfc80cb004408f806508a311442aa463f8476083a31ec1bb1b7507de14b81f705c918ee430885f05c918de11c820a84430edc110463584d218ce1f580f08c630db4100c20105b918be108816e8bd317a40b7462b875e0bd2314c421066d189e1b383028c4b06740c24221847a15420d4c1a9044205ba059c36f0165188e1db85508c430cac2f8461f867a16c2307c5d50ab1099613282d68a430cfc290460b864e0cac17745c386360bb2127c3870752170a125c24f0592092a290c52105e517f623c8bc48bf303fc04445f787420bb22fac3a1007917ce23c8ca484df09bc16b45f186220baa2f7c3a105dd17b60d081848bd700342ac45e98422082a2f3c33d064a18146ba8d6e8bcb0d9c16e45e38652176630b837e8b9f11e456b45cd86a218741be838f06a217fc2e1c2f506120bb22d7c38f0b4916b60cf81848b57044c0ad812b08ed16a61c8837c8b4b18641be459b804236fa2cbc31f05d9165618683028b170cf46b785f90c0e162c1924591875236fa2c6c00f0ab505e611e8178827f04fc19344af895e0b122c5c32b0abd161e25785e28b0b11e4638458385da0bac1f0842108ed0f961f282d68afb11ec6334577861215d61c782ec8ae30fbc19342e385360b8a2b6c61b1b0a06fe1fc81be8ac70cfc6be83248abf0bac1778309071e0bd46e2837c8aa3039c006854f81c2164c2ac454d8ab6175c105454b871e0df22a4c3510a8f1834192453d801a0d4229dc261049114e6110819902dd14de10580c506f914ce1b780b48a570cd41774525801a156a291c32907520ce4183446f8722086c3c340f5855a03d21a9c46f06a51486192851f86120d6619582ea81970d641a640c38196030c105859101c11476189801b0089146e19683248a2b083c280c4ad0c190f1e1fc838082a718441e340ab82a602aa034c15500d106f61ec81bc822f150408b412782a6) (ReplayFast.packedGroup 6 0xf541ef86f70df21bfc264812d0dda010412a845680bb019c0ad815908c60b3421882cf008100b60af815908ea0b7c016869100ba0d8416e875480bb11d416f82dd00ce0a8402e849f07be053c0ac815b005a1bc420781070d1e010421885cb0c86196c12e815f0d221d5427b847905f901760838159005a019c0ad809700ba01a421684310ea204b4020405d82b200b40ad806705420f641ea83dd0e9e1d443a4812d0082017423f84af02b21d5404b815f0d22118c23a84850e6e00ac05682a90c8604bc24e874d05f20d2202ec15902be1a440ad86f100ba0b9c3a5409782b2057c348836106be1d5423f874880d3019c0ac815b005a1bc4207815f0d220a840a785cb06ae0f6c33a85c71bc6184c20b85a100d21d54240847f0e6e1d240f882590c8901a6033815902b600b4378840f02be1a44150814705aa11ac25481f500d212c412b8491022e124c24a874b0dd2025c3a780e90e82095432282e70e9103a60ac815f0d220b6c16a80e900b202b4015822f02d61cda074c2d505be073c0b582e70915025e0ac815f0d22056c37882d505be02fc25f81270e8201640e7816102d61cdc0158259032901a60ac815b0de20b5423587a10eb2095c262874f017e0e5a016c2d508d60a240af815b00ce03ec34685030e2e0d840fa81590d1e010429f806908660a840a3814f092210344b8802d093e09741ef82270b96146432d84f6805b057c0ad868d07722124016802b0e221214382406982b6056415786b280cf019c23a82df00d20b743f0406982ba019c36980970fc6041c0ad871502be1a740ac8753029e0b54235806905121afa034c1f507be09741468069027a04ec09b82c505521fcc0744069851a10641b081f507be097411383db027204d420b828b023e01a204bc10700ce0574369815b0e2a057c34e81590ea6051c23882db029e0b5423581ed012e096412882550ef61ecc3d3848109c61f8402083610872064c12b82d7090a1afc26987d708320f74375419382ba1b4c0ad871502b21d4c0a784b10992131c3ef86bf082a0f643314107828e207a04bc067047e07b404b815d0da6056c38a815f0d3a05643a98147029e0b5423582df058a37f408382a90fe607a470f82470fae07ac3bd802b037a1f7c0c982570d7e11fc20c8117032a1f840b08361092a02b43c18059039d07ae033823f03da025c0f5423f82b21d4c0ad82af0556010427187b283db056c033871502b21d4c16a846b050e0a343d383cd0d7d07ae0ae86d302b61c540af869d029e0b140f484850fad07a63f982a907ba19120c9c4b1098a1afc20c84d6812f057c34e81f103ea1dec24087e080cf051c0af8159029e056c0c981ed01f20a0c3498067089e115422983d907aa0f741ef87670ed21d743b68097025a01040f4823f03d607c40fa873909061daa11fc15904b2121439c41e988e20b6c0ac867f0cee13cc26982d70962131425b412d88c60b3427082c2812f05640ad82a3054e1d1c271804080cf05640f680f902be1a4c141819305b6053c0ad82d5012e1ce401581f104b204b402085030ed615141b0823f05461d1c271876d03d2233c05680bd0b021d0c316824709ee019c258833083d309640f8802b02b2056c16a82df00b2016c08f86e901da073c2ce816103d2019a11fc25903e200ac16285170552177a096c19304b2057c0ac80f90d2607c40158283029e11d416f853f054e145c162811f055202b41b082e0812f05640f680f902be1a4c0c98147029e056c16a846b0a86025c15f825104ba09543a3876d0e8612043b5836109c6010409684d309ca1da421a84f30cfa172c11f83cd898e095a096c15902b603e4271804102be1a4c1b0828308e2053c0968265047e1dbc258897d09ae19cc33a86110b9614c41e644e388c60b3427182c2812f05640ad8097054e1ace020868f88c60b34167409783da03e40af81590d2611d416f809703ea0b8616e876a812f07b407c854302be056434982830326053c08382c5012e0aa4322875d05c212143b644b789ae1dba170c1ed01f205640c9815f0d26053c2a18283020e025c16282a90c8a1d74241876b03d619dc32e82d508d60b8412b84b109ed0b860f6828301f2051c0ac815b047e1dbc08b84d7096e1254258874305c21ba2322c02d06be03b42efc11f0159150e0ac85450a861dac240876c8a2f00ac0f887a301d907b60ad81ed0e5e12ce23582d5051107b60ac815b0df60a940c9828509661cb412e83df02b605640a38463059a25c40f682c3008205640ad86fb087215040af868f029e140c39581f506c207ac113865d0a2e13da281c47505be0b720f6c54102b6057c347814f08ea134c27a865d03d607b40fa870904021caa259c193028e056c0af868f02b21bec1dc8849005a00ac38f84850e0d0ee61dc8469863e057c0ae80448773005c447813311b9051e23182cd059e051a1c2c38508d20ee2257c15f02b21a440fa8754893f05640ad875701f61c62248c15902b61c6a150c15902b6057435980fb0d7903a6145811f01d108fe07c84190edd064e0ac815b02ba1b0c07c86b8828f11ac16a828902be05640ad847500821c74281869d028e064c0f681f5054208043f0419382b61c5423582d505121f9420c828d02b21d4c21c82af02ba1b4c0af869d0a7e053c0c981eb0cba08fc3f084910fc6)) (q (ReplayFast.packedGroup 6 0x39c00680d08a8b0e841c4454388360f8421d82d089df13bc176454184621e0229fc4cd09d60a6415d453b89921232277c2ef0eb60e2a223c26b09190c5618a8627090d10de320862f080d055e029844681eb10dc07a406982ae01a2047c545011d13b61b881fa806f003401b41f5803207d20f0c1e105dd10d6027843489bb06440c78df287bf0fbc08d4109803a042212cc17109da05b211fc3710401054e0cd801d02a605440d0825881ff08dc1d885590cbe03fc26241a3834608fa0f1c5fb0bfe17542b0863703c6370207fc59301fe038a128c4d109960844277820b0f4a13720aac3af02aa0df430a861d1ae212b431b81e3842208241ef4155875e09446e041518486078c0c440dd82a2055406e453386da1462286c53f0a821432298c3f7067a1b0222ac23708a9148e2468519840a0b721b0c61906c1145e27c84ca884717542cf8423041914261bb80ba8847108c28745058346066a281c5bf0cd90e061d9838089ef0fe419440b5840602d21c0c23d070113ce3078dc089db08440c58d9a898f0cac26344e784ee1312272c23b07661e1a271c4a11b55138611c8daa87bf36c40b7438187ee01041ef838089bf039c07044938ab616fc2eb849289af0b8406844cf88fa2892263c3f90bb2087a262c2370e1d12fe1a8865f0c1a148a25bc6190b8112d61fc8566896703dc05d44af87ee1f32254c443059d10a611d8428893f08dc11d8ce4893b2e5c05c8b40892312442ac4495892a13e417c83db87b6139a24ac4f901d2123410285e4892705dc31786368923164c07144838b4e0102113c231044d120613f802c88ff0014218445789f2133a22ac1770c5e082a229c1c702e1114627c84e6889f0ff4193444989f205c4267812f0999111e11681d904fb09f40dc443584f607240dc4431833a10c40c3816f02da1dfc166847505b608a410080ad049110ce3bf8228886318940ce816f0f3a05b2050c23d02ed00e6050803888570714111817088532ed411b8c2c8847144c10884d0882f06ec0dc4415846e12e2207c21b191d1026138820e880f08dc2a643e7851e08a21a3c21b0415011e1a3834505a10116022804687bf186c32743dd846e36aa1edc4eb0572111a1e6c23b00810f1e1c8837e87730cfc2b34397867e35fa1bac0b9166d0d965df80b917510d861d883c686af02e45a6405d80ba09e21aacb1f01722ca2198c351067e151a187c60d0ca10bf6224814885c316242e840859ba60212162c3e707d61b9a161c5d704190afe1db823b0e650aee12f8224855709040c442a98462038a072c0e501a10a9e11d87a88547086c0684135815e001409a42a187f207a209ac6e7026a011a14fc1d11b150a361d882f685170ec46e5866e850f0ec417a4283875e0bda136c45b08ca0f22132c07100ea10a4703425d80e214cc03b425b82b6057c0384259833e08b2128cdad06f9091e15d84e881fb0ac411640fb831214ec0c2406381f6018c37680fd0e85018e07f806281f71c2c3d380fb0e8108fe00c818681b7036c06c86ba845f0cf42e440a981521972113c52709d1087e1fc8326840f370c07041f5834601220f8c3f91b2507b610785110462149c27641eb876216920f4c61906fd01a62a28068811f055c04741bd809e0c3a096c3630259066e00e821e832b0c743e34193887616aa0a9c0550e69053e02a86dc80df0a740374147857a1f2209ec73b033504ee1ba82068273109c2c141258856049209bc3ef07520e32022c045026b09b4078412f853e108c144412d86ca0baa093c2cb05b2091208fc40908b6101a08bc3b705e9041e0ea8dab094e15ac2dd40f9887e0b3a076c0ed072e184c2cc408f83ea0d84047406986c2054c17e406787f2197a031c0f90e19017625a86768087057c0ac87630d4e01f43cc40418a52137a016c05d02b2056c08a802d11ce057c0348067020e11ec46f82eb0bc20c446ed8043061220b447188550016018c2ad83510b7e17fc02082f2820f019c0ac815b022a00b4034815f05aa11ac0dd807910aa041c02d87230e26045c28382890e49045e0ac815b022a00b4475410782b2056c08a802d00ce057c034869b0d4223ac0af82d508d6141c14486a280830ce40ac807f008221c4301817511c1010e016815902b60454472815f1bb62154033806900ba057408b811f00861b4436b810711d5047e008845104b5045e016815902b6045444b410785aa11ac0ae850705121b62021c18b02be0574015882d0086000c002801700361ebc43888e301ae158a074c4f9090d02b627c848880cf05640ad8115005a239c0af847508d6019c19b4097802a225a034c15f02b60cac3c680791bb61f72033cddb08f6237a02ec02d02b2056c08a8463059a23ac02e82cf00ce141c282877080cf1a643a9405d82b2056c08a802d11d611ac16a828908c60b343b787590a120b3c3ba404183a2057c0ac8339013e0204438402d80ba056c033802d01fe057c0ac80fd0d16140c37e836103ea15140ae86af028e0b54235806904ae1c0420682850d1e0104153897109261bd404b83d907ba1bdc17386f2812f05640ae815b0d5e11c40a78355044e19e4128825d09e61bbc37f84d304c901a602e815b00ce00b407f815f02b203f434585030dfa0d840fa854502ba1abc0a3814f096212cc380840d050a135c33a85cb07b2) (q (ReplayFast.packedGroup 6 0x2fc1c782a306fe251c1d0893a817f016c04f802b123e0364026893706a2156c450861d0c1a175c1a380bd928e37bc17785ef071e0dfc49d409f813e0ea40018dbe813f025c0ac815b0b22001408883110cc60baa04dc01f1b7d01fe073826680f300c40c586aa80b7013402d8079126e21f41a8860d0bbe0ca203cc02b005a025c05c807f00ae01e4138804d0ab6175c04d89230c7e08344ac86270786151204dc0ab0c0e05740af851d009a00ac2ad85d706520ce404d88330c7e1314423809f1061026e01580e70aa211a404d8879120a1a1c1e18610813700ac11b848110ea0f0c343407f809a1744452405b812e00b405c802b02be05640ae805300b601fc28e801f0c320d2c04d40ab809a155203fc02b1142039c075883680b7025c029804d0056016c2dd89090a9e08dc48f405b805a007c6df809700a6057c0ac801f013602e431283c303260be4176402d812e03dc238846305b6057c0ac815b05aa11ac16f82cd02ba100c01682710a260f2405e86c30d721a2403f807b003e014c04d809905f206bc16786d51bf21b1c371835f05da016c157843901560e3c42e88650c761064332407f817a118c2358403017e057c0ae868902b21b0c231847500fe0d3c36f40bf809a197c44240bd82ba057c23184710a260f2428e846b080600b4138802b02b2056c05f80e7017a20f441986fb01aa36ba05fc04d0cbe229a05ec02b01ce02f405f84da8a27118c2358403005a09c401582db02b2056c16a82cd02ba1b843b4872901aa1f14122851301ce02f405f87ad09b61cec1124513914e36bc44f409788c60b5423582cd012d120601586110d1511a60108e0e86970ce4026856682ff07c40bf82a084b70cf42b240d787ee0c9a04fc3c30ef10136026809f003211a204bc4050901013616d82cd048a199c04f8469000a056c0af8513009a01ec231847502ba14741a580510b8e00ac0ac825b0266025c08983ef0c5a23b447888ef067e0e5c11b80d70d9518b600a847b1151096e333815f009a01ec231847502ba027c28e834b0b8e00ac0ac862d002a2274450825b113d199e2e388f5002a229204bc5c7012e237a316c02b02b223b447888ef04b70cfc11b8744813f171c33c867d105d0136289846308d618b4026825b013e06bc01680790809027e231815f02b211d404f462d8cee171e289815b02be376a2bfc3410649144e289857f0022004c44c457f8a26215c00a884c8a27144c31686668a27057c0ae831f0b8d136e41e8db71065033607385eb08b20332030c0610d05017e0af815b02ba1254358805f0d0112560ad815d0d6a057c0ae86c500b61a12197c3f71b250c1e1fe8d9280fb015c03e8d91036b24cc193815902b60fbc1fb81130172249203ec02b098a246c6c9815902b60fbc1fb81130172243a03cc46302b2056c235802d0afe0442021c5130f6100ae462802b0656057c0ad8043119a1f741968306808700ac195815f02b601e4428832d119900ae462846302be05640ad847508d61254436802b11820d2c19f88dd0d1a010c202840300ae02e408881b510a20cdc34f872100fa016c3cb81af0f0906d60ad88cd02be376c23d88b6808711d4235802d00861fbc0da81af04b60cda185c3090bed0c1e6ed8850805700ac34688dc8057125419386051ae20c2c436846308ea0b7c16683070042006c45d882b11a20d3c0f283410cda07540c5802a860f2374436846308ea0b34468834f059e0c1c1a0832f11b10c1e231846b060e0f0c201802d036e010a197c15f02b214a426d832e892b1eec46a815f02b2015446e868d0d1e007c04d809911a20ce40e883210c0a0c2c197849511b11a3e46e868d00aa16ac00b882b064e183429e88928d1b0fbc1fe83f7116a232405c86728d1708ec48b45ab88c6057c0ac84750b55099e1338030806b099c01a467f82be056c6ed88f108f624fa33ec015104d19e6005800f001a057c0ad884d1bb62262250c4a102e919de439801510d118960ac815b0c49020643283f710bd01f603e80810ebd19d610b854c8ce705640ad80570225198e0d986628ccf199c41343239af60c8a333c00b1099198e0af815b08ea11ac6fc83368aaf155c043460f9b2a003c30744098cbe156c1f785d7081200b232ec3ef0059196e16e80ac8c8b09c401683ef0cbd190e307820c8c5b003400888208c4f248c452821b12ad189602981128c3320ec07388a48c2706740c14611846e08f449745df8c2224dc2ef89428c230cfc1a18952849b0c24329402b82be0574364869500561dda021c15f02b2093402145df867a0d0443e45d988c605640ad846b0806044a2e8c8690f9a22b22e5c3b10cbd171e0d5804a8b77118c0af815908ea00742d5c3490135027e04c809f003e0d222d0c421074d02de10180b68b3b2b84573833d15bd0fae1f58d3707fa30ea1f5c3f907ee3112078c0f107d60bb22ccc29d0371160e02881c7037106960e181a502d90e7e1d9837c855b19bc2bb828684bf0e7c1c54145855a051207ec25f01f9135e1c8821b09ae0d1a2c0c66706fd10961b38c21182e0fdc60a43679bea0ff41fd8c9483ff32cc60d83fd193107ee1b381fa80d707fc03581ce832f065c2c042fd81320bf404e41ef850207ba129c4251c0d07be12981ee8b03070c0b6456b800a13bc1c441178416174c6ba81168a8f) (ReplayFast.packedGroup 6 0x7440ba8b5d08fe2d2a2a5c00f001a185430e84ad1ae200145b98b51086211545b1432f865a0cba2a1c47b15c914de1a1833f1a9d144e10d85128a3b11ec4d84093881e340c0498c768547102c1514513842e32c2277c18b03b107f60fe84ef199e0ec467244ef87660edc66344db975608e45da41ef8f6e07ba207c40f042e08645c1440f881e2d22266cd1308f631ea263c47b17c112a623d8d52892b11ec676425184760942240c43b079e1194202447787f21f3223ac2430482017a238c5e10b2e0c7c0f98727035601b4235c635009511a609284cc819b0034066446380420612225c23902ed0fa6188848707d200f20c0c3110301110628b845705de0a6c2164439969a2e5410c8b6e885b109c144441b87c60dac1e08517084e018220cc45f08da0f22102c4f901d2123410281ac87b30e841c542b389d613a415984a886530e7403040c784ee0ff419486090c1a11842ea8101041a031c1a840ed87b203b202dc3b300b50c0e17680e906da03620c0c30503020c0a204c36d00f1100e210806087db0ebc1be439787de0e5a1e1c9e708f227aa0a8c01d02a10dee0cc824103050de6509847914290c663b282648627017c06a81a702d9029e6c78d850a4102160538085069903f614780fc82870fb416b412d8626165c0a1831907c21084220812d00c1011e18883c3060a0c04002803d008e0e321afc2810b0d0d2e1c784c685f3082c17085d3071e104c1768309006d0b8610582e10a8d013e18f804f0b2d0b960b8816d0422062c2a38577006d0b7e2d885c50c7d03c6078804884ff16c41db85fb0b4e0f32116c28f056209fa104c209045a2c8a16dc47b18790b5623d8c5885a70634168c23903b10b3611c854c857b0f8c03042af887e100a153c61b06f50a8e1bc842d070901361b7804c807300840c286ab02de05b415a803885230e640304269847a0edc070415987420562133c369016d079616982c703ca06e2131c2a70c7d08b611d8b66841308dc11c8b2e83fb2f2c5eb83af179d07d6641847b1a3d078613b864283b3085c6cd41cb88f630020dec18d001e12820dbcc9b04362d2a0dacb8b042e34320d9c26901dd01c6099857a808f10f420d8399008e01840388e04835f112c15e82ce8347174c30a853683270c6c175418188820bac1b1807882f30e84015415f85d60ccc03c415d989211ec60a402b80560e220adc2ef05da0cac34b402b805613ba01cc02b00710566015856a82af00ac2a140fd805603f206dc02b02ad011e015804681b300ac3ec40d58056072a05fc02b03b102f60158290815700ac0f04097805607f2040c02b0f2501f6015878e80f300ac23b407380560602038c02b05c9018601582d080bf00ac116405b82f216e41be404f834607d41318632809b01b43ed402d99de11e467b402b88ea056c0ac815f08c611c4026809700be013c039832b005602e40de83ef06a21834193805f012e013c0af815b00e60cac03881590056013405c83510c1a01842ad85d7022209c40e388a50f7223d2015c09702b6057c02f804f00e60cac02683510c1a018403c815b02be017c04b804f00e2071c015807d00b608dc016889d042e23b202dc04d0ab6175c03c802b0812083c1d882710cba016a016c09702b6057c02f804f00e201cc195815904620824016805b0cfe0fbc32a81af022901f604b815b02be017c0278071009a156c2eb807905b6071c3e9802b02b205742a6820d01b6191203cc15b02be017c04b804f00e2071c3da402d85e2118c1bb8471079200ac1d8804d06a218342ad85d702b2056c0ae802d00c207ac204820d0d6e032445283f711650186030809680bf11ac02f8475066d01860da892280bf025c02f885b00ae0134015815f02b2056c42e80610bb2044405f82711096053c262885880c3017c42e806100b60bc404b8057000a16ac06a884a80c3017c04b805702b2056c1f781130172020442e405f80be018402d83ef0be201e2030c05f00c2118c23582f1080601e604b80570c4a00142d5405f80c20134015805f110a02ac44083f7111d017e04b8061009a00ac0af815902b6057403e855b069a175c20980d500b60fbc08a827100be0fdc49988b3129a1474262820f1092246c11880a701ce01e202fc09702b2056c02d83ef022a015c03085d902be057449d851d107a02f405381b300bd035602683510bfe0cfc3df40ab8b96016a03ec097009a00ac0ac815b00fa016c1f7811504e224dc491855b0bae1314107890d046206dc32a407d809a00ac1a8861d12a20bbc1d8854a80c3025c02b804d02b2056c05c867302220fbc138855b06a201f42eb860d00c202ac05f820d0bde189a05fc097017219cc1f7805b009a0ee2055c05b12460cfc194407d82be05640a7802b012e02e40ad8057022209c4026807d12461314486407d812e02e433983ef00ae02ac303815902b6057c0a7811104e2013403e832d0652025c33983ef00b60cf44b54061812e02e433983ef009a22041a8860d064e0cb4443405f82be057424a806100bd02f604b80b90056229c073883c813f0cac190405b80b6027c48f804d06a2016c04f861d114224dc30683a901aa02fc06c893b072202f206cc09701720e2205fc05b013e2284026855908b202fc1d4809705460dfc4a3893b0172151206ac05b013e2284026855908b2))))) (q (q (q (ReplayFast.packedGroup 6 0x123401c853b057211d415383af05b50a9e24183f708f6058c2318597071e0a9c2eb86371869118e4e884ed1b5a18da15ccc37188a08e41d7846313b6165c1c782b9168514ee096853b090627444d182170c6e175c30d8773076626ea29dc46313b513b64e983af0ee513a619585e089cb165c2ec85e089370ebc2e6449389920bb2246c3c5059e05741d08597090627444d18239002a19d2241c18d08eb11ec59e82d11869118e0c68c3705a22d0a1f4c47b18b90f161e28c21007230441f48c13087f10a460d43e9847204b44e68b330c962ea2137c7c11b660fa41374429867a03ca20fc53118250f166108c1118320f1423c8c1c878b08e460b81590742306c2cb89cd182e2ccc015818106ca304c1db8260862b307423c8c1885ef11f463042d588f6316a167c47d05a9057623d8c50822f0fbc1d48d808157058c2a6405b88f630a201cc63f00b605740ce82cf189e00e461c815d00b602ac0ce816f175a084461981170aee139201cc15d00b6067401c41fb876609820cfc4eb088601e620c82f700f1052e27c80210b3607ec18a81f7078a067c0a580d90b210e7e24185fa84c3169c02041fb8042383c23181fb0f81052e23a805f048e195202dc63f00b605740d5839e80b7312420f8261184a02ac02d815d09f211242a5814b063a0c4418d8c331872096411884eb08860ea406c80610abe109c28b441f989209841cfc05b059f05740b682c9815a13e411f848c84c311e46264095876208dc04a4205876208dc3c341e389f2081424682c904c2110c16784e880b7016c0f180ab184a313c6198155025a30e215cc2170f0d078e60a805b0156313c2cb812d071e30e41f6861d06a2005459d405b989e016c0ae415583c6055202dc9d50572313402d8c391676107c055405b984a02ac01e8181071e007c5d6805b157e075462542b99866309405582b90316112c2df8d8f0c36055461c803d071e0e7c5d642b9984a02ac0b782110c6e174c6ba815518720c4429d803c82ab05542bb862a81430ecc11e84df1bb20282157c23909250a4627c82b908a1061e0ce8431055e05bc3bf8159045102ae0c38c4701560654135863e830f061c1488c4700971c9c2cb863500950a466198c4f030e10a461c89d5052230945d6823b076e2cec26f8df7033a174c2f44291830e27546198c4f085230e411c8bad076e00a42e984550b7e126c316404b8356178418f847102160a441b7804a886715cc26f4187982a311c0c380ab032a18cc135c3870bee17bc228843f00e5061e60a8c33189e18cc2148c39188e17dc59d8309042e2eb408bc23b022d02ae2768187015605740ce82af086605ba0c3c15d09da313c0c380ab085230e40ce816f175a0844135873d0612045c61944ed82ba02ac62381590861061e0c380ab09da30cc0ce816f0efe2eb411d8c4f055e08a2276c187046202ac322819d0c2613e424684ed015919166198c4f04762eb20c3cc150c6608c46198c4707420564055818703422eb411d8c4f044b1644112845681573094055863f989a11e4624463b8f7a05da055cc470156313c1d082ef08360bb2055cc47085230e41d0859701562cec4ea824f0bf62eb42c980e704d110a62148c328c6711f46264429988e00f4023812d071e0e840c089d516763134010821b08520b845d6462d89be2cea0f7c1ef04150ae627582b903520912201c3a10bde0bb419583090aa50d8e1b18402887708e411b8bf6857b085c321412388760af208dc1230235189e11b8dd702ed1896563833f189d186623d8a128c2f0cf42b3461188f634822efc03d0bb30cac1c783270ba3185c704414d8b36383c1d4833902990d1e6ce8346853709dc106429188420a4209cc13905120a6c0b845cb970a2ce413b8b6a870f0e841c345c7846e0b821f3c791062d006e00d800887c305c43c583e686530f8419445c58f860a222ddcbf5143a039c5c5439d873a01822dcc33305d50e761ce852a8b4f193c233c49b09bd0e9e233846d074e0f9618682ec84d709ac1f2431786221352182c7d5062e0c122d0c0110026002c4d24317862e01820e7c2b505620b2c16381cf037113f6111805e89730bb42d082ea887312c410d843889230edc36d441f801a0ebc1c885a487930cfc07943978a8a0f641d4839680e3075403883dc81c70ec407140b3839201440f2406d80da02ca051c053014505ee130817a86f7068427e84eb0886123417bc3e307910abe0d084fd09120dec276873c828f0b2c2d3408389220d442ff82f7010612e2088c1470222046c20f82ae877b0d0c329439b87360ef41c345b7879a193c324849b0347068c07045ab846e08ec63945a784060bf22c0c5d3041514ce2c080d28a4717ac22c854689b71234299848689ab148c24340f989f2114427582b901f1107620e810b080906b619b84210b2d0176283805d09a905ee0fc817b03590a8e1e982a2885310a426d40858016021226ec18d09b9164627c84cb0536115a221c4eb088613a201fc373007e02d22c3c5b702e915ee00281808a970bac18180e909f2117c29141578832055a014cd7500520bd2013c61d004e0d4206fc47b171100be23d8aa6805335c46fb80e1005e05da013c6151bee0ec46ba854b050e009c06f813105ee0d0c6b78d71005115ae23c8c9a805300a419c800f001a2a9400280070146) (ReplayFast.packedGroup 6 0x173c4f243df808e045c16d8c6a822f0f7c02381170896063424f814b08fa2fec11b81d91729127e02383e901560f7a225c12d008e0bc44cd864b135e085c20389c2822f011c1ef812d093e06342c6847d022e16fc6b0844b0296358a24fc0470156289c0a584ce8157059405543df808e0f7c00782db0ab2164c2f6833908fa377467183a9179e052c24f84df16bd17b61ef800f06a21834310832489c311ec66f43df825a1382042c08507be159a2e7c00d1699138602385ce882f09ec0dc436f89c237942bf404588da0dbc02243458cb218bc2a6426188f63352103c47b18d1011e0238206847b08f4130431997b215445b4424980aa071c0578318839f01540ef82fb0bda073c124430588f628b216cc1d1082d081e2fa8207003e0c1416c42198432085c33142d9868a0b6470746758a521cfa1a2c01f0689098e29482628ce7002c21b4667951200445c444f384ee13ca1bdc01506f5199623c8d088287050c24445b9842e07822cfcc7918d20f7464c45958b3e1652186c30d0b7104ce59880151791022609983fd0111197632e800d0022261a32ec9a9001628fa2d0c5a11352003c5a345a1802a19721f6ca3d0016269a17bc3ed0b420bda331c21b18e108665a2821916c917962f28995002a264a2f2c00f001a2a822cfc00d002226022cac9a1001628e2246ca01001629aa206c40d132200444db440d801600345244409937a0ffe0068b2082cb08e40b281670ec2112a1f3c9dd001a2d121f2c00f002a26e21dfc015001e26da1ddcb5308f22d3a1b6c23904b10c060e3825884832e7423c8ba4840f17d40238311040e090413785f106020db416c430588ca11741dd830483db0ff42b282770c1217542cf81ec87070cac2bf437b842e02a214ec36d03590176206805c848311b41f341f984820dea0a3c1f9028d052e0a5848c8273109c09c41578706055a035c29d00d50df613b85150ac9081e023820704de0efc1be420782b2081a1bec311081217c216cc26f062e179416c82d6869f11ec677425f81720ffc12f42079b7e383c1d083bf07ca0d3a061c47b198103061d980c30f0e0df40608206868b0d142ca465d801a277a09ac0050269068e2fd8d750b26068a072c38f01c900c6073803086a7363c6c2865c858b186c15641d786a6075a09ac2c50269197e2bd82b88cbb0cf4328851f05e517a600a85e88cab014c6bc464b802a13b44d5464987621732322c237069a101c6b8817782c605da31fc31f0a9518ee23d8a2a8c6f11ec59543df82620f7a041c237010518d623d847d1a3918ce23d847d1acd020e1d880828ae30cac2b8824e8c5b11ec5bf462b88f62e62312c33d05aa147c32944f7867a13da055c34d1ae208e4055844a8c470ea42a245e9842e101a2ecc3b7047a1cca2e7c47b14410afe09982be8b5b029c2df434b8bc20d2c2cb45a788f233fa2cdc3510b0317fc30685208aef11ec684457387f20ee2299c47b0a6514ee23d8bf88a6711f46ae452788f611f4589452588f611f46a8450388f6286a278c2170a65134e1a1835c893b09c4708448388f62fa2231c5cf15a510fe4f6800d16a9107e0018180880b297c0088b5087db16844c1800d14750fae52e801116910fa623d8d5e859b085c16643159b1e186c18a43d788f62bd21e4c47b16e10e6e23d8b90862b18ac2bb83ec85ef003c23d898c859f11f423d8d3a857311ec67f41db88f62bf20d0c47b1a65045e0c6858d0a0503ce23d8d1280b7151408b83d8809b013402d82db009e00e40a080f307d20ae2079cc21182e03cc5d4414181760422026c04d078a14ea079c41f183501360a0805b0072013c18a804d03420f240ed82b908f60b3c19f8c5d01e6314c13f8bae83b700e46218c6318aa27641fb800f03b50b3e5648ac508522b0215cc9d3187e0fac55e800f0f990686026831500b6013c01c81a10572310c31289d9001e0d443068325065617bc17b42b98342013418a805b0282013c01c847d08f60e6c1d08ac302b630f20d0c04d062a016c0278039183e304c4e68ab9067e2ccc00683d71751013618a8039009a0ae4202847b18ba315c62884291879013602d814105f608c40cd81a1031601540ef801d062a013c01c837704920ac415b81cf037202646bb804d0bde0b3c24e8c1f176a276410b82f8859f0b3c6108c1318360cf413f8ba8880b3084609843f182d0fa623d848318a10f266108c1f18262ae41e48c1682830504608419f89f2067a161c52505850e6e5d9823b07350eb600e8d76827f04fc28f8dc6873731044eb8bb30c462cfa18ac05b05b700840c042a7867a0f5a0edc0390c4a159a0aec01d03b616b2054c23b0a99016e054805a820f119422e8405073502a60ae82a7007202a416784f9091a0b6c1f483f7028211ec62b81071679050623d8c34820f0cf410b8dc9075213ac11884630b0102a60ae8039054e0ddc08f8425062a308426984b109f212346098c1b0a620cf46e483a907560eb422884eb07b6149c0d782310ffe041c3b184f10152050229dc2cf062913b600f81808907317462b8531176111066c78d6e82bb0a9c220848302b91236096831103c5120e22083c5059d11d623d8b3c88c735d46b8863b05e5110660b8315078b0e84220430f842e082a16ac351061d0a9e153805b80b6303a153c2a705730b5460f42a7878a)) (q (ReplayFast.packedGroup 6 0x2f0c20a84c50c8209cc13a818f0322075a038c1230052051403880f902660cf4098817b009a016c19e812682f7015c02d817b0d4a06dc23180a70b7e0f7426741b780b6173a0bdc15f05ed03e603880f90267100c2fa40f9867a03e4098c0b908060134093ccaf018e0eea07cc055067a35e402d82f7195e057c02681270db501c60db8071190a320c2d08b470022296c02880f901722ee4248804c81f31a942d280f880e306dc19e8131017201340f1868702660afc038804f18e504c619e805b0262074c026413180ae016c19e81330d4a32bc098827f0b9904ce099840904fe10fa099c133197208ec0bd41b7836e01340f38c851906169436d41e7836e013419e840303a5078e3448bc883a732bc2e485cc836f19dc35481b70b410516091814503a6196464b41d39bda278a0a2c1d3028a327c63c8c9d04ee098c5de41458052013464f8677028a31a20e7c2ed06d61f420afc0b900560e640af838d08020e740c9c3330325057e1e0832902bd048e3128122836f02e419e81310b5605ec13f8cad08f2016c65a417b997227bc5ab85b1076e10ca098cbc717822edc5e48239026211e41d485451789048e014817b18f2327c0918acf039e01342ad83bd0bae0c2414d85f7036d073e05c81cf192d048e0148123192e2ef464f8c79009a09dc23c8c9b074205640f184c518d1078e0ef82ab0449048e0148c970d5202e40f384791936097c1ec854503c60c6c09141e7803a077c155847919360e84112417b82f6074e63c8c9f193a0b7c13f8bbc839f134c1d485450ad505ee0bd8c79193e32740a284f30099051664e80290d52278c0a28bbc82f731e464f8c9d18d204fc026827704c61a2209fc677005104c61cf8d6e805300a45e18ca3193204fc6594111803a077c301818902620aa2014c02918f604445dc4145847a2d2a088cc850a6231e207ccc6509b22b2a014c0f90051022e19e83f909ee18143048d751b6a0dfc1c7808b05d903e625980f9192a04440e7804d06ae328419e84790b1a32944f2854b001a0932089c23b0b6d03e6088858b022203e41d8855f05e2325c23c8c9b0b1a152c22b82e70c4103e6348823b0762044c29880f91add044e1d88c9f079a0c543274111822232846548365192a0d9c117827704b611e46c28ca509f2044a088cbc10d1a2f245de8111067a178c5554127875207b2089c5d70cd2083c1138510822300145e485fd177a0cf41fb8dc90752114431f84f90a9606bc1ed84eb0636180c2ed812702f6196a07cc1a316ad00a601481130222051464a8ad101f231ac2d683dc81f32b441a1804f13ca32a464a82f1194211e4652819f169a08c40638551009a0ea402b80f8828b00a4089811105be0a342ff85610b162b3c2cf82df05160e3c17881f9044a162c33f4029822604441af8ca9192a042463582370052013413b851504b500a61af80551af227946548c95021231ac47b88fb00f603dc65081e700520ea40e94029846e0cf401481450c0a198429683210932142a0f3c0f7067a32a447b88fb00aa01ec1fa81d3075205120e9cca101f217ca0a2c2370052189c39982ff0ba6079c0a281d303de083a1afc0551af212743608367084a0a342fd85d50d820fbc1d8807b07fe115c29883f318ea08dc399820f06be082a22bc9e308ae31a224ec33d00aa35e44f18457021231a222bc3b1046e00a42e98615041619bc10884c1071e115c64d43ff80aa077c0a9827b0b320462089c11305be2efc5e48aab0bc62ef2089c0551af22efc5e48bbd07fe26f207cc45101f213e40d78113024a14fa1ffc3f7067a0ffc2b3411182221a3216fc33d06862b3a088c111039f32a46538c95067a09fa088c2f1039a0ec4348823b0d1e073c341824b00aa0444212811f0f89044612586910762044464f8c75067a1b042ec82df07de04c424e411184760bc40e6852904c61f2c13881108d2332e42988c9c839f1a3c0e786828d1f0d0c13f858b193d073e1d6801d039d134e269835d067a2b3a117cca9194e08bc64a45e38bc60e3c0ad468d977e2f1c5e4842917791a0e3418ace8ad30cf42b4468b867a031a344cbbd045e2f1a131c3b704c51a1e5558adb159609fc56c44e382f2138a194c31b065104fe1d883f7027d1a160068b50847b0edc11e41378ace04dc1ae468388522b6a33cc33d0cf11a0600686488cff37ac64d467d801a189233cc0110a3d19de00e8e0a8cc70d2c026465988f218fc64d464b8c9627ba2c5c3b10b15152619680110a91147e329851f0a91192e0068b568c4307e4112460b88da0c7427f84d48beb320423c8c7c850f08dc14383b1034517b623c8caa8b9b173465645cf8bfa2f022e6c479196916961db8bb88b1b0c7c2f0863f09b613ec25c42b389f20aca26cc34303aa1362141c3430505161600885cc89c732ac23c8cb0899f1614636437b899e0dec02084e3001e0f7a271c12d136e005410b84071391133e055837a893f0e3c305437b86f604b416d849f13fd0dee1bd849f801e10e602083df807a0e3c2f8832b06a2169430683a9064a0ce46ee41fb847607ea1bdc12d030200844df837b134d026e30d87728083127c1ef8047022e01046538bbf046e052c65284390a990106023811707be08e424f84cf15a2026c65183a90ab6193c0208ca8899f08e42718ca2893f011c08b812d0897) (ReplayFast.packedGroup 6 0x77c17d819b0556051c02f80df039206e414a822d0f6218d206fca79147e29d41fe80150c2d02de01480630132014c0428a6f0172001c0a8801d03be0bec0cd82ab1a12051c02f81c903720a5411684790f623432042c02900a602e4031805902a2066c0278084813b085c29140998052014c05c804d013209dc003807100c605440ef82fb033608c40278153041e02140e485d70372361414a822d05261ec403b832b089e046406f819b03160bec118821705f2140a04cc02900a602e4003807100c605440ef82fb0336195c0a98085039206e414a822d0f6207da029c04f00c6014c038801d075a026419c833d03be01540cd809d027602dc1b980e90c6502661d682f7026e00a2029c07100c600a40a88047075a077c0cd808500a606bc23e847b1aa202641ff406b842e1f3a031c029008e018c03580fb857231da035c1df0cae078c014810901720134031807100d60ff42d0834d0ace37dc19c833d1a4a2f8c1db811080d734ac6938b7903222f92031c1e30052042405c804d00aa077c0f78047003a062432b80fb04620b1c15882b7057606e4301814f06720da40358349087a018c10b837d0266003c4dc41f788fa11ec6b541ef805207b602381d683c7078c23e8dea83c7078c64d81e788f635420f1c19b03be00a400e83a10bee03ec24282c7099610b42f741d780e204ba0c8c015054d053600a800f135d027e19e851a8053027c01480a301e6027c01480a300820872014c09f005203cc29d839b0336062c17d8231042e0be423d814c830b08ec326861e82bb010c651414d809e288204fc09f0af604220a0c0431965043e0a18c92813f064408782b9032204240878143028212cc1fb804d013e18b20a0c191021e11ec696410f821e03dc0a0410f8322042408786110aee131c1d885310ee6009c0278a0a821f05740a6804d07ee027c31b83b10a621dcc013804f1365027e0038217030a09c4087820d1b6e180c2eb838f0672361404f82ee830b085c00a81df030905360a6814907620bec118847b034635bc6b4415d827e037c0ef8007002a085c0ae8271030b06e40dd82fb033608c40c5830f0b6605a20aec217041a174c2eb8d750589055e00a82bc829b11ec601408580aa077c00e82fd04ce02dc04286028147053463d40298052322204cc15d02ae1142029c053003a028c04c8267030905760a8801d02ba07dc2c8805e83a72cc41b08b8e836f361412d4191805204ba0bdc47b1aa9052623d8b9e828711ec69e413f88f62fca099c47b0a9a085c5cf4131842e0a6a097c0431919049e0a1848a823311f423d8bfe820311b427d8093863a1352044c00d0f99021622f8148808701c4044804718ee324c0218085182609dc0498acd009e319c39882371775024e0388089008e31dc04280430a0a319c03880471926304c13b8b49190e2eec0638237098a0ce46d0829f07d5021602180710112011c63b8b49010a2b3402b809318ce02e40238179191e2eec1ee8237068d024e05c86a4810b022405c8655008701c4044804718ee049c0428c671926024c6098277190e0ff41a885590cd6175433a850f00860a6a049c04700e2278409380b900e2011c5a48bbb080e08dc073840f0c46153a042c089008e01c40938c9318ee021460982770ab2175414d840f0742108c1fe8c86810b0224023807113c204045668127192631dc05c8057190e00ec3e683410ab60fbc2eb83d90456024c10682710a0e021408c87ab14ba04ac0948256820300740ef80710112011c4f08c771692324c33b8c1304ee321c1fe80c70bd60ce4230855d0bb5022609f812d020202242d0813318f10226080813f025e01340a6817b009a01c416d81b70322022409841b7959e17940bf419188ee03245a5417b8c962b6c23b8c9e819309dc1fd83510ab6156430e85d708c203242e0414d80823252080c4ed027d03260648100827f04bc038814d027d0326064829a829b304c644834b190d04fe0388127191204bc609817f190d04be097812d025e01c46498071190e01c4644804f18ce2eec1c0858d192104be09f812f02f61684325804107ee10240a683e709da17942bc8de507b9053609f812f02f61684020864b004205320bdc12f027e05ec276813282f704fc21c812e828b0e3c2a3412f827e01c45a48c771912049c03889e11926015c0bd8c67028a29746458bbb070208dc6488479191e152c27c818f071e0b9c17082110f6211a40978076831f14ac28b8591051105ee4f083f70f9a2b340ef817b086a2eec0fd8153192105ee52e8145865e322a09fc071026231e464a813f05b62d2c64f89e318d22ef40fd80e7046e327426b814b193504fe0388c86826731ec64284af159504c66438b4b025a00344f14127969200344f0404399220844021840e811317941f380890811048e6c8825a80f70e842b885ee80e301c464c8c7f005232cc03d812301722d442028c1b1786003413b80c713d20ce419f8ad51b1607440ef8e0d18dd048e03884e3005103e634289e880f701c463f8cb3193200a403d80b916a2306c0ff8bc304ee0ee406384c515aa156419c8c6f08c21574301407b80e201ec56a8c9900520e5c65880710bd901ee0388c7f196600a403d8c1b03fe09dc2ac85d505362d4428983a1084501ee03880551af227a403d8c7f196623fc480813f18de))) (q (q (ReplayFast.packedGroup 6 0x2ecc12d8bea836f04440048105008e11e422987890ce208a40c5828f0b0607441808175046e16fc6018be917fa06dc5d8411183f200240828047051a0be421b81111a82310413b8274822318942ac846118be0bec1968d6b04ee044217dc30718190be60238a830c4a2a6a0fcc105001207e214fc011001a012c4c641f988f2086c14f81f9008e34f40f08c3c853f11e410d81f90c4a190c6b4827718ad07e6008800d153229644c684e903ed002602b80b9020a011c0b98009058207e414f8a83002210dc5f5429f808e05cc02b80b900120b040fc8105053e11e4174c43717d10a7e008829e8583015c0e384530f120f840dc82290eca023405b41f9820a07e41468625086e3012146c04b058107e608281f90c4a10dc23c8bfc83f3012c0068011051904161748051038e011c0b9867102e20f843c4818b0422160c11481d10eca02cc14c808d015e01dc082832b02ea16fc6b881ef05f207e461842f9869a0d4c0068a0a85d3011c1748d0314ee004468682f78c4a348a174c0470b4e11e468482e794e619e468d42bf82020c4425c422f832208bc15f42e189da0de2142c1b51b1e186c1568284833713b40cd425f9406097c53642df801a00444c442c1801a00444c7409385b601843c8809285170a2c16089ae802f005c03642db88da0c6c25c42c79432262c511809f14410b164d5800b14810b0614580111315062601e85f1031218a20c8c19117e50afe50e847914350af65d38479173d0aee595847916590a161428b9485530c2425c42a78022002c4da429f88f229fa14ac1ab059207ca036c1ab03e61c9c18f85e10b2e01b4235429396f6004453d41138766044a146c47913190a2e006800b14850a2667d849b1a1d0a1623c8b90850709ec5c1427d88f22dc213dc47916fd09d61fe85a284e70fdc1e342678622152a131c3a10bde04e428b425f9a0a33f467f81af19f5095e19682d4849b13e41e7410d827204320d1c2370762068c16281b4845f08dc1d88467036908ae2e880d6844f015c13e41f983f23412112c2371b45070e0e1805e843b03540b64215846e0c02109c4791a6507fe6a484791a8907260e48d2c83f307dc0cdc19b19fd07de2278501053507be3328d0c83cf0cf419182f283c7350c69f8b0106de34120edc211053503c60058648802f06ac18f801701e1074e33881c7034e036a0e4c4791a5d06d62df85d708a906be005832e833711e4681419188f22fd20c4c047074d0176142805c80d701ac1e140a3808e028a0a9c52708c5053e0fb8cae828f0efc21f4031801a00c2060c23b018105160b0837a822f058408b414386ea2dba017c02918d5007600e802e80c7018c017412f82c200ba014c029005d02660f6815d00e204bc0218137025a026209bc3df193104ce1fb84e481d30fdc2ef85f0816f09ec059409d80862f0a047c0470285016e23d847d1735013e19f85e2805f02dc038804f01d2016c1eb80b7026e023c0178133013904ee184854a826f016c2bb409d80b602dc079847b1a360d0c24b8be080b711ec09b809d011e00bc05b813b0172016c588413b826e027405b847b16162c4458b8531156104de04e847b160504ce05c8396813b023c04e802f01f302e40bc409d816e166c10e80b70b3602dc047847b05e2027429b819f17122fcc11883b103460a3204ec47b069a35d46a982831a9d023e293847d016e166c0f3406b88fa01aa017c02f0b42013401780b7011e2bc43128af6811f00bc05b8133011e0d4404e860d01f1023e1a8860d026e023c2b98d18826f0bc41608d07092e2f72099c02f026611f46914133816e11f43128d0c81f3342c0478d26813b0c2c1de406b88f628a2017c0e900d600bc00280b7013a013407c8179133a2c6c58c82770c1d03e65598b0d06c22c1204ec06b005e001405b804d013a05e407c847d174103e6002855908b2085c2dc802b14620514604409d813a0d4430685ff08f614845c4409d8b72355c2b98d64810f11ec5cd406b816e00bc043800500d605e42934087816e00bc0268005010e02740bc855908b20ef418483510c1a11f417682eb071e0cac2bf85bb171606d4068409d8ab211641de83090ab6175c1a8860d0c3a17fc29082ed071e027425b84f103a502765c3809d17e1021e00280f902f2021a07cc55908b20ef4184855b0bae0d44306861d05da0bac1c7832b0afe26b42788a18810f11f451985b9136901ae23d8b0b0c922ac2017c0e901f200bc07c847500d609dc2ad85d7041e08c407c818903a2021a047c33f0ac9021e05b855b0bae0a6c10a8213069a374c1a8863908f62e641a184a5094e021c297808e81f303e4035411187fa36e207cc5590baa04c4026406b87ca052405b80f915922c6c2ac835108b217543068b09067a1944329856706560c24174838f00d503e605b834d1ba6156c2eb8217009a11ec2a6820d046206240e88d55067e17e41dc40e9802a003c28e40b7816e0b6c09740b785b60ae416d81db009e02dc16d847b1a7a2dfc23d8a13001e16e402680b902f20b3a06fc3f706a21874306849f1c1102de02780b705b62e1423d8b7b01be003c50940df96fa12bc5c040b7816e0b6c23d8d2d1a6600542578d38816f0b6c0a14099808603e2042c04316a1014e2018d1a803b02dc014805301720134042807100c6001c04c8151003a) (ReplayFast.packedGroup 6 0x74c11682b306da34d40df8c4280ff284403f8a16811b014c04680090ce2062c229822304221e2402881c703e6064c0d38313016a09743568265023a0494195822703a205d42df84731b0a029c06c80d301630e3c05840d9801a19444ce40d182f20e8405c82ed007e0992046c05300121e242298223017e160c138808d042200d40e3836d0166074c11682b3058628bc513808b13b102ce33885ef074204e4058c5dd05d901fe0c984f90892063c108838f01b238242a08442806b014c004803500fe071c22986710446062c04680b080ff00d402981c7001219c40c580b108a6088c03f8a0281633404577879b0cda07542ab85bf014a36141c186ac80ff19c40c5878900a2071c00681d317b60994052807e806b014c0e381f3006902360d28789038e036c12440358012014c0468035016200342cd8af315f62bdc2988aac816328344cc804f140d00d6338818b08a6088c3c48051038e074c13280a501621464059800d006a0c2424984868167282c4e8808b140d0236004808d0806282a046c53d00f5014e04680531a5a014c04686671a1202cc6a28155020a354a059c35b01a1014e029808d19fe29fc00882e880a7014c04682e7034602cc008862517f902ce0aa8105152d014e0468053016600246998a7f02f217bc00880b9065630f45f486410c7a0192059c0090166004431283510bfe356c068c0090bde0e840e7824e81672a342018a9480a7023467f800900a6344a03dc60d0bfe01ec004408d8012023405980d105260abc698854b09f20c6c086834505de08c422180d881a302cc04680090242024416f80d1065e10dc5f740d18012293c54382371502044c12c80d115090486059808d001204840088073086e2f9a039c5ef0742065408582ed00e604341268386824329f40bc85ef074202e419582ed14ae0dac19b842709a208440fb8a868167023402e80b30242068c0aa810517ed04866a68d47001206a400b8bf1143208dc11e82591a960346164816b089102ce02e808d01660044312832d0aaa0abc3038327064a10bc19d80d10c92041460340d1801200442ac84590aaa181c157862512c625846b1854b0c7e0c2416384491aca032c339821107e20e1415183d501a102ce02e808d001206a40598017022305540828a9d015e1892082c0090352152c27c831b0892043411182ef0abe03641d4844308a208c429a81c304b102ce5288a8f067a00240da8d8f0c3e0bcc09d8a92815f0a2c0aa840c811b002402e808d04be06a400b408d811a004402e80af1a0e19245ee40af802202bc19786251a4d02be00886251a2902460d587270bc2165c18f84c9053a123a046ca6f00ba29c453c8a4d0a6229d202ec0090bde0e8408582ed06d61f4419b838708ca109c28b83ce8013017400480398ce20c3428c803880bb0624004c00900ba0a0c046800908a61e24338822903160a3c2c181d102ea16fc6c7861b055a0aea046c051038e00240b984530f1219c4108822903161d9414c828f00ee160c059832b03a202340ba8d770b7e16f46c285d501220c041068237057a09dc1aa409196da2de4227814280bb01740048b830122012c5ba82850575024602e8009148e0a9c5ba843705750176004827b012201741bb800904fa05542c6824081270db45c6409180ba11e4004804b17210176004805d08f226c4522867316550176004827c8073011c15f826e8013024402e803900a2071c00481730ce205c41f087890316160c11481d10eca0a6405980a5015e01dc50e8335001a024c22e82a90b0d024601c805d036e199202ec0390222017408281c702e605c41f087890b0608a43b280b301220234707821517d50416082811180ba00e40048051038e04441808231046e08e422987890ce208a414c807718160cd4080809309721214221411180a2071c68b867102e20f843c4818b0b0634a41148d2303a20fdc14c833d02ea01dc2df832b0c010176004803900ba04840c88391038e05cc0b883e10f1208a43b280b3015e13b423c82e102222fa20c8c1c702e605c41f08789045202cc276821282430174082c039038e05cc0b883e10f1208a40cd80b280bb00e402881c7001219c40b883e10f12062c2c1822903a20a640ba80770b7e11e419a8d8f0c36024c22e84b906120bcc19e8d5b04e635a201cc03900ba04140c48d2e820b34340048d49045e026e18f87270356111c00b405d807201740c481c880bb002401c81ef03fe11bc0c840398072017404d8105002210dc0c48bea820b0624541409b8312340a02ec0090072017404d8011086e2fec5ff8011065e303204dca91153e29541d8809b0369017653b801105ed00e6004803908f201740828437031211e45f4405d831233fa01cc4790072086c0048105035a1894157854d06a2156432182350466187432384591ab60e442c282a103d209cc06983ab00ba04842618279038213d20d6c479151a11bc5294105802200344c682db035a178201cc00908f229cc6898011072207a41fb8d20801304140048039036f071c12c8237032100e60048039151600440828437032100e623c8105043600246aa829f036e078401c41b7817211e4004804b14360414015838f0322044610d85c6801304140238009022206dc22987890ce208a40c5828f0b0607440ba83010b7e08dc6c28c0d180a)) (q (ReplayFast.packedGroup 6 0x31e2ee8670816f0f8c2fb408f878a011c1e740618b860182007c3c50742011c07c8597018e011c1d0859701f200240eb83c5011e17dc0268309001e168406780b71a1e048c69240cf97c6048c5ee400f84ee033c0c6800f044a02ac5fb8123180d033e0558a1f077e048c51740c78012075c15c80c7031a1862063c00903ae031c59382d117d9031e11b822503b2172a062c297051e0792053c62d1691023e0538159008e10c400e808f1925029e0538053014e011c668840319e502de1db80ca814f011c004810f078a02dc05383a10b2e26e41f28a35059a283205bc0a700120e842cb89ee814f00240538b5717920f141108cb8814f008c1d083e5078a17bc176832b0612032c1d4838707de364c5c78d5905a6344201eccdf19c22d7c029832d002213b416a8cc68073014c0538cc7007a00e2053c0a7007e1e2422980c500f602dc33d815b04520c2426484da818b1e24062876503a503163c481c70ce2080c06280da807f1e240e3867100a20bac3568077007e04a40e9409f80a6337c1968a65013e01ba032c0c714ca156c2eb806502e2084414d8ce680cb014c66f81bb065a01945af40c7838e05c410881e119cd031666f8171044601ba053cc2708a6339c108805303ee32fa04fc32b05de01440e3845300ee088c129407f88f2337a039c47d01a901be23c800a80b315f4664401f823a01bc6e780ce8017007c666812d13fa002c0068b648017007c666804719c6002c03d80a719e1007e1788053001601ec0398c710b020d4400f8ce3009e33da00fc04b16ca00344fe400b80163334029801f14d233c4675809f0c1a01641a8401f803e30ac029800b199a33c419e8cc300a62d940638cf6803f002c6668cf100a60cf46618cf7003e338c5ea827f02be33d200fc53117a9002e00f800b14d215ec6bb400b80a6011c671812d13fa002c25f83f719ed01660088b6480a701fc531805900a6331202cc07f14c6031402c8cd280ff01fc0854059821a2d72029c05900a6062203fc101006a01fc634410199ae03146698cbd020227d466d8cdd16ba07ec5e641018136098463440c582023352060c0c104760ec40f5854d018a153a085c10b19b1043600883510bfe18741568bcc821711e466a4101840e0404085826319b5042e65e847b18d2011c662847919b20e842f78139179a0edc128410784ce0afa082c1cd0d99040623c8cd881b300d406ac07118cd02be004801b13ed02a623682d70e7901ee57080d515c62bb407480d501b2265c05784b115c22b7c0548aeb00f62b9a06cc06d01b102a657280a915c204042a1807f0131040606a8ae3146e002c1978aec8153054c0048ae9027a267c054800d155102a60a9800915d206740b782110862008457f8ab50c922c3c0c38b1d01522be206cc54301310356576804701aa02e456e8abb15462b842ce80c681ab05e4057c0af15c9034e0048237013205dc10540c380ba04b4182805d01a2030c16986108187017400480c3029611ec6b640d182920172061c009029d02ce615809388f230a2031cbcb025a011c5e78bcd07be26fc0068b22806b018c049812f02c200a4023801d059e00d4014409380c6024c0b080470622052c08084b8815f11e457440a799b212bc67b409380e60982048c47d08f633aa039c07308fa11ec6648cef17a233ac298840319bd02366c8857e80c7058403180c302c2018c046814504c102360b08063092a11ec0b08063199211ec0b0806319d211ec0b0806319aa0584031847b011a07f422085d70122082c10b8b60812308ec5e8408d82c211f42018219030a2f5203dcaed08522b8a039c47b19d101760048140806b05641d085ef05da382c083841b04d5009625d84bd0a45002601a8009004a2db402e81c700fe024a02ec0a700e600d40128b7b16da002403f80b300b901ce01a802516da2dec0048073170e05540828b8c80bb2e1c0aa8b8c804b0174012800900fe00d40b98209060101760538035001201745bf807b17222e642c58b2a80f7100c5cc405d806a002402e807b16fa290404889ab035e2e1203dc05d004a00d4004809100f605540888105015e095c5d1407b8012290c145832d00f60abc5cb407b81a22e4a012c009007a0234069803516d600945b78b7308522de2012c009074211c459282ed13520edc184807b0d9e032c255802504d1023601a8b77011a034e01a800901a6014c5b540d3806a034c5bb8b71147e0cb400480d516de0ebc2f38b7281ab100c5b940d38012014c01a800916e62dc451f832d16d6034609d8552807b00f40294035806a0024068803d88a60c3401e84c9062d034601a80a78012014e023803d062217c41d1810b06060f2c1b18ddc806b00d402980a701a233ec6988239060103460298035014e034421d830081a300d40538d0f006a014c2388bdd04422812053c053011b002403fc07f09f20b2c0538453011a160a053c2b5048d023607e82b280ff06a406a821d02e2069c27e4035814e023401a8053038e07cc0048453044619c43c48051038e064c30581a7062602d412e86ad04ca04ac195822700c20ad403f81e309f2110a03fc0090f12114c1118313038e01443388193016a099411381d106da034403f800d0ce2062c25040a7811a00d4029800908a6088c3c480bf0b0609c410881c7016608342eb8d850c36) (q (ReplayFast.packedGroup 6 0xaa012c0050715008e00280ea803f00141c4401d800a0e3200dc199016d004e23e847b0016003c66f4007803a004c0038cd0802f0534225401399ce2f6400b801314d611c45b486811401004e00d801318e9006e078804a802703c450083b1002616bc2cb4007883e014c0028007008e339c00d848d07bd0076007802c802f33bc23d8c74800f2da40968a01008e339c006800700d230ba003c34f013200140968a01001a361c03d803f065633cc0468052800b00940148053000a00940148017001602cc0228133000d00160128029002e002c003805d000a0ec401385a901b500160128029002e002c00281810065005e00281810052009400e800706ee017400b8023009206a4077806b16b6039c00f824b03fa0414667401f80ba039c006800706ee06a405d800503020094148810f075201e4136841900fa1114118824509be0ac42c781150ade162400f82e480d7001c02e8017008a00a401283b1004e1dcc0294049809201aa00bc049000a0604014802501aa0114002818100520094003805d0352005c4f980530a6227ea022c0490052009463a80450097026c5004045804a00a4025805d000e00140c08cd10762009c2d4800b003a0ddc0608319008a33e2025c02500522da2024c03500530074003802900ba012c1438005030208dc037830f002a085c23d81d90bae062c0c684730092284a037c00900d700140c081d6809700a4003805d003a08dc004804b076201ac04a82f51b8e17ec20585930baa037407180e10416083c15282550982058c14080ed11361372025c00503020024053402986120174176838f00d600140c0801d046e00240148b7b190e0c3c00a82170bae171c2398a0f09de0122014c005030200a4025406b803a0174003866f0c2a18746b884ad01a5012e175832b05da0e3c003805d001200741158b85040a19242c5816716a100a60028181003a017411b80090052153400a80988053007410b81d6803b00a4025801d0aed012e32f8028808b08c4087401d8052011423d805d000e0ec4504801d1a4100a60148098808b00140c0802901f600a404c8597063e00142f08045084211ec19b85e10656165c02e800707620c7c09a8d090ac62bd2014c05d000e00940048005030232ec6608479001606a45ac80170d0227c2012c111000d00760138772800f007400380090052003c02d401d803a001e0038005005200d4052806a800f00a407c806f005200d4023802503ae01ac0258011001e002c047800f00a601d40038a010d1627ea025c07500a6012c500812313f502ce23c89f8804b01bc014800f0016011c10d802500b9023e23c8a6680eb003c05c80b2804b0094291406f805200d403580cb011d001e05c80070492114c3c480c5045101ae023806b00de3322035c047000a10c40eb4029805201ac03a80e481e732240048cc680eb01d400e857b198d039605d807516be00241ab406b81ee00a6014806b01760e6c1ab4029803a01ac03a8b5f005200ba035c07500122d7c002843100d6337a03bc03f065600e2035cce100a60cf428f854900ed0076004801d02ba00240f6401d8052039400e800f00ba08dc0ec818d0316085c00a81610416175c239804900d500760078047059e003c0b0801d01210396014800f0c6900a607980e50051043e2bd819e8053058401484e081cb017411b81d9031a062c10b80150416175c23d847314420126002831f0b2e039402440f788f615ec699409d81162d8a038c0150791018e00481bb038e29841968dbd0946087a02ec05d0a1203dc031803500e2001404e843100a62f3c591804b0cfa26fa07bc05d00c6002405d800f023201c202ec0f7017201745fc8113021e002423d8364822702e403a405d80c6001402e811300e200242188052822704fc02ec05d1806018c02e8bfd067a001400383f70852013c6008ab1022600245e8819703be0aac0a8812500bd044e5958be101720bc403881130232085c2c684f91b9227141d4818d09d608c46cd405d80c6017404e800902390276002803517a610c4038405d80c6001402e809d009e11ec0388431001201ea04ec09d0239017609581df02522f6423d805c8253018c214847b08f201c4004800b17ae04a411184488257018c003847b08f201c4092809d025310a400480050862002c5eb81a9052a074c4df81af14950276004800508622f62031c005013a00240314125838a105a04ec09d000a060424140638862018a090c00f0015047623d807082272f4400e8be882230ddc03a410f975602e45e740cd97be011c5ed40cb800a0296218801c80b7016c1dd40878012021c23e83ba810f00240438b5280ef0034532847113ed01d623f8028806301d403b80a5023a00c431780cc80d305fc0294037801600ce23c8cc8804b11e4664802508fa11e41ca8393071e12c400680010ade17ac22c80e70046035417682ef05ca0c2431880cb006e00cc1da818b00d205bc0d982e30dc9033e06783ec821b0b7c162410b9a0e1974144410180223324197805280df003c03740f9801e002c06dc47916c1033e00680111309031e23c8ce880db01b42f080430656005404640b78f2a1222047ccb7001f0e84023800f011e17dc2a2838705de02e401a81d70272031c20e408f8bde003c1d08047016e023c22d845f0bee00d40eb8139066e) (ReplayFast.packedGroup 6 0x10012026400180050016003c074847b001a001c007827702ae2e22007c0050036002a002c0050006001c0bf817b001e000c003800d000a11ec0648b88801f0034003827700060fec000800501fe0a8403381f1096a156c2ac864307a61044334846102c6143408180f50941001600a80048007000c000800700120044005812d0146003c00b80190082139c6a640118006000400484cd0002002404c8003000e001400a855b0bae04c46b286251a99001e003800d801a11ec00880130016346c6908d090a622f82008c0031a25001e000800700260034004804d002200042f480048023002c008801d00ae00a40028217002a055c1388021138e272c2b489c0803b001400a8ab3156e15a4557401188f6001400a83510b022fca003c00d0022000c000800d000e0024002804d002a085c02b864308f609c431f80211441004e0038003020d001e0098007000200240fa40138026001c00e800b001a007c0118025002a2e32012cbf70002020c583402388f62c540278d6c804300042ad85b5031a06f416c8168803f003400380010012015401481470c8a072a00ec0010012026400381450951004e0038003000200241f48ca6800f001c00980198006000400484cc8027001c006801300060e6a009c0030002003411c8007042e0b4c23d820b0ba635c40098b0b1b56356a009c00300aa00a4510400780020024003801302ca0262009c0710019001e0008013001a001400e800b08f6342400c8007031a02845f1842917c90076009800d0aee03a400dc0c3000100661d783d107ad004e00980010012010c09b81d6802702ac0004011800614ca007c00300162fc408b80cc8017003423d8d2d001e0044099801100020024007800b000a34fc0368b0080230044006847b00020014509818d03b208dc5f4401185720032007c003000205cc0d080f2801700b433140078006001c02a8029140d001e00380550052002428189e2800f001c02a800b001e00a4506400f80aa10a40148a0a8017015401480090c322782003c023001218ec4f64003800e000c006800b001e00743194007800e0032001c00d002a000a006c00100120262005c00b001e1492005c0010012003c33f4007808e003c167400580020024042847b1712000c0008009010a0e6c0008009010a11ec5b880010012021423d8005173a00040048085000a0514003814908522dfa002c005000f0004004862b01090016002800700160fdc19e800d06120bcc0f385fb065636d46e8400d87ee00343048db50aea0dfa006c33d06b20c82005c003000200241cd8084800f0004004808508f62dfc00080090296016a002c0d10001000e007808700030004009800b003e0014009800b003e071400081970006017c0ee80068017004c000808100060f8400940038002004c0cb85390006002c006805f03ba184a006c42b0025002e07e8096800700340008013032e14e400f81c500be002c00181b1038e00640108011033a05bc0c18231017a0adc024802700361324012402782de084401385c5074a0bbc195802b0aaa1534303879b064a042a015c10d0516103432e859507620942013c1cd0076047c226816f004a132427f8060804b1cf411f8488803f002c0018013000205b40be81b88037007c24080248017002c009401180660002006c0010026065c0ce879f015a0dc416e40078efa184c1218006801710c40004007800a0674093823f01520802002c01b0f2a08fc39e400180620004005800d007e04e419580070ce2001402980d70c1236d40588e08801b004400680ce802300140298351005e18341c782ef0656035c003400d8022001a000c00700220034002800100a6273c04589fa8023001400080530046013c03d400d80220034002800100a6027459a4011800a037c0294005804e00ac002801114ca01dc01a401180222d7a01ac027184e001465f805308a6001c108809f03ed00ae0138cbf005600c600082f101b100ae013805300ca337c613807714ca0cb40138065184e0004029802b066201ea015c02700ee00f4532400b804e00ac03f800a8057002c01580930002014c04580c68057002c06d802b001600441c8802f80a607a41fb80068057002c047809100020bc406a82c1008900060008013806a0262002c027002600ba000c037025a00dc2768001004e00ac0188b5f019e001403d4031806e00045b1402b80a613b401381c70ce20c3405a80070d5a0cac07480388003014c00080e9000d001602984af000d0006013800114ca00440298ce109da01ec1a883410c1a146c66f4001804e33840298051038e0014015800d00f600045e7856f011a0cac01840379992332c2be80071992009c6638b5b00a600dc0e38a6100220cba01bc04b1846015c0298027198e001c1fb8b5b006e174c2eb841308e636142bc807b005227cc1728bca806f00dc0b8822304221e2c65d8053004e331c00383f716b604041068a6104e2160c05f807b011211c44f9404b804e331c0038cc916b6014c02c856d00c632ec2eb81db02e1009e0138120803b0cf42b3801d06b9009e02380730136009c1c78479198227e45b0821b0a462f4200ec3a907de0072002c005015d0126002811a808b00144204033800a0422016c0050ca900ae0028d82805300146bc4027800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20737 : (runProg 6 (evenMask 217) (s20737,get4 s20737 0) p20737).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h74 h75 h85 h89 h98 h116 h117 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u116 Z2628 116)
  have u119 := (R u117 (R u113 (R u85 Z2720 85) 113) 117)
  have u125 := (R u117 (R u113 (R u85 Z2725 85) 113) 117)
  have u101 := (R u117 (R u113 (R u85 Z2726 85) 113) 117)
  have good : Claims4 f s20737 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5830,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1242 96),(R Z6817 u125 125),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2334,(R (R Z7390 u75 75) u118 118),Z2334,Z2334⟩,Z3656⟩,⟨⟨Z310,(R Z6138 u101 101),Z310,Z310⟩,⟨(R u32 Z1520 32),(R Z7005 u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u116 Z2672 116),(R Z7519 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z4733⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6387 u119 119),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7144 u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z3101,(R (R Z7701 u89 89) u119 119),Z3101,Z3101⟩,Z5071⟩,⟨⟨Z979,(R Z6715 u75 75),Z979,Z979⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7261 u74 74) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3394,Z5453⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5954,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1348,(R Z6864 u118 118),Z1348,Z1348⟩,⟨(R u112 Z2385 112),(R Z7410 u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3719⟩,⟨⟨Z351,(R Z6198 u74 74),Z351,Z351⟩,⟨(R u96 Z1561 96),(R Z7039 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2797,(R Z7547 u118 118),Z2797,Z2797⟩,Z4871⟩,⟨⟨Z688,(R Z6500 u89 89),Z688,Z688⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7174 u74 74) u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R Z3207 u125 125),(R (R (R Z7726 u89 89) u118 118) u125 125),(R Z3207 u125 125),(R Z3207 u125 125)⟩,Z5157⟩,⟨⟨(R u116 Z1024 116),(R (R Z6748 u74 74) u75 75),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u98 Z2170 98),(R (R Z7287 u74 74) u119 119),(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z3439,Z5583⟩⟩,⟨⟨⟨Z187,(R Z6012 u118 118),Z187,Z187⟩,⟨Z1395,(R Z6908 u74 74),Z1395,Z1395⟩,⟨(R u112 Z2432 112),Z7458,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3830⟩,⟨⟨Z473,(R Z6258 u75 75),Z473,Z473⟩,⟨(R u32 Z1629 32),Z7075,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u50 Z2966 50),(R (R Z7583 u89 89) u118 118),(R u50 Z2966 50),(R u50 Z2966 50)⟩,Z4931⟩,⟨⟨Z746,(R Z6584 u118 118),Z746,Z746⟩,⟨Z1993,(R Z7200 u74 74),Z1993,Z1993⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7795 u125 125),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5236⟩,⟨⟨Z1121,(R (R Z6771 u75 75) u101 101),Z1121,Z1121⟩,⟨Z2227,(R (R Z7315 u75 75) u118 118),Z2227,Z2227⟩,Z3506,Z5685⟩⟩,⟨⟨⟨Z267,Z6076,Z267,Z267⟩,⟨(R u96 Z1444 96),Z6962,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2475 112),Z7486,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3867⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6298,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1656 96),(R Z7099 u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z3031,(R Z7614 u119 119),Z3031,Z3031⟩,Z5042⟩,⟨⟨Z883,(R Z6637 u119 119),Z883,Z883⟩,⟨(R u48 Z2050 48),(R (R Z7222 u74 74) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3328,(R Z7827 u119 119),Z3328,Z3328⟩,Z5284⟩,⟨⟨(R u85 Z1188 85),Z6797,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2269 112),(R (R (R Z7348 u75 75) u89 89) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3589,Z5743⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z5837,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1255,(R (R Z6834 u89 89) u118 118),Z1255,Z1255⟩,⟨(R (R Z2347 u101 101) u125 125),(R (R (R Z7394 u75 75) u119 119) u125 125),(R (R Z2347 u101 101) u125 125),(R (R Z2347 u101 101) u125 125)⟩,Z3666⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z6152 u118 118),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1532 32),(R (R Z7011 u101 101) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7532,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z4746⟩,⟨⟨Z650,Z6414,Z650,Z650⟩,⟨Z1818,(R (R Z7151 u101 101) u125 125),Z1818,Z1818⟩,⟨Z3121,(R (R (R Z7707 u89 89) u101 101) u118 118),Z3121,Z3121⟩,Z5097⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z6722,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R (R Z7267 u74 74) u101 101) u118 118),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3412,Z5501⟩⟩,⟨⟨⟨Z157,(R Z5964 u74 74),Z157,Z157⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z6875 u118 118),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2389 112),(R Z7418 u118 118),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3760⟩,⟨⟨Z374,(R (R Z6214 u74 74) u118 118),Z374,Z374⟩,⟨(R u32 Z1577 32),(R Z7050 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2840,(R Z7551 u125 125),Z2840,Z2840⟩,Z4882⟩,⟨⟨Z705,(R (R Z6516 u89 89) u118 118),Z705,Z705⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R Z7181 u74 74) u75 75),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z3222,(R (R Z7731 u89 89) u125 125),Z3222,Z3222⟩,Z5178⟩,⟨⟨(R u116 Z1030 116),(R (R Z6753 u74 74) u89 89),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2189,(R Z7293 u75 75),Z2189,Z2189⟩,Z3452,Z5624⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z6026 u125 125),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6915 u74 74),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2436 112),(R (R Z7463 u101 101) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3852⟩,⟨⟨Z478,(R Z6266 u75 75),Z478,Z478⟩,⟨(R u96 Z1644 96),(R Z7081 u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2988,(R Z7600 u118 118),Z2988,Z2988⟩,Z4971⟩,⟨⟨(R Z773 u75 75),Z6592,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z2024 u101 101) u119 119),(R Z7206 u74 74),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7800 u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5258⟩,⟨⟨(R u85 Z1129 85),(R Z6777 u75 75),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2237 u75 75),(R (R Z7319 u75 75) u125 125),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3528,Z5696⟩⟩,⟨⟨⟨Z282,(R Z6102 u74 74),Z282,Z282⟩,⟨(R u96 Z1451 96),Z6968,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2479 112),(R Z7493 u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3871⟩,⟨⟨Z588,(R Z6336 u119 119),Z588,Z588⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z7104,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7623 u118 118) u119 119),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,Z5056⟩,⟨⟨(R Z904 u17 17),(R Z6652 u125 125),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u112 Z2065 112),(R (R Z7226 u74 74) u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3337,(R (R (R Z7845 u118 118) u119 119) u125 125),Z3337,Z3337⟩,Z5298⟩,⟨⟨(R u32 Z1209 32),(R Z6802 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2280 112),(R (R Z7365 u75 75) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3614,Z5749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,Z6849,Z1307,Z1307⟩,⟨(R u48 Z2359 48),(R Z7400 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3675⟩,⟨⟨Z336,(R Z6168 u125 125),Z336,Z336⟩,⟨(R u96 Z1547 96),Z7019,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u50 Z2745 50),Z7537,(R u50 Z2745 50),(R u50 Z2745 50)⟩,Z4773⟩,⟨⟨Z665,(R Z6430 u118 118),Z665,Z665⟩,⟨(R u116 (R u98 Z1847 98) 116),(R (R Z7163 u118 118) u119 119),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7711 u89 89) u101 101) u125 125),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5138⟩,⟨⟨Z997,Z6729,Z997,Z997⟩,⟨Z2146,(R (R Z7273 u74 74) u118 118),Z2146,Z2146⟩,Z3424,Z5537⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5978,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1360,(R (R Z6880 u119 119) u125 125),Z1360,Z1360⟩,⟨(R u48 Z2404 48),(R Z7435 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3764⟩,⟨⟨Z383,(R Z6224 u74 74),Z383,Z383⟩,⟨(R u96 Z1599 96),(R (R Z7063 u75 75) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2946,(R Z7561 u119 119),Z2946,Z2946⟩,Z4906⟩,⟨⟨Z724,(R Z6528 u89 89),Z724,Z724⟩,⟨(R Z1950 u34 34),(R (R (R Z7187 u74 74) u75 75) u125 125),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z3228,(R Z7774 u101 101),Z3228,Z3228⟩,Z5186⟩,⟨⟨(R u117 (R u85 Z1072 85) 117),(R (R Z6759 u74 74) u118 118),(R u117 (R u85 Z1072 85) 117),(R u117 (R u85 Z1072 85) 117)⟩,⟨Z2204,(R (R Z7302 u75 75) u118 118),Z2204,Z2204⟩,Z3467,Z5652⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),(R Z6038 u75 75),(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u32 Z1419 32),(R Z6925 u75 75),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2458 48),(R Z7469 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3858⟩,⟨⟨(R Z483 u9 9),(R (R Z6278 u75 75) u119 119),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1648 96),Z7088,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7604 u125 125),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z5003⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6602 u101 101),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z2028 u119 119),(R (R Z7211 u74 74) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3319,(R (R Z7809 u101 101) u118 118),Z3319,Z3319⟩,Z5262⟩,⟨⟨Z1148,(R Z6782 u89 89),Z1148,Z1148⟩,⟨(R Z2241 u75 75),(R (R Z7327 u75 75) u118 118),(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3553,Z5704⟩⟩,⟨⟨⟨(R Z294 u66 66),Z6110,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1466,(R Z6985 u89 89),Z1466,Z1466⟩,⟨(R u112 Z2483 112),Z7498,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3875⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z6366,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1765,(R (R Z7120 u89 89) u101 101),Z1765,Z1765⟩,⟨(R Z3073 u52 52),(R Z7627 u119 119),(R Z3073 u52 52),(R Z3073 u52 52)⟩,Z5062⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6686 u118 118) u125 125),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2073 112),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3352,Z5306⟩,⟨⟨(R u32 Z1218 32),(R Z6807 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2303,(R (R Z7370 u75 75) u101 101),Z2303,Z2303⟩,Z3618,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5870,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1316,(R Z6856 u101 101),Z1316,Z1316⟩,⟨(R u48 Z2364 48),(R Z7406 u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3703⟩,⟨⟨Z347,(R Z6178 u74 74),Z347,Z347⟩,⟨(R u96 Z1557 96),(R (R Z7030 u118 118) u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u50 Z2751 50),(R (R Z7542 u101 101) u119 119),(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z4848⟩,⟨⟨Z669,Z6444,Z669,Z669⟩,⟨(R u116 Z1854 116),(R Z7167 u119 119),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z3176,(R (R Z7717 u89 89) u125 125),Z3176,Z3176⟩,Z5145⟩,⟨⟨Z1017,(R Z6737 u89 89),Z1017,Z1017⟩,⟨(R u98 Z2164 98),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3433,Z5561⟩⟩,⟨⟨⟨Z173,Z5996,Z173,Z173⟩,⟨Z1375,(R (R Z6901 u74 74) u75 75),Z1375,Z1375⟩,⟨(R u48 Z2411 48),(R Z7453 u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3825⟩,⟨⟨(R u65 Z450 65),(R Z6240 u75 75),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1605 96),Z7068,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2962,(R Z7566 u125 125),Z2962,Z2962⟩,Z4916⟩,⟨⟨Z738,(R Z6572 u101 101),Z738,Z738⟩,⟨Z1977,(R Z7193 u74 74),Z1977,Z1977⟩,⟨(R Z3260 u125 125),(R (R Z7787 u118 118) u119 119),(R Z3260 u125 125),(R Z3260 u125 125)⟩,Z5203⟩,⟨⟨(R u85 (R Z1089 u81 81) 85),(R (R Z6763 u74 74) u125 125),(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z2212,(R (R Z7309 u75 75) u89 89),Z2212,Z2212⟩,Z3500,Z5681⟩⟩,⟨⟨⟨Z247,Z6050,Z247,Z247⟩,⟨(R u32 Z1430 32),(R Z6941 u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2471 48),(R Z7480 u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3862⟩,⟨⟨Z522,(R Z6286 u75 75),Z522,Z522⟩,⟨(R u96 Z1652 96),Z7093,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z3009,(R Z7609 u101 101),Z3009,Z3009⟩,Z5027⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6622 u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2044 48),(R (R Z7216 u74 74) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3323,(R (R Z7817 u101 101) u125 125),Z3323,Z3323⟩,Z5266⟩,⟨⟨(R u85 Z1177 85),Z6791,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2255 48),(R (R Z7331 u75 75) u125 125),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3561,Z5727⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6126 u89 89),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1490 u21 21),(R (R Z6991 u89 89) u125 125),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7514 u89 89) u101 101),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3880⟩,⟨⟨Z621,Z6374,Z621,Z621⟩,⟨Z1796,(R Z7125 u89 89),Z1796,Z1796⟩,⟨(R u116 Z3080 116),(R Z7632 u125 125),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z5067⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6700 u119 119) u125 125),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2084,(R (R (R Z7247 u74 74) u89 89) u125 125),Z2084,Z2084⟩,Z3384,Z5362⟩,⟨⟨(R u96 Z1232 96),(R Z6813 u118 118),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2313,(R (R Z7378 u75 75) u118 118),Z2313,Z2313⟩,Z3645,Z5825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1244 96),(R Z6830 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2342 u101 101) u125 125),(R (R (R Z7391 u75 75) u118 118) u125 125),(R (R Z2342 u101 101) u125 125),(R (R Z2342 u101 101) u125 125)⟩,Z3660⟩,⟨⟨Z320,(R Z6140 u101 101),Z320,Z320⟩,⟨(R u32 Z1522 32),Z7006,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u116 Z2673 116),(R Z7520 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z4736⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6388 u119 119),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7147 u101 101) u118 118),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z3108,(R Z7702 u89 89),Z3108,Z3108⟩,Z5072⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6717,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2110,(R Z7262 u74 74),Z2110,Z2110⟩,Z3395,Z5459⟩⟩,⟨⟨⟨Z141,Z5956,Z141,Z141⟩,⟨Z1351,(R Z6865 u119 119),Z1351,Z1351⟩,⟨(R u112 Z2386 112),Z7414,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3756⟩,⟨⟨Z352,(R Z6200 u74 74),Z352,Z352⟩,⟨(R u32 Z1573 32),(R Z7040 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2807,(R Z7548 u119 119),Z2807,Z2807⟩,Z4874⟩,⟨⟨Z694,(R (R Z6502 u89 89) u101 101),Z694,Z694⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7175 u74 74) u75 75),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z3208 u118 118) u125 125),(R (R Z7727 u89 89) u119 119),(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩,Z5160⟩,⟨⟨(R u116 Z1025 116),(R Z6749 u74 74),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u98 Z2176 98),(R (R Z7288 u74 74) u119 119),(R u98 Z2176 98),(R u98 Z2176 98)⟩,Z3445,Z5586⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z6016 u119 119),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1404,(R Z6910 u74 74),Z1404,Z1404⟩,⟨(R u112 Z2433 112),Z7459,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3831⟩,⟨⟨Z474,(R Z6260 u75 75),Z474,Z474⟩,⟨(R u32 Z1633 32),(R Z7077 u118 118),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2969 u57 57),(R Z7585 u89 89),(R Z2969 u57 57),(R Z2969 u57 57)⟩,Z4932⟩,⟨⟨Z747,(R Z6586 u119 119),Z747,Z747⟩,⟨Z1996,(R (R Z7201 u74 74) u125 125),Z1996,Z1996⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7796 u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5242⟩,⟨⟨(R u85 Z1122 85),(R Z6772 u75 75),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2229,(R (R Z7316 u75 75) u119 119),Z2229,Z2229⟩,Z3510,Z5692⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6084 u118 118),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1445 96),(R Z6963 u101 101),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2476 112),(R Z7488 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3868⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6314,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1657 96),Z7100,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z3032,Z7615,Z3032,Z3032⟩,Z5050⟩,⟨⟨(R u50 Z898 50),(R Z6639 u119 119),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u112 Z2058 112),(R (R Z7223 u74 74) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3331,(R Z7828 u119 119),Z3331,Z3331⟩,Z5287⟩,⟨⟨Z1191,(R Z6798 u101 101),Z1191,Z1191⟩,⟨(R u112 Z2273 112),(R (R (R Z7349 u75 75) u89 89) u119 119),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3595,Z5744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6835 u89 89) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2349 48),(R Z7395 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3668⟩,⟨⟨Z331,(R Z6156 u119 119),Z331,Z331⟩,⟨(R u32 Z1534 32),(R Z7013 u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7534 u118 118),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z4751⟩,⟨⟨Z651,Z6416,Z651,Z651⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z7153 u118 118),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R (R Z7708 u89 89) u101 101) u119 119),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z5116⟩,⟨⟨Z989,Z6724,Z989,Z989⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7269 u74 74) u101 101),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3417,Z5505⟩⟩,⟨⟨⟨Z158,(R Z5966 u75 75),Z158,Z158⟩,⟨(R (R Z1357 u74 74) u89 89),(R Z6876 u118 118),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u112 Z2390 112),Z7420,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3761⟩,⟨⟨Z377,(R (R Z6216 u74 74) u118 118),Z377,Z377⟩,⟨(R u32 Z1578 32),(R Z7054 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2865 u52 52),(R (R Z7557 u118 118) u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4900⟩,⟨⟨Z706,(R (R Z6520 u89 89) u119 119),Z706,Z706⟩,⟨Z1924,(R (R (R Z7183 u74 74) u75 75) u118 118),Z1924,Z1924⟩,⟨Z3224,(R (R Z7732 u89 89) u125 125),Z3224,Z3224⟩,Z5183⟩,⟨⟨(R u116 Z1031 116),(R Z6755 u74 74),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2191,(R Z7294 u75 75),Z2191,Z2191⟩,Z3454,Z5630⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6030,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1410 u75 75) u89 89),(R Z6919 u75 75),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2437 112),(R (R Z7464 u101 101) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3854⟩,⟨⟨Z479,(R Z6268 u75 75),Z479,Z479⟩,⟨(R u96 Z1645 96),(R Z7084 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7601 u119 119),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4994⟩,⟨⟨Z774,Z6596,Z774,Z774⟩,⟨(R Z2025 u101 101),(R (R Z7207 u74 74) u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7801 u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5259⟩,⟨⟨Z1133,(R (R Z6778 u75 75) u125 125),Z1133,Z1133⟩,⟨(R Z2238 u75 75),(R Z7323 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3533,Z5697⟩⟩,⟨⟨⟨Z287,(R Z6104 u74 74),Z287,Z287⟩,⟨(R u96 Z1452 96),(R Z6970 u125 125),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2480 112),Z7494,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3872⟩,⟨⟨Z590,(R Z6346 u125 125),Z590,Z590⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7105,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7624 u118 118),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,Z5058⟩,⟨⟨Z920,(R (R Z6674 u118 118) u119 119),Z920,Z920⟩,⟨(R u112 Z2067 112),(R (R Z7239 u74 74) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3339,(R (R Z7847 u118 118) u125 125),Z3339,Z3339⟩,Z5303⟩,⟨⟨(R u32 Z1210 32),Z6803,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2281 112),(R Z7367 u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3615,Z5785⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5862,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1309,(R Z6851 u118 118),Z1309,Z1309⟩,⟨(R u48 Z2360 48),Z7402,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3677⟩,⟨⟨Z343,(R (R Z6170 u74 74) u75 75),Z343,Z343⟩,⟨(R u96 Z1548 96),Z7020,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2748,(R Z7538 u125 125),Z2748,Z2748⟩,Z4779⟩,⟨⟨Z666,(R Z6436 u119 119),Z666,Z666⟩,⟨(R u98 Z1848 98),(R Z7164 u118 118),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z3158,(R (R Z7713 u89 89) u118 118),Z3158,Z3158⟩,Z5139⟩,⟨⟨(R Z1014 u52 52),(R Z6731 u74 74),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z2152,(R (R Z7274 u74 74) u119 119),Z2152,Z2152⟩,Z3427,Z5540⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z5986 u89 89),(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1362,(R Z6882 u125 125),Z1362,Z1362⟩,⟨(R u48 Z2405 48),(R (R Z7436 u89 89) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3820⟩,⟨⟨Z403,(R (R Z6230 u74 74) u125 125),Z403,Z403⟩,⟨(R u96 Z1602 96),(R (R Z7064 u75 75) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u50 Z2957 50),(R (R Z7563 u119 119) u125 125),(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4910⟩,⟨⟨Z735,(R (R Z6530 u89 89) u125 125),Z735,Z735⟩,⟨(R u98 Z1963 98),(R Z7188 u74 74),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3234,(R Z7777 u118 118),Z3234,Z3234⟩,Z5189⟩,⟨⟨(R u117 (R u85 Z1077 85) 117),(R (R Z6760 u74 74) u119 119),(R u117 (R u85 Z1077 85) 117),(R u117 (R u85 Z1077 85) 117)⟩,⟨Z2205,(R Z7304 u75 75),Z2205,Z2205⟩,Z3488,Z5658⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z6040 u75 75),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1424 32),(R (R Z6927 u75 75) u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2461 48),(R Z7470 u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3859⟩,⟨⟨(R Z484 u9 9),(R (R Z6280 u75 75) u119 119),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1649 96),(R Z7090 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2999,(R Z7605 u101 101),Z2999,Z2999⟩,Z5007⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6614 u101 101) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z7212 u74 74),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨Z3320,(R (R Z7810 u101 101) u118 118),Z3320,Z3320⟩,Z5263⟩,⟨⟨Z1166,Z6784,Z1166,Z1166⟩,⟨(R u48 Z2243 48),(R (R Z7328 u75 75) u119 119),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3555,Z5706⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6114,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1473,(R (R Z6987 u89 89) u118 118),Z1473,Z1473⟩,⟨(R u112 Z2484 112),Z7499,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3877⟩,⟨⟨(R Z616 u75 75),Z6368,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7121 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z3075,(R (R Z7629 u119 119) u125 125),Z3075,Z3075⟩,Z5063⟩,⟨⟨Z936,(R (R Z6688 u118 118) u125 125),Z936,Z936⟩,⟨(R u112 Z2074 112),(R (R (R Z7244 u74 74) u89 89) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3373,Z5309⟩,⟨⟨(R u32 Z1219 32),Z6809,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2306,(R (R (R Z7372 u75 75) u101 101) u118 118),Z2306,Z2306⟩,Z3619,Z5815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5871,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1317,(R (R Z6858 u101 101) u118 118),Z1317,Z1317⟩,⟨(R u112 Z2375 112),(R Z7407 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3704⟩,⟨⟨Z348,(R Z6179 u74 74),Z348,Z348⟩,⟨(R u96 Z1558 96),(R Z7031 u119 119),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2754,(R Z7543 u101 101),Z2754,Z2754⟩,Z4850⟩,⟨⟨Z670,(R Z6446 u125 125),Z670,Z670⟩,⟨(R u116 (R u98 Z1856 98) 116),(R (R Z7169 u119 119) u125 125),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z3181,(R (R (R Z7723 u89 89) u118 118) u119 119),Z3181,Z3181⟩,Z5146⟩,⟨⟨Z1018,Z6741,Z1018,Z1018⟩,⟨Z2165,(R (R Z7284 u74 74) u118 118),Z2165,Z2165⟩,Z3434,Z5563⟩⟩,⟨⟨⟨Z174,(R Z5998 u101 101),Z174,Z174⟩,⟨Z1376,(R Z6903 u74 74),Z1376,Z1376⟩,⟨(R u112 Z2428 112),Z7454,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3826⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),(R Z6242 u75 75),(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨(R u96 Z1607 96),Z7069,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u50 Z2963 50),(R Z7579 u89 89),(R u50 Z2963 50),(R u50 Z2963 50)⟩,Z4924⟩,⟨⟨Z739,Z6574,Z739,Z739⟩,⟨Z1978,(R (R Z7194 u74 74) u101 101),Z1978,Z1978⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7788 u118 118),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩,Z5211⟩,⟨⟨Z1095,(R Z6764 u75 75),Z1095,Z1095⟩,⟨Z2217,(R Z7311 u75 75),Z2217,Z2217⟩,Z3501,Z5682⟩⟩,⟨⟨⟨Z261,(R Z6058 u89 89),Z261,Z261⟩,⟨(R u32 Z1431 32),(R Z6948 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2472 112),(R Z7481 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3863⟩,⟨⟨Z531,(R Z6288 u75 75),Z531,Z531⟩,⟨(R u96 Z1653 96),(R Z7094 u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z3018,(R Z7610 u101 101),Z3018,Z3018⟩,Z5028⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6624 u101 101),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2045 48),(R Z7218 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3325,(R (R Z7823 u118 118) u119 119),Z3325,Z3325⟩,Z5267⟩,⟨⟨Z1180,(R Z6792 u125 125),Z1180,Z1180⟩,⟨(R u48 Z2259 48),(R (R Z7344 u75 75) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3564,Z5730⟩⟩,⟨⟨⟨Z300,(R Z6128 u89 89),Z300,Z300⟩,⟨(R u85 Z1500 85),(R Z7001 u101 101),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7515 u89 89),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3881⟩,⟨⟨Z622,Z6375,Z622,Z622⟩,⟨Z1798,(R (R Z7127 u89 89) u125 125),Z1798,Z1798⟩,⟨(R u116 Z3086 116),(R (R Z7697 u89 89) u101 101),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z5068⟩,⟨⟨Z967,(R Z6708 u125 125),Z967,Z967⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z7257 u74 74) u101 101),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3385,Z5368⟩,⟨⟨(R u96 Z1236 96),(R Z6814 u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2314,(R Z7380 u75 75),Z2314,Z2314⟩,Z3647,Z5826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z5834,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1245 96),(R (R Z6831 u89 89) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2345 u101 101) u125 125),(R (R Z7392 u75 75) u119 119),(R (R Z2345 u101 101) u125 125),(R (R Z2345 u101 101) u125 125)⟩,Z3663⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z6142,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1523 32),Z7007,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u116 Z2674 116),(R (R Z7521 u89 89) u125 125),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z4742⟩,⟨⟨Z645,(R Z6406 u89 89),Z645,Z645⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7148 u101 101) u119 119),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z3109,(R (R Z7704 u89 89) u125 125),Z3109,Z3109⟩,Z5077⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z6718,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z2113,(R (R Z7264 u74 74) u125 125),Z2113,Z2113⟩,Z3397,Z5473⟩⟩,⟨⟨⟨Z155,Z5960,Z155,Z155⟩,⟨(R (R Z1354 u74 74) u89 89),Z6866,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2387 112),(R Z7415 u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3758⟩,⟨⟨Z353,(R (R Z6202 u74 74) u101 101),Z353,Z353⟩,⟨(R u32 Z1575 32),(R (R Z7045 u74 74) u101 101),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7549,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z4875⟩,⟨⟨Z695,(R Z6506 u89 89),Z695,Z695⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7177 u74 74) u75 75) u89 89),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R Z3210 u118 118),(R (R Z7728 u89 89) u119 119),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5163⟩,⟨⟨Z1027,(R Z6750 u74 74),Z1027,Z1027⟩,⟨(R u98 Z2179 98),(R Z7290 u74 74),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3446,Z5597⟩⟩,⟨⟨⟨(R Z189 u66 66),Z6020,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z6912 u74 74) u118 118),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u112 Z2434 112),(R Z7460 u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3832⟩,⟨⟨Z475,(R (R Z6262 u75 75) u101 101),Z475,Z475⟩,⟨(R u32 Z1642 32),(R Z7078 u119 119),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2984,(R Z7597 u101 101),Z2984,Z2984⟩,Z4957⟩,⟨⟨Z748,(R Z6588 u119 119),Z748,Z748⟩,⟨Z2010,(R Z7202 u74 74),Z2010,Z2010⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7798 u101 101) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5250⟩,⟨⟨(R u85 Z1126 85),(R (R Z6774 u75 75) u118 118),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2232,(R Z7317 u75 75),Z2232,Z2232⟩,Z3512,Z5693⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z6098 u125 125),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1446 96),Z6964,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2477 112),(R Z7490 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3869⟩,⟨⟨Z565,(R Z6318 u101 101),Z565,Z565⟩,⟨(R u96 Z1658 96),(R Z7102 u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z3035,Z7616,Z3035,Z3035⟩,Z5052⟩,⟨⟨(R u50 Z899 50),(R Z6640 u119 119),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u112 Z2061 112),(R Z7224 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3333,(R (R Z7829 u119 119) u125 125),Z3333,Z3333⟩,Z5291⟩,⟨⟨(R Z1199 u119 119),Z6799,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2274 112),(R (R (R Z7352 u75 75) u89 89) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3596,Z5745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5852,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6838 u89 89) u125 125),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2351 48),(R (R Z7396 u75 75) u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3670⟩,⟨⟨Z332,Z6164,Z332,Z332⟩,⟨(R u32 Z1535 32),(R Z7017 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7535 u119 119),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z4757⟩,⟨⟨Z652,(R Z6418 u101 101),Z652,Z652⟩,⟨(R u98 Z1845 98),(R Z7154 u119 119),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7709 u89 89) u101 101),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z5122⟩,⟨⟨Z992,(R Z6726 u118 118),Z992,Z992⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z7270 u74 74) u101 101),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3418,Z5508⟩⟩,⟨⟨⟨Z159,Z5970,Z159,Z159⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z6877 u118 118) u125 125),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u48 Z2402 48),Z7421,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3762⟩,⟨⟨Z379,(R (R Z6218 u74 74) u119 119),Z379,Z379⟩,⟨(R u32 Z1580 32),(R (R Z7057 u75 75) u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2866 u52 52),(R Z7559 u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4903⟩,⟨⟨(R Z720 u74 74),(R Z6524 u89 89),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1934,(R (R Z7185 u74 74) u75 75),Z1934,Z1934⟩,⟨Z3225,(R (R Z7771 u101 101) u118 118),Z3225,Z3225⟩,Z5184⟩,⟨⟨Z1036,(R (R Z6756 u74 74) u101 101),Z1036,Z1036⟩,⟨Z2200,(R (R Z7299 u75 75) u101 101),Z2200,Z2200⟩,Z3460,Z5638⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6034 u74 74),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1411 u75 75),(R (R Z6921 u75 75) u89 89),(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2453,(R Z7465 u101 101),Z2453,Z2453⟩,Z3855⟩,⟨⟨(R Z480 u9 9),(R (R Z6274 u75 75) u118 118),(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1646 96),Z7086,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7602,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4996⟩,⟨⟨(R Z775 u75 75),(R Z6598 u125 125),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z2026 u101 101) u119 119),(R Z7208 u74 74),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7802 u101 101) u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5260⟩,⟨⟨Z1138,Z6779,Z1138,Z1138⟩,⟨(R Z2239 u75 75),(R (R Z7324 u75 75) u101 101),(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3536,Z5699⟩⟩,⟨⟨⟨Z289,(R Z6106 u75 75),Z289,Z289⟩,⟨(R u96 Z1456 96),(R Z6983 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2481 112),(R Z7496 u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3873⟩,⟨⟨Z591,Z6350,Z591,Z591⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R Z7106 u125 125),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7625 u118 118),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,Z5060⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z6676 u118 118) u119 119),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2070 112),(R (R (R Z7240 u74 74) u89 89) u101 101),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3341,(R (R Z7848 u118 118) u125 125),Z3341,Z3341⟩,Z5304⟩,⟨⟨(R u32 Z1215 32),Z6804,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2285 112),(R Z7368 u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3616,Z5788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5865,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1312,Z6853,Z1312,Z1312⟩,⟨(R u48 Z2361 48),(R Z7403 u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3699⟩,⟨⟨Z344,(R (R Z6172 u74 74) u75 75),Z344,Z344⟩,⟨(R u96 Z1549 96),(R (R Z7027 u118 118) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2749,(R Z7539 u101 101),Z2749,Z2749⟩,Z4818⟩,⟨⟨Z667,Z6440,Z667,Z667⟩,⟨(R u116 Z1850 116),(R Z7165 u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z3163,(R (R Z7714 u89 89) u119 119),Z3163,Z3163⟩,Z5143⟩,⟨⟨(R Z1015 u52 52),Z6734,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z2155,(R Z7275 u74 74),Z2155,Z2155⟩,Z3428,Z5541⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z5988 u89 89),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1371,(R Z6883 u125 125),Z1371,Z1371⟩,⟨(R u48 Z2407 48),(R (R Z7439 u89 89) u118 118),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3821⟩,⟨⟨Z404,(R Z6234 u75 75),Z404,Z404⟩,⟨(R u96 Z1603 96),(R Z7065 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2958,Z7564,Z2958,Z2958⟩,Z4912⟩,⟨⟨Z736,(R (R Z6532 u89 89) u125 125),Z736,Z736⟩,⟨(R u98 Z1968 98),(R Z7189 u74 74),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z3256,Z7780,Z3256,Z3256⟩,Z5192⟩,⟨⟨(R u85 Z1082 85),(R Z6761 u74 74),(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z2207,(R Z7305 u75 75),Z2207,Z2207⟩,Z3495,Z5661⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z6042,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u32 Z1425 32),(R Z6929 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2466 48),Z7472,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3860⟩,⟨⟨Z518,(R Z6282 u75 75),Z518,Z518⟩,⟨(R u96 Z1650 96),(R Z7091 u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z3005,(R (R Z7607 u101 101) u118 118),Z3005,Z3005⟩,Z5016⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6616 u101 101) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2032 48),(R Z7213 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3321,(R (R (R Z7811 u101 101) u118 118) u125 125),Z3321,Z3321⟩,Z5264⟩,⟨⟨Z1167,(R Z6785 u101 101),Z1167,Z1167⟩,⟨(R u48 Z2249 48),(R Z7329 u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3559,Z5707⟩⟩,⟨⟨⟨(R Z296 u66 66),Z6118,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1479,(R (R Z6988 u89 89) u119 119),Z1479,Z1479⟩,⟨(R u112 Z2485 112),(R Z7500 u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3878⟩,⟨⟨(R Z617 u74 74),(R Z6370 u101 101),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z7123 u89 89) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R Z3077 u52 52),Z7630,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z5064⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6692 u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2076 112),(R (R Z7245 u74 74) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3375,Z5312⟩,⟨⟨(R u32 Z1221 32),(R Z6810 u101 101),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2309,(R (R Z7374 u75 75) u101 101),Z2309,Z2309⟩,Z3620,Z5816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5872,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1327,(R Z6860 u101 101),Z1327,Z1327⟩,⟨(R u112 Z2376 112),Z7408,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3706⟩,⟨⟨Z349,(R Z6182 u74 74),Z349,Z349⟩,⟨(R u96 Z1559 96),(R Z7032 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2795,(R Z7544 u101 101),Z2795,Z2795⟩,Z4854⟩,⟨⟨Z671,(R Z6448 u125 125),Z671,Z671⟩,⟨(R u116 (R u98 Z1858 98) 116),Z7170,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨Z3182,(R (R Z7724 u89 89) u118 118),Z3182,Z3182⟩,Z5147⟩,⟨⟨(R u116 Z1019 116),(R Z6744 u119 119),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u98 Z2167 98),(R (R Z7285 u74 74) u118 118),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3436,Z5565⟩⟩,⟨⟨⟨Z177,Z6002,Z177,Z177⟩,⟨Z1380,(R Z6904 u74 74),Z1380,Z1380⟩,⟨(R u112 Z2429 112),(R Z7456 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3827⟩,⟨⟨Z471,(R Z6244 u75 75),Z471,Z471⟩,⟨(R u96 Z1608 96),Z7073,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u50 Z2964 50),(R (R Z7580 u89 89) u101 101),(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4926⟩,⟨⟨Z740,Z6576,Z740,Z740⟩,⟨Z1989,(R (R Z7197 u74 74) u118 118),Z1989,Z1989⟩,⟨Z3264,(R (R Z7790 u118 118) u125 125),Z3264,Z3264⟩,Z5217⟩,⟨⟨Z1114,(R Z6765 u75 75),Z1114,Z1114⟩,⟨Z2218,(R (R Z7312 u75 75) u101 101),Z2218,Z2218⟩,Z3503,Z5683⟩⟩,⟨⟨⟨Z262,(R Z6070 u101 101),Z262,Z262⟩,⟨(R u32 Z1432 32),Z6950,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2473 112),(R (R Z7482 u118 118) u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3864⟩,⟨⟨(R (R Z533 u3 3) u9 9),(R (R Z6290 u75 75) u125 125),(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1654 96),(R Z7096 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7611 u101 101) u125 125),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z5030⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6628 u101 101) u125 125),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2047 48),(R (R Z7219 u74 74) u101 101),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3326,(R Z7824 u118 118),Z3326,Z3326⟩,Z5272⟩,⟨⟨(R u85 Z1185 85),Z6793,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u48 Z2260 48),(R (R (R Z7345 u75 75) u89 89) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3566,Z5731⟩⟩,⟨⟨⟨Z308,Z6134,Z308,Z308⟩,⟨(R u85 Z1506 85),Z7002,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7517 u89 89) u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3885⟩,⟨⟨Z628,(R Z6384 u118 118),Z628,Z628⟩,⟨Z1800,(R Z7140 u118 118),Z1800,Z1800⟩,⟨(R u116 Z3087 116),(R Z7698 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z5069⟩,⟨⟨Z968,(R Z6710 u125 125),Z968,Z968⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7258 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3392,Z5414⟩,⟨⟨(R u96 Z1238 96),Z6815,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2315,(R (R (R Z7388 u75 75) u118 118) u119 119),Z2315,Z2315⟩,Z3649,Z5827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5836,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1247 96),(R Z6832 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z2346 u101 101) u125 125),(R (R Z7393 u75 75) u119 119),(R (R Z2346 u101 101) u125 125),(R (R Z2346 u101 101) u125 125)⟩,Z3665⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z6150 u118 118),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1531 32),(R Z7008 u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7531 u101 101),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z4745⟩,⟨⟨Z647,(R Z6408 u89 89),Z647,Z647⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7150 u101 101),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z3115,(R (R Z7705 u89 89) u101 101),Z3115,Z3115⟩,Z5083⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R Z6720 u89 89),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z7265 u74 74) u101 101),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3399,Z5480⟩⟩,⟨⟨⟨Z156,(R Z5962 u74 74),Z156,Z156⟩,⟨(R Z1355 u89 89),Z6867,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2388 112),Z7416,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3759⟩,⟨⟨Z354,(R Z6206 u74 74),Z354,Z354⟩,⟨(R u32 Z1576 32),(R (R Z7048 u74 74) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7550,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z4878⟩,⟨⟨Z697,(R (R Z6514 u89 89) u118 118),Z697,Z697⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z7179 u74 74) u75 75),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z3211,(R (R (R Z7729 u89 89) u119 119) u125 125),Z3211,Z3211⟩,Z5164⟩,⟨⟨(R u116 Z1028 116),(R Z6751 u74 74),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R Z2185 u74 74),(R (R Z7291 u74 74) u125 125),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3451,Z5603⟩⟩,⟨⟨⟨(R Z190 u66 66),Z6022,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R Z1408 u89 89),(R Z6914 u74 74),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2435 112),(R Z7461 u101 101),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3849⟩,⟨⟨Z476,(R (R Z6264 u75 75) u101 101),Z476,Z476⟩,⟨(R u96 Z1643 96),Z7080,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2985,Z7598,Z2985,Z2985⟩,Z4961⟩,⟨⟨Z749,Z6590,Z749,Z749⟩,⟨Z2021,(R (R Z7204 u74 74) u89 89),Z2021,Z2021⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7799 u101 101) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5253⟩,⟨⟨(R u85 Z1127 85),(R (R Z6775 u75 75) u119 119),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2236,(R Z7318 u75 75),Z2236,Z2236⟩,Z3514,Z5694⟩⟩,⟨⟨⟨Z281,(R Z6100 u125 125),Z281,Z281⟩,⟨(R u96 Z1450 96),(R Z6966 u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2478 112),Z7492,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3870⟩,⟨⟨Z567,(R Z6330 u118 118),Z567,Z567⟩,⟨(R u98 Z1749 98),(R Z7103 u119 119),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7617 u125 125),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,Z5053⟩,⟨⟨(R u50 Z903 50),Z6648,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u112 Z2064 112),(R Z7225 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3335,(R (R Z7843 u118 118) u119 119),Z3335,Z3335⟩,Z5293⟩,⟨⟨(R u32 Z1206 32),(R Z6801 u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2279 112),(R Z7363 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3613,Z5746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5857,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6848 u101 101),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2352 48),Z7398,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3672⟩,⟨⟨Z333,(R Z6166 u125 125),Z333,Z333⟩,⟨(R u96 Z1546 96),(R Z7018 u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7536,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,Z4763⟩,⟨⟨Z656,Z6422,Z656,Z656⟩,⟨(R u98 Z1846 98),Z7155,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7710 u89 89) u101 101),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5137⟩,⟨⟨Z995,Z6728,Z995,Z995⟩,⟨Z2136,(R (R (R Z7271 u74 74) u101 101) u125 125),Z2136,Z2136⟩,Z3422,Z5524⟩⟩,⟨⟨⟨Z161,Z5974,Z161,Z161⟩,⟨(R Z1359 u74 74),(R Z6879 u119 119),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2403 48),(R Z7422 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3763⟩,⟨⟨Z380,(R (R Z6220 u74 74) u119 119),Z380,Z380⟩,⟨(R u32 Z1582 32),(R (R Z7060 u75 75) u101 101),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R Z2890 u118 118) u119 119),(R (R Z7560 u118 118) u125 125),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,Z4904⟩,⟨⟨(R Z723 u74 74),(R Z6526 u89 89),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1946 u34 34),(R (R Z7186 u74 74) u75 75),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z3226,(R Z7773 u101 101),Z3226,Z3226⟩,Z5185⟩,⟨⟨(R u85 Z1070 85),(R Z6757 u74 74),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z2203,(R Z7300 u75 75),Z2203,Z2203⟩,Z3465,Z5649⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6036 u74 74),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z6923 u75 75),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u48 Z2457 48),(R Z7466 u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3856⟩,⟨⟨(R Z481 u9 9),(R (R Z6276 u75 75) u118 118),(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u96 Z1647 96),(R Z7087 u101 101),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2996 u114 114) u121 121),Z7603,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z5001⟩,⟨⟨Z777,(R Z6600 u125 125),Z777,Z777⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R Z7210 u74 74) u118 118),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨Z3317,(R (R (R Z7808 u101 101) u118 118) u119 119),Z3317,Z3317⟩,Z5261⟩,⟨⟨(R Z1147 u118 118),Z6780,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z2240 u75 75),(R Z7325 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3540,Z5700⟩⟩,⟨⟨⟨Z293,(R Z6108 u75 75),Z293,Z293⟩,⟨(R u96 Z1457 96),(R (R Z6984 u89 89) u101 101),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2482 112),(R Z7497 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3874⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R Z6358 u89 89),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7119 u89 89),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨Z3052,(R (R Z7626 u118 118) u125 125),Z3052,Z3052⟩,Z5061⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R Z6680 u118 118),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u112 Z2071 112),(R (R Z7241 u74 74) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3351,Z5305⟩,⟨⟨(R u32 Z1216 32),(R Z6805 u125 125),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2295,(R (R Z7369 u75 75) u125 125),Z2295,Z2295⟩,Z3617,Z5791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,Z6854,Z1315,Z1315⟩,⟨(R u48 Z2362 48),Z7404,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3701⟩,⟨⟨Z345,(R Z6174 u74 74),Z345,Z345⟩,⟨(R u96 Z1556 96),(R Z7029 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2750,(R (R Z7541 u101 101) u118 118),Z2750,Z2750⟩,Z4821⟩,⟨⟨Z668,Z6442,Z668,Z668⟩,⟨(R u116 Z1852 116),(R (R Z7166 u118 118) u125 125),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3175,(R Z7715 u89 89),Z3175,Z3175⟩,Z5144⟩,⟨⟨Z1016,Z6735,Z1016,Z1016⟩,⟨(R Z2162 u34 34),(R Z7276 u74 74),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3430,Z5551⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5994,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1374,Z6888,Z1374,Z1374⟩,⟨(R u48 Z2410 48),(R (R Z7443 u89 89) u125 125),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3823⟩,⟨⟨Z405,(R Z6238 u75 75),Z405,Z405⟩,⟨(R u96 Z1604 96),(R (R Z7067 u75 75) u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2959,(R Z7565 u125 125),Z2959,Z2959⟩,Z4915⟩,⟨⟨Z737,(R Z6570 u101 101),Z737,Z737⟩,⟨(R (R Z1974 u101 101) u118 118),(R (R Z7191 u74 74) u89 89),(R (R Z1974 u101 101) u118 118),(R (R Z1974 u101 101) u118 118)⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7781 u125 125),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩,Z5197⟩,⟨⟨(R u117 (R u85 Z1083 85) 117),(R Z6762 u74 74),(R u117 (R u85 Z1083 85) 117),(R u117 (R u85 Z1083 85) 117)⟩,⟨Z2209,(R Z7307 u75 75),Z2209,Z2209⟩,Z3498,Z5679⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z6046,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u32 Z1426 32),Z6937,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2467 48),(R (R Z7479 u118 118) u119 119),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3861⟩,⟨⟨Z519,(R Z6284 u75 75),Z519,Z519⟩,⟨(R u96 Z1651 96),Z7092,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z3006,(R (R Z7608 u101 101) u119 119),Z3006,Z3006⟩,Z5024⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6618 u101 101),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2039 48),(R (R Z7214 u74 74) u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3322,(R (R (R Z7814 u101 101) u119 119) u125 125),Z3322,Z3322⟩,Z5265⟩,⟨⟨(R Z1172 u21 21),Z6790,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2254 48),(R Z7330 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3560,Z5712⟩⟩,⟨⟨⟨(R Z298 u66 66),Z6120,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1485,(R Z6989 u89 89),Z1485,Z1485⟩,⟨(R u112 Z2487 112),(R Z7513 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3879⟩,⟨⟨Z618,Z6373,Z618,Z618⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7124 u89 89) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R Z3078 u52 52),(R Z7631 u125 125),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z5066⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6696 u119 119),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z2083,(R (R Z7246 u74 74) u89 89),Z2083,Z2083⟩,Z3380,Z5332⟩,⟨⟨(R u96 Z1229 96),Z6811,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2312,(R (R Z7375 u75 75) u101 101),Z2312,Z2312⟩,Z3644,Z5823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z5951 u125 125),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1333,(R Z6861 u101 101),Z1333,Z1333⟩,⟨(R u112 Z2378 112),Z7409,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3708⟩,⟨⟨Z350,(R (R Z6190 u74 74) u89 89),Z350,Z350⟩,⟨(R u96 Z1560 96),(R Z7035 u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2796,(R (R Z7545 u101 101) u125 125),Z2796,Z2796⟩,Z4868⟩,⟨⟨Z676,(R Z6498 u89 89),Z676,Z676⟩,⟨(R u116 (R u98 Z1860 98) 116),(R (R Z7173 u74 74) u75 75),(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z3184,(R (R Z7725 u89 89) u118 118),Z3184,Z3184⟩,Z5152⟩,⟨⟨(R u116 Z1022 116),Z6745,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2168,(R (R (R Z7286 u74 74) u118 118) u125 125),Z2168,Z2168⟩,Z3437,Z5576⟩⟩,⟨⟨⟨Z186,Z6004,Z186,Z186⟩,⟨Z1385,(R (R Z6906 u74 74) u89 89),Z1385,Z1385⟩,⟨(R u112 Z2430 112),(R Z7457 u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3829⟩,⟨⟨Z472,(R (R Z6252 u75 75) u89 89),Z472,Z472⟩,⟨(R u32 Z1628 32),(R Z7074 u101 101),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2965,(R Z7581 u89 89),Z2965,Z2965⟩,Z4929⟩,⟨⟨Z741,(R Z6582 u118 118),Z741,Z741⟩,⟨Z1990,(R Z7199 u74 74),Z1990,Z1990⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7793 u119 119) u125 125),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5230⟩,⟨⟨(R Z1116 u21 21),(R Z6766 u75 75),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2226,(R Z7313 u75 75),Z2226,Z2226⟩,Z3505,Z5684⟩⟩,⟨⟨⟨Z263,Z6074,Z263,Z263⟩,⟨(R u96 Z1440 96),(R Z6955 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2474 112),(R Z7483 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3866⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6294,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1655 96),Z7098,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7613 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z5031⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6634 u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2048 48),(R Z7220 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3327,(R Z7825 u118 118),Z3327,Z3327⟩,Z5277⟩,⟨⟨(R u85 Z1186 85),(R Z6795 u89 89),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2261 48),(R (R Z7346 u75 75) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3572,Z5733⟩⟩,⟨⟨⟨Z309,Z6136,Z309,Z309⟩,⟨(R (R Z1515 u89 89) u125 125),(R Z7004 u118 118),(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u116 Z2671 116),(R (R Z7518 u89 89) u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3886⟩,⟨⟨Z634,(R Z6385 u119 119),Z634,Z634⟩,⟨Z1809,Z7142,Z1809,Z1809⟩,⟨(R u116 Z3092 116),(R (R Z7700 u89 89) u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z5070⟩,⟨⟨Z970,(R Z6712 u125 125),Z970,Z970⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7260 u74 74) u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3393,Z5417⟩,⟨⟨(R u96 Z1241 96),Z6816,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2328,(R (R Z7389 u75 75) u118 118),Z2328,Z2328⟩,Z3651,Z5829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20737 ok20737)
