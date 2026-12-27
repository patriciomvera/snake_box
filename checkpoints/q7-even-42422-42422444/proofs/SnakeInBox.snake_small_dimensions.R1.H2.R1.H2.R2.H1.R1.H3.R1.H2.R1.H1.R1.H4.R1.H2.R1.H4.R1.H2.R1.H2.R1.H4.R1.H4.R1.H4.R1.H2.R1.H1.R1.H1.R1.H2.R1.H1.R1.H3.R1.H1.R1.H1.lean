import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s31014 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 12416622757) (lf 130855037943876) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 135256305746036) (lf 14027448521) (lf 14027448521)) (lf 61030076637231)) (node (node (lf 14228357272) (lf 918826688061136936) (lf 14228357272) (lf 14228357272)) (node (lf 105015911276699) (lf 7305649321597894688782) (lf 105015911276699) (lf 105015911276699)) (lf 135804653068499) (lf 1117028512710705334)) (node (node (lf 105014032031895) (lf 9150485859658302554128) (lf 105014032031895) (lf 105014032031895)) (node (lf 11953868501719538221060) (lf 9076680872263355498518) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9224371956933029609626) (lf 1148555360443547838)) (node (node (lf 103365905588388) (lf 90169483231246) (lf 103365905588388) (lf 103365905588388)) (node (lf 129207314800843) (lf 111061815083046) (lf 129207314800843) (lf 129207314800843)) (lf 15638257863) (lf 3309875))) (node (node (node (lf 1006739467) (lf 3309941) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 134154512400466) (lf 65424633159703) (lf 65424633159703)) (node (lf 119861130461395) (lf 9224443991430813040690) (lf 119861130461395) (lf 119861130461395)) (lf 1974385)) (node (node (lf 14429659287) (lf 918829986596020270) (lf 14429659287) (lf 14429659287)) (node (lf 12685107373) (lf 7305712371992677990414) (lf 12685107373) (lf 12685107373)) (lf 5973385289) (lf 2056315)) (node (node (lf 10773132748219717271556) (lf 6863008537417445982238) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 118211393167559) (lf 108861986488346) (lf 118211393167559) (lf 118211393167559)) (lf 16980353229) (lf 3514795)) (node (node (lf 1071961176731410598) (lf 107762206408726) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912724082829) (lf 8781559997477323096102) (lf 114912724082829) (lf 114912724082829)) (lf 132506789404873) (lf 3162439))) (node (node (node (lf 112160656195725) (lf 3416479) (lf 112160656195725) (lf 112160656195725)) (node (lf 9076653869361651925142) (lf 7453223273088327909388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368595) (lf 9224471022924181962820) (lf 14564368595) (lf 14564368595)) (lf 68727329169461)) (node (node (lf 50031738724379) (lf 927843783054745658) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 8781559984283183562766) (lf 4228243487) (lf 4228243487)) (lf 1794139) (lf 140204578791643)) (node (node (lf 100617059377319) (lf 9298113870836938735660) (lf 100617059377319) (lf 100617059377319)) (node (lf 12101532530700077023300) (lf 9224443978236673507354) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 17114587355) (lf 3408153)) (node (node (lf 11879686313) (lf 111061680865316) (lf 11879686313) (lf 11879686313)) (node (lf 52232104534031) (lf 111063828348996) (lf 52232104534031) (lf 52232104534031)) (lf 8855486620552901755048) (lf 3342667))) (node (node (node (lf 13892837519) (lf 927827290380328988) (lf 13892837519) (lf 13892837519)) (node (lf 12416622745) (lf 8781541968785162420236) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587159) (lf 8781695125257353756746) (lf 48934106587159) (lf 48934106587159)) (lf 2023543)) (node (node (lf 119859250970779) (lf 1144027563506122819) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564849) (lf 107762206408726) (lf 1564849) (lf 1564849)) (lf 138003542139083) (lf 139104597278908)) (node (node (lf 128105521160359) (lf 78074720927756) (lf 128105521160359) (lf 128105521160359)) (node (lf 43435877294091) (lf 9076599815166644076580) (lf 43435877294091) (lf 43435877294091)) (lf 122060556402896) (lf 3309861)) (node (node (lf 12483723443) (lf 1720402) (lf 12483723443) (lf 12483723443)) (node (lf 122609439694991) (lf 130855440597066) (lf 122609439694991) (lf 122609439694991)) (lf 8389484621) (lf 3391835)))) (node (node (node (node (lf 1161964990027087876) (lf 3244397) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 134702859460773) (lf 115462009143366) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948557) (lf 7453367409167124955186) (lf 16174948557) (lf 16174948557)) (lf 13503584176538449985582)) (node (node (lf 1237015) (lf 1144006672785104936) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 9002758783581515202574) (lf 855787295844221082) (lf 855787295844221082)) (lf 135804116164759) (lf 66528306077785)) (node (node (lf 855771350710796430) (lf 9297933718055750565916) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125908377215173) (lf 8560199059796312801302) (lf 125908377215173) (lf 125908377215173)) (lf 6241869901) (lf 3187075)) (node (node (lf 846773498580074636) (lf 107761669537806) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 128657491853515) (lf 134151559610406) (lf 128657491853515) (lf 128657491853515)) (lf 16040911015) (lf 3350935))) (node (node (node (lf 5033287691) (lf 3277175) (lf 5033287691) (lf 5033287691)) (node (lf 135802102669479) (lf 135255500439656) (lf 135802102669479) (lf 135802102669479)) (node (lf 14631485651) (lf 9002902928456405270596) (lf 14631485651) (lf 14631485651)) (lf 132507192074449)) (node (node (lf 14429905047) (lf 981880382318731310) (lf 14429905047) (lf 14429905047)) (node (lf 12685058205) (lf 9224173755661961019406) (lf 12685058205) (lf 12685058205)) (lf 8120901657) (lf 69827243499579)) (node (node (lf 125906229469349) (lf 7600896314765679738910) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 130852219371546) (lf 127008023109831) (lf 127008023109831)) (lf 6376087639) (lf 3178765)) (node (node (lf 1071961176664227982) (lf 135249997512726) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 9076743931454231822374) (lf 114912724033677) (lf 114912724033677)) (lf 136905372803301) (lf 3293511))) (node (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655849) (lf 107761535320076) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 9076707920249398837318) (lf 134704470319301) (lf 134704470319301)) (lf 1675407238955171892)) (node (node (lf 50031738707979) (lf 1144016568389754938) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325087) (lf 9002956941965119864846) (lf 12819325087) (lf 12819325087)) (lf 52232909905995) (lf 1144052860663316666)) (node (node (lf 1035927981531660455) (lf 7379535394676855488558) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128106595147973) (lf 7748380198661611896868) (lf 128106595147973) (lf 128106595147973)) (lf 14967038111) (lf 3195163)) (node (node (lf 16174686377) (lf 137449960325156) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465414) (lf 134153572876356) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1925227) (lf 3195219))) (node (node (node (lf 1225023082331250700) (lf 837756396606275614) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 16711622809) (lf 9076707888363561631756) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 9224444004624952574026) (lf 65426781003799) (lf 65426781003799)) (lf 1684415537923154006)) (node (node (lf 10537361549) (lf 1080983764853276739) (lf 10537361549) (lf 10537361549)) (node (lf 104466222612656) (lf 127553416003606) (lf 104466222612656) (lf 104466222612656)) (lf 138003676356819) (lf 14093884496544902398014)) (node (node (lf 1044931881915957412) (lf 91268860657676) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 58829979639883) (lf 7453376408669798318116) (lf 58829979639883) (lf 58829979639883)) (lf 1925349) (lf 3227943)) (node (node (lf 64325255864371) (lf 2015350) (lf 64325255864371) (lf 64325255864371)) (node (lf 131406606491791) (lf 127557442535506) (lf 131406606491791) (lf 131406606491791)) (lf 7583932461) (lf 3408225)))) (node (node (node (node (lf 1170973288927690757) (lf 3309935) (lf 1170973288927690757) (lf 1170973288927690757)) (node (lf 31339772796967) (lf 115462277578826) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948497) (lf 9224254840246463135794) (lf 16174948497) (lf 16174948497)) (lf 132507192058031)) (node (node (lf 1252030385236410391) (lf 927836086473351212) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1126003273486450842) (lf 108861181181966) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 135804116066455) (lf 136905775456473)) (node (node (lf 999903581552427150) (lf 7379472335485979164702) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 125358017413317) (lf 9076843001849941131286) (lf 125358017413317) (lf 125358017413317)) (lf 8389369933) (lf 3252619)) (node (node (lf 61026049777679) (lf 134149948997646) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448843) (lf 9224173768856100552742) (lf 5436448843) (lf 5436448843)) (lf 66528037642313) (lf 3506497))) (node (node (node (lf 24740152582149) (lf 3449251) (lf 24740152582149) (lf 24740152582149)) (node (lf 100617327796375) (lf 78074720927756) (lf 100617327796375) (lf 100617327796375)) (node (lf 51132995625029) (lf 8781560013969997512772) (lf 51132995625029) (lf 51132995625029)) (lf 132507124957360)) (node (node (lf 153937533927449) (lf 1144009971319988270) (lf 153937533927449) (lf 153937533927449)) (node (lf 16980091037) (lf 8781532962685419290638) (lf 16980091037) (lf 16980091037)) (lf 14564384921) (lf 13946306041455445753914)) (node (node (lf 125355869667493) (lf 9298275992726942973982) (lf 125355869667493) (lf 125355869667493)) (node (lf 1646665) (lf 7231925402294775332890) (lf 1646665) (lf 1646665)) (lf 6376054863) (lf 3293455)) (node (node (lf 7583703087) (lf 97866870046746) (lf 7583703087) (lf 7583703087)) (node (lf 990906280989720716) (lf 111062620389426) (lf 990906280989720716) (lf 990906280989720716)) (lf 136904835899561) (lf 3457353))) (node (node (node (lf 43432789794827) (lf 783705504496336912) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825541145) (lf 127552744914956) (lf 3825541145) (lf 3825541145)) (node (lf 14564368581) (lf 9224317901636362715206) (lf 14564368581) (lf 14564368581)) (lf 136905641074869)) (node (node (lf 10404369013426501148682) (lf 1117002666804314179) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325175) (lf 9076842997451894620174) (lf 17114325175) (lf 17114325175)) (lf 50033349713947) (lf 8389615733)) (node (node (lf 57727649128487) (lf 8043618184630142189620) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906181) (lf 111061680865316) (lf 128107668906181) (lf 128107668906181)) (lf 9371950412022486253726) (lf 3375389)) (node (node (lf 32439284441139) (lf 115459861659686) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858300559) (lf 115462009143366) (lf 114912858300559) (lf 114912858300559)) (lf 8255299691) (lf 3342675))) (node (node (node (lf 114358941237388) (lf 963857187447791646) (lf 114358941237388) (lf 114358941237388)) (node (lf 67624059232283) (lf 6124994650483552600078) (lf 67624059232283) (lf 67624059232283)) (node (lf 103367511432038939215052822) (lf 9003083080138081812562) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 140204444672215)) (node (node (lf 12684861581) (lf 1135039055815114819) (lf 12684861581) (lf 12684861581)) (node (lf 680003) (lf 137449020801046) (lf 680003) (lf 680003)) (lf 138003676356763) (lf 140204578889951)) (node (node (lf 3288703013) (lf 108861046964236) (lf 3288703013) (lf 3288703013)) (node (lf 99740291233317385855918146) (lf 8560199067492894195748) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 15638241477) (lf 3408169)) (node (node (lf 11363716799950966136868) (lf 111062620389426) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1712209) (lf 137453047332946) (lf 1712209) (lf 1712209)) (lf 1639371844128178220) (lf 3514795)))) (node (node (node (node (lf 1368215) (lf 3506545) (lf 1368215) (lf 1368215)) (node (lf 34638307680279) (lf 135253487173706) (lf 34638307680279) (lf 34638307680279)) (node (lf 1522263958689046594) (lf 9002902918560800620594) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 8855513644349823500462)) (node (node (lf 10671562903) (lf 1144008871808360492) (lf 10671562903) (lf 10671562903)) (node (lf 4094124077) (lf 130851414065166) (lf 4094124077) (lf 4094124077)) (lf 9076798002144061472918) (lf 1121531563521933528)) (node (node (lf 1351717) (lf 7379481342685233922078) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 6567788572444494970906) (lf 47834058006599) (lf 47834058006599)) (lf 14832853149) (lf 3326211)) (node (node (lf 131403519221903) (lf 90170020102166) (lf 131403519221903) (lf 131403519221903)) (node (lf 5167996941) (lf 8781541983078813581350) (lf 5167996941) (lf 5167996941)) (lf 1621361844068098120) (lf 3195205))) (node (node (node (lf 112710479126669) (lf 3244411) (lf 112710479126669) (lf 112710479126669)) (node (lf 135802505322647) (lf 7453160222693544607756) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544200349672429731908) (lf 8781596042767016542276) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 2007157)) (node (node (lf 118759605084310) (lf 927841584031490102) (lf 118759605084310) (lf 118759605084310)) (node (lf 4228341791) (lf 8560181040999756775438) (lf 4228341791) (lf 4228341791)) (lf 16711885001) (lf 140204713140443)) (node (node (lf 30239724216359) (lf 9150395803058917769260) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745223) (lf 7748515301152875118618) (lf 57730333745223) (lf 57730333745223)) (lf 6375989279) (lf 3277079)) (node (node (lf 11879702701) (lf 91270471270436) (lf 11879702701) (lf 11879702701)) (node (lf 44535523106831) (lf 134152364916786) (lf 44535523106831) (lf 44535523106831)) (lf 132506789159081) (lf 3195211))) (node (node (node (lf 10671497359) (lf 1080943082922860560) (lf 10671497359) (lf 10671497359)) (node (lf 12416639145) (lf 137448349712396) (lf 12416639145) (lf 12416639145)) (node (lf 16443482325) (lf 9224471024023693590598) (lf 16443482325) (lf 16443482325)) (lf 1135043461982748852)) (node (node (lf 120409073901723) (lf 981897974504865859) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371806279240076607646) (lf 90170020102166) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 104576584825608357357895706) (lf 139105000128732)) (node (node (lf 97318121824421) (lf 9298059835337991585850) (lf 97318121824421) (lf 97318121824421)) (node (lf 1044953874766045382) (lf 134151425392676) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 1827025) (lf 3178789)) (node (node (lf 102816619602099) (lf 1458226) (lf 102816619602099) (lf 102816619602099)) (node (lf 122609439695047) (lf 135253218738246) (lf 122609439695047) (lf 122609439695047)) (lf 16040943819) (lf 3424599))) (node (node (node (lf 12147990681) (lf 1144001175226966046) (lf 12147990681) (lf 12147990681)) (node (lf 11585104751533025091610) (lf 9224047654872394416142) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 119311441748119) (lf 9224480037820018114642) (lf 119311441748119) (lf 119311441748119)) (lf 140204310192311)) (node (node (lf 17044242358287) (lf 1144052852273938499) (lf 17044242358287) (lf 17044242358287)) (node (lf 46734143692805) (lf 7453367393773962166294) (lf 46734143692805) (lf 46734143692805)) (lf 138003407790235) (lf 140204578693311)) (node (node (lf 11068316686594672459788) (lf 135249326424076) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 99740291233317385788735498) (lf 9224443983734231646244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15369543845) (lf 3359023)) (node (node (lf 12685058227) (lf 137450899849266) (lf 12685058227) (lf 12685058227)) (node (lf 5436448841) (lf 137454523727976) (lf 5436448841) (lf 5436448841)) (lf 69826572574799) (lf 3228003))))) (node (node (node (node (node (lf 548869) (lf 3211625) (lf 548869) (lf 548869)) (node (lf 134702591025317) (lf 135253084520516) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948559) (lf 137455329034356) (lf 16174948559) (lf 16174948559)) (lf 69826438094895)) (node (node (lf 14228553880) (lf 1080956277062393896) (lf 14228553880) (lf 14228553880)) (node (lf 138001528610995) (lf 9224110705267177717774) (lf 138001528610995) (lf 138001528610995)) (lf 122609976631447) (lf 1144050110474928310)) (node (node (lf 122606218076311) (lf 9298275985030361579536) (lf 122606218076311) (lf 122606218076311)) (node (lf 11953868503918561476612) (lf 9224254824853300346902) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 9224362949183415074970) (lf 1148555359906676926)) (node (node (lf 96768634421388) (lf 91268994875406) (lf 96768634421388) (lf 96768634421388)) (node (lf 1053962173398221003) (lf 115459861659686) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 15638257831) (lf 3326259))) (node (node (node (lf 1812045835) (lf 3342709) (lf 1812045835) (lf 1812045835)) (node (lf 101717107957927) (lf 135254024044626) (lf 101717107957927) (lf 101717107957927)) (node (lf 119861130461395) (lf 7453376426261984362564) (lf 119861130461395) (lf 119861130461395)) (lf 7584211049)) (node (node (lf 12282224791) (lf 927837185984978990) (lf 12282224791) (lf 12282224791)) (node (lf 12685107357) (lf 7453286324582622838798) (lf 12685107357) (lf 12685107357)) (lf 5973385241) (lf 69827377979483)) (node (node (lf 10773132750418740527108) (lf 7379517371482252951582) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13893181639) (lf 111061009776666) (lf 13893181639) (lf 13893181639)) (lf 14832738461) (lf 3522821)) (node (node (lf 1071953480082833550) (lf 108861718052886) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121509793849541) (lf 9224281855247157641254) (lf 121509793849541) (lf 121509793849541)) (lf 136904835915977) (lf 3211591))) (node (node (node (lf 112161729937549) (lf 3359103) (lf 112161729937549) (lf 112161729937549)) (node (lf 9076626847213796245654) (lf 6567788564747913576460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330785989) (lf 7748542346939895201862) (lf 121510330785989) (lf 121510330785989)) (lf 1675407239156768852)) (node (node (lf 32437673615371) (lf 963872580610580538) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341855) (lf 9224281842053018107918) (lf 8523341855) (lf 8523341855)) (lf 67626206978131) (lf 140204578660539)) (node (node (lf 11745435815) (lf 9298276000423524368428) (lf 11745435815) (lf 11745435815)) (node (lf 12101532535098593321030) (lf 91270471270436) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 14967070879) (lf 3424537)) (node (node (lf 11879686289) (lf 115459727441956) (lf 11879686289) (lf 11879686289)) (node (lf 61028197556239) (lf 115461874925636) (lf 61028197556239) (lf 61028197556239)) (lf 9150634525732254580904) (lf 3440975))) (node (node (node (lf 13892968591) (lf 1144000075715338268) (lf 13892968591) (lf 13892968591)) (node (lf 16711622837) (lf 7748542315054057996300) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 9003056054142271029322) (lf 52232641470487) (lf 52232641470487)) (lf 69827109511255)) (node (node (lf 1286173) (lf 1117009263874179139) (lf 1286173) (lf 1286173)) (node (lf 1548473) (lf 108861718052886) (lf 1548473) (lf 1548473)) (lf 121510733373595) (lf 2089087)) (node (node (lf 128104984289445) (lf 82472767504396) (lf 128104984289445) (lf 128104984289445)) (node (lf 58829979623499) (lf 9224173767756588924964) (lf 58829979623499) (lf 58829979623499)) (lf 876611) (lf 3326245)) (node (node (lf 12483739827) (lf 1900648) (lf 12483739827) (lf 12483739827)) (node (lf 131405532717199) (lf 134153975529546) (lf 131405532717199) (lf 131405532717199)) (lf 8389484589) (lf 3490139)))) (node (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (node (lf 16443154597) (lf 127556637229126) (lf 16443154597) (lf 16443154597)) (node (lf 14027432081) (lf 8781532982476628590642) (lf 14027432081) (lf 14027432081)) (lf 140203907735787)) (node (node (lf 47830836387863) (lf 783720897659125804) (lf 47830836387863) (lf 47830836387863)) (node (lf 1126004373065261234) (lf 9076545759876487626766) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 135804653068487) (lf 13872496543863466033208)) (node (node (lf 999886538786652302) (lf 6862999529118679597084) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 125908377247941) (lf 9076707893861119770646) (lf 125908377247941) (lf 125908377247941)) (lf 8389369947) (lf 3195139)) (node (node (lf 1433647) (lf 111060204470286) (lf 1433647) (lf 1433647)) (node (lf 128657491869899) (lf 135251071254566) (lf 128657491869899) (lf 128657491869899)) (lf 16577781959) (lf 3375425))) (node (node (node (lf 5033385995) (lf 3309943) (lf 5033385995) (lf 5033385995)) (node (lf 105015642841255) (lf 137454523727976) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 9224263857341322543172) (lf 1744981) (lf 1744981)) (lf 132507192074417)) (node (node (lf 963870386419859607) (lf 1080959575597277230) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091061) (lf 7305793436785970806798) (lf 16980091061) (lf 16980091061)) (lf 14564384981) (lf 67627146502203)) (node (node (lf 125906229502117) (lf 9297996769550045495326) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430101703) (lf 134150754304026) (lf 14430101703) (lf 14430101703)) (lf 6376087631) (lf 3244301)) (node (node (lf 3288719405) (lf 137449020801046) (lf 3288719405) (lf 3288719405)) (node (lf 121509793800333) (lf 9003083055948826001446) (lf 121509793800333) (lf 121509793800333)) (lf 132506789388489) (lf 3342663))) (node (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 108861046964236) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 9224281872839343685702) (lf 14295916741) (lf 14295916741)) (lf 139104933028069)) (node (node (lf 10404224882845128286218) (lf 927851479636181059) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325179) (lf 9076743918260092289038) (lf 17114325179) (lf 17114325179)) (lf 52232909905947) (lf 1135045110511911098)) (node (node (lf 1384489) (lf 7896044228741662457902) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 97867541135396) (lf 128107132035271) (lf 128107132035271)) (lf 17114587343) (lf 3244315)) (node (node (lf 16174686353) (lf 1359910) (lf 16174686353) (lf 16174686353)) (node (lf 100948774286038799349235726) (lf 135253084520516) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 909419) (lf 3227987))) (node (node (node (lf 97316511015053) (lf 900806791725080606) (lf 97316511015053) (lf 97316511015053)) (node (lf 1531963) (lf 9224281840953506480140) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 8781695129655400267858) (lf 65426780905495) (lf 65426780905495)) (lf 1684415537923153974)) (node (node (lf 12684861595) (lf 1144034160575987779) (lf 12684861595) (lf 12684861595)) (node (lf 565315) (lf 130851950936086) (lf 565315) (lf 565315)) (lf 122610245066907) (lf 14093884496544365527102)) (node (node (lf 1044936279962468516) (lf 1146892) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 50033081278475) (lf 7748524313849688014884) (lf 50033081278475) (lf 50033081278475)) (lf 1925351) (lf 3260711)) (node (node (lf 33538661834789) (lf 2048122) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092566125297862) (lf 130855977467986) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8389238829) (lf 3440993)))) (node (node (node (node (lf 1237135) (lf 3342703) (lf 1237135) (lf 1237135)) (node (lf 31339772796951) (lf 127556905664586) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728595) (lf 7453376416366379712562) (lf 1728595) (lf 1728595)) (lf 140203907735759)) (node (node (lf 1252047977422454807) (lf 1080958476085649452) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1126004372998078618) (lf 111060204470286) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 9076798002144061571270) (lf 136905775456441)) (node (node (lf 303139) (lf 9150359766565317345310) (lf 303139) (lf 303139)) (node (lf 125358554284229) (lf 9076870023447705403414) (lf 125358554284229) (lf 125358554284229)) (lf 14832853205) (lf 3260675)) (node (node (lf 11142328850567662002214) (lf 135249460641806) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5167996997) (lf 7453367402570055188518) (lf 5167996997) (lf 5167996997)) (lf 66528037642281) (lf 3522881))) (node (node (node (lf 42334217707533) (lf 3506553) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968418983) (lf 7453124193896525578252) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045651) (lf 9002920942854914785348) (lf 64327672045651) (lf 64327672045651)) (lf 132507124760752)) (node (node (lf 12416393367) (lf 819754092724666420) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 9002893891570336563214) (lf 1564735) (lf 1564735)) (lf 14564368585) (lf 13946297033705294348346)) (node (node (lf 125356406538405) (lf 9297942731852075089960) (lf 125356406538405) (lf 125356406538405)) (node (lf 48933166964805) (lf 7305712378589747757082) (lf 48933166964805) (lf 48933166964805)) (lf 8523604055) (lf 3440913)) (node (node (lf 3288703017) (lf 107762474844186) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 115460666966066) (lf 1695823) (lf 1695823)) (lf 128108474212521) (lf 3490121))) (node (node (node (lf 43433863667727) (lf 927820693310562320) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 130851279847436) (lf 8120639529) (lf 8120639529)) (node (lf 16443449557) (lf 8781695123058330501190) (lf 16443449557) (lf 16443449557)) (lf 139104664330421)) (node (node (lf 102815008792731) (lf 1144024264971190339) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819226783) (lf 84672461881366) (lf 12819226783) (lf 12819226783)) (lf 67626072694811) (lf 8389615709)) (node (node (lf 57728185999399) (lf 9371783759039157452854) (lf 57728185999399) (lf 57728185999399)) (node (lf 972891882211819716) (lf 115459727441956) (lf 972891882211819716) (lf 972891882211819716)) (lf 1585318752055656528) (lf 3391773)) (node (node (lf 1378131176279400482) (lf 130853024677926) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 131405666967751) (lf 127556637229126) (lf 131405666967751) (lf 131405666967751)) (lf 7449960523) (lf 3391829))) (node (node (node (lf 936845489248256140) (lf 1080950779504255006) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 34638576115739) (lf 82472901722126) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038389123694614) (lf 9076870056433054236754) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905775440055)) (node (node (lf 14832345229) (lf 1144046255204073539) (lf 14832345229) (lf 14832345229)) (node (lf 1613893) (lf 7231925400095752077334) (lf 1613893) (lf 1613893)) (lf 138003407855819) (lf 140204578889919)) (node (node (lf 3288702989) (lf 111060070252556) (lf 3288702989) (lf 3288702989)) (node (lf 99739700883462732043010058) (lf 9002920925262728740900) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15638241445) (lf 3424553)) (node (node (lf 101716973740197) (lf 127555295051826) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465225) (lf 130857453863016) (lf 5436465225) (lf 5436465225)) (lf 1639378441197944876) (lf 3539297)))) (node (node (node (node (lf 1630359) (lf 3178869) (lf 1630359) (lf 1630359)) (node (lf 30239992635415) (lf 137452510462026) (lf 30239992635415) (lf 30239992635415)) (node (lf 1522266157712302146) (lf 9076689894855773044786) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 9372026984762365821102)) (node (node (lf 100615985504407) (lf 819750794189783086) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094009373) (lf 134149948997646) (lf 4094009373) (lf 4094009373)) (lf 1777753) (lf 1121531563521802424)) (node (node (lf 29139809902597) (lf 8855220868584682405918) (lf 29139809902597) (lf 29139809902597)) (node (lf 1468216364308684866) (lf 9076545766473557393434) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 14832804045) (lf 3350935)) (node (node (lf 131404458746023) (lf 91269531746326) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448837) (lf 9002902911963730853926) (lf 5436448837) (lf 5436448837)) (lf 1621361844068098088) (lf 3260741))) (node (node (node (lf 112711552868493) (lf 3277179) (lf 112711552868493) (lf 112711552868493)) (node (lf 135801968320663) (lf 7748308127873434304524) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262711230532) (lf 9002956971651933814852) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 68727597867093)) (node (node (lf 1269787) (lf 954863182198366262) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9002902898769591320590) (lf 8523341883) (lf 8523341883)) (lf 14564270233) (lf 139105067163867)) (node (node (lf 1324083581899038754) (lf 9297969755648862617644) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 57729796874309) (lf 8781532969282489057306) (lf 57729796874309) (lf 57729796874309)) (lf 8523603999) (lf 3293463)) (node (node (lf 11879702697) (lf 1343524) (lf 11879702697) (lf 11879702697)) (node (lf 52232104534087) (lf 135251876560946) (lf 52232104534087) (lf 52232104534087)) (lf 136904835670185) (lf 3244363))) (node (node (node (lf 11745239183) (lf 1143993478645571600) (lf 11745239183) (lf 11745239183)) (node (lf 12416639129) (lf 7305793435686459179020) (lf 12416639129) (lf 12416639129)) (node (lf 16443416773) (lf 8560235117180634153034) (lf 16443416773) (lf 16443416773)) (lf 1135043461982617780)) (node (node (lf 102265185861787) (lf 1080977167783411779) (lf 102265185861787) (lf 102265185861787)) (node (lf 1441185969646010416) (lf 91269531746326) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 121510733439179) (lf 139105000128700)) (node (node (lf 101716168335525) (lf 9150666042126304673878) (lf 101716168335525) (lf 101716168335525)) (node (lf 1044953874766045380) (lf 135250937036836) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 1810649) (lf 3195173)) (node (node (lf 102266796671155) (lf 1605700) (lf 102266796671155) (lf 102266796671155)) (node (lf 131405532717255) (lf 137452242026566) (lf 131405532717255) (lf 131405532717255)) (lf 16846250187) (lf 3490135))) (node (node (node (lf 14295670937) (lf 774711499381112872) (lf 14295670937) (lf 14295670937)) (node (lf 103916399648923) (lf 84671925010446) (lf 103916399648923) (lf 103916399648923)) (node (lf 135804250415303) (lf 9224444021117626990696) (lf 135804250415303) (lf 135804250415303)) (lf 1144050661371723990)) (node (node (lf 10551960982613777399822) (lf 9297843639466133225488) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412128261) (lf 7748515298953851863062) (lf 46734412128261) (lf 46734412128261)) (lf 9224371956933029675210) (lf 140204310388959)) (node (node (lf 97318390243469) (lf 137448349712396) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 97867675353126) (lf 120410416455883) (lf 120410416455883)) (lf 1099005867796758692) (lf 3195187)) (node (node (lf 12148170917) (lf 108864805060676) (lf 12148170917) (lf 12148170917)) (node (lf 7583965257) (lf 134156391448686) (lf 7583965257) (lf 7583965257)) (lf 62129856700463) (lf 3260771))))) (node (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 16443187381) (lf 137452107808836) (lf 16443187381) (lf 16443187381)) (node (lf 14027448465) (lf 137455463252086) (lf 14027448465) (lf 14027448465)) (lf 13503584177088541573198)) (node (node (lf 14228553884) (lf 1116985074618007587) (lf 14228553884) (lf 14228553884)) (node (lf 138001528610971) (lf 91268994875406) (lf 138001528610971) (lf 138001528610971)) (lf 135804116164807) (lf 2039929)) (node (node (lf 105014032031887) (lf 6641539521041959993372) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747322053) (lf 7748524306153106620438) (lf 117111747322053) (lf 117111747322053)) (lf 9224371956382669815962) (lf 1148553160883421374)) (node (node (lf 103365905588364) (lf 1163278) (lf 103365905588364) (lf 103365905588364)) (node (lf 119860593524939) (lf 127554489745446) (lf 119860593524939) (lf 119860593524939)) (lf 16577847527) (lf 3391797))) (node (node (node (lf 5033271307) (lf 3211639) (lf 5033271307) (lf 5033271307)) (node (lf 101717107957911) (lf 130857453863016) (lf 101717107957911) (lf 101717107957911)) (node (lf 14363033811) (lf 7748524331441874059332) (lf 14363033811) (lf 14363033811)) (lf 7584161873)) (node (node (lf 14429708439) (lf 954858784151855150) (lf 14429708439) (lf 14429708439)) (node (lf 16980091067) (lf 8560090969007209201678) (lf 16980091067) (lf 16980091067)) (lf 8120901705) (lf 68727732002875)) (node (node (lf 99517413531813) (lf 7527091324072197799966) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 115459056353306) (lf 127008023060679) (lf 127008023060679)) (lf 16980353181) (lf 3547567)) (node (node (lf 1071961176731410574) (lf 111060741341206) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 112713566560397) (lf 8781596026274342125606) (lf 112713566560397) (lf 112713566560397)) (lf 136904835915945) (lf 3227975))) (node (node (node (lf 112161730035853) (lf 3383707) (lf 112161730035853) (lf 112161730035853)) (node (lf 9076653869361651826838) (lf 7453232280287582666764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206611) (lf 8560199086184591867974) (lf 134705007206611) (lf 134705007206611)) (lf 1675407239156768820)) (node (node (lf 50029859659787) (lf 981886979388497978) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325111) (lf 8560235084195285319694) (lf 12819325111) (lf 12819325111)) (lf 51133398278171) (lf 1144052860663447770)) (node (node (lf 12282306727) (lf 6863008546213539004462) (lf 12282306727) (lf 12282306727)) (node (lf 114912455614661) (lf 7305658340891777351716) (lf 114912455614661) (lf 114912455614661)) (lf 14967038159) (lf 3490073)) (node (node (lf 16174686381) (lf 130852890460196) (lf 16174686381) (lf 16174686381)) (node (lf 52232104501263) (lf 127556503011396) (lf 52232104501263) (lf 52232104501263)) (lf 9150666052579047833768) (lf 3457359))) (node (node (node (lf 927837191354318991) (lf 783713201077731358) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416524441) (lf 8560199054298754662412) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 9076843030437243453514) (lf 65426781003847) (lf 65426781003847)) (lf 66528440148023)) (node (node (lf 10478164998020038606860) (lf 1144030862041055299) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548465) (lf 111060741341206) (lf 1548465) (lf 1548465)) (lf 138003542139035) (lf 69827243729007)) (node (node (lf 128105521160357) (lf 84671790792716) (lf 128105521160357) (lf 128105521160357)) (node (lf 50032947060747) (lf 7305793448880598712356) (lf 50032947060747) (lf 50032947060747)) (lf 194620672196642) (lf 3162407)) (node (node (lf 1482805) (lf 1949806) (lf 1482805) (lf 1482805)) (node (lf 131406606491847) (lf 135253487173706) (lf 131406606491847) (lf 131406606491847)) (lf 7181279277) (lf 3318163)))) (node (node (node (node (lf 4630618117) (lf 3244399) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424759972) (lf 130855172161606) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 9002893911361545863218) (lf 16174948553) (lf 16174948553)) (lf 132507192090831)) (node (node (lf 47832447000599) (lf 819749694678155308) (lf 47832447000599) (lf 47832447000599)) (node (lf 9224227824150620029082) (lf 97866064740366) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 122609976533143) (lf 13872496543862660726840)) (node (node (lf 999903581552459926) (lf 8043591149838238384156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276964864197) (lf 8781596017478249103382) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 6241820749) (lf 3219847)) (node (node (lf 26941189316623) (lf 127552879132686) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 137450094542886) (lf 1679437) (lf 1679437)) (lf 16577781927) (lf 3408193))) (node (node (node (lf 9814001127880497659915) (lf 3342711) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 105015642841239) (lf 137455329034356) (lf 105015642841239) (lf 105015642841239)) (node (lf 48933972369477) (lf 7748542345840383574084) (lf 48933972369477) (lf 48933972369477)) (lf 132507191877809)) (node (node (lf 1253401) (lf 1116988373153112110) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 7748515294555805351950) (lf 12684992669) (lf 12684992669)) (lf 14564384969) (lf 13946306041455445885018)) (node (node (lf 98967590600869) (lf 9150485867354883948574) (lf 98967590600869) (lf 98967590600869)) (node (lf 15503909063) (lf 135250265948186) (lf 15503909063) (lf 15503909063)) (lf 8523604059) (lf 3211535)) (node (node (lf 3288719401) (lf 91269800181786) (lf 3288719401) (lf 3288719401)) (node (lf 990906280989769924) (lf 107764085456946) (lf 990906280989769924) (lf 990906280989769924)) (lf 132506789388457) (lf 3408201))) (node (node (node (lf 43433863553039) (lf 711647910458277904) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639465) (lf 111060070252556) (lf 3825639465) (lf 3825639465)) (node (lf 16443416787) (lf 8560235114981610897478) (lf 16443416787) (lf 16443416787)) (lf 136905641205973)) (node (node (lf 10404368998033204142090) (lf 1080973869248479299) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819292335) (lf 9224317870850037137422) (lf 12819292335) (lf 12819292335)) (lf 52232909840411) (lf 1144052309766652090)) (node (node (lf 26940786663461) (lf 9371783754641110941742) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906183) (lf 107763145932836) (lf 128107668906183) (lf 128107668906183)) (lf 14966972575) (lf 3277083)) (node (node (lf 8855234388183685070992) (lf 97867675353126) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 114912858300615) (lf 137452107808836) (lf 114912858300615) (lf 114912858300615)) (lf 1007723) (lf 3277139))) (node (node (node (lf 114908697059469) (lf 927828389891956766) (lf 114908697059469) (lf 114908697059469)) (node (lf 33539064487963) (lf 8560235083095773691916) (lf 33539064487963) (lf 33539064487963)) (node (lf 103366625961301253300994070) (lf 9076843034835289964626) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1684412239320891446)) (node (node (lf 14832345243) (lf 1117024657037197347) (lf 14832345243) (lf 14832345243)) (node (lf 581699) (lf 134150485868566) (lf 581699) (lf 581699)) (lf 138003676356811) (lf 14093884494345342271550)) (node (node (lf 1044936280432255142) (lf 97865930522636) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 58829174300683) (lf 9224263839749136498724) (lf 58829174300683) (lf 58829174300683)) (lf 15705358564) (lf 3309863)) (node (node (lf 64325524299827) (lf 107764085456946) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191291231262545068174) (lf 134154512400466) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1639378441600843852) (lf 3473761)))) (node (node (node (node (lf 1368207) (lf 3375473) (lf 1368207) (lf 1368207)) (node (lf 31339772698647) (lf 130855440597066) (lf 31339772698647) (lf 31339772698647)) (node (lf 50033618231379) (lf 8560181060790966075442) (lf 50033618231379) (lf 50033618231379)) (lf 9372026984762366017742)) (node (node (lf 1252047979033067543) (lf 1116987273641484332) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1548349) (lf 115458251046926) (lf 1548349) (lf 1548349)) (lf 8191327264458147414166) (lf 136905641238745)) (node (node (lf 319523) (lf 6715398556030482104350) (lf 319523) (lf 319523)) (node (lf 125358554316997) (lf 90170288537626) (lf 125358554316997) (lf 125358554316997)) (lf 14832853197) (lf 3293443)) (node (node (lf 11142328850567662002190) (lf 137448483930126) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 42336231399437) (lf 9076680881059448520742) (lf 42336231399437) (lf 42336231399437)) (lf 62129453998121) (lf 3547567))) (node (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135801968418967) (lf 7748272099076415275020) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158341) (lf 9076707919149887209540) (lf 64327135158341) (lf 64327135158341)) (lf 1085498367650955440)) (node (node (lf 14563877015) (lf 1116991671687995444) (lf 14563877015) (lf 14563877015)) (node (lf 4228341815) (lf 9076680867865308987406) (lf 4228341815) (lf 4228341815)) (lf 16711885013) (lf 13946306040904549089338)) (node (node (lf 125356406571173) (lf 8043618178033072422952) (lf 125356406571173) (lf 125356406571173)) (node (lf 57729259987013) (lf 8781451904489196240922) (lf 57729259987013) (lf 57729259987013)) (lf 6376054815) (lf 3522833)) (node (node (lf 7583703081) (lf 111061009776666) (lf 7583703081) (lf 7583703081)) (node (lf 44535523139655) (lf 127555295051826) (lf 44535523139655) (lf 44535523139655)) (lf 136905372803273) (lf 3539273))) (node (node (node (lf 9961593097067841052682) (lf 954842291477438480) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8120639513) (lf 134149814779916) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 9003083073541012045894) (lf 134705007206597) (lf 134705007206597)) (lf 134705544077493)) (node (node (lf 120407194837147) (lf 954876376337989699) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325167) (lf 7305604289999667413014) (lf 17114325167) (lf 17114325167)) (lf 67626072629275) (lf 139105067245789)) (node (node (lf 10920940896786848227366) (lf 7600959380553625829434) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1044949476249747652) (lf 127554355527716) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1827037) (lf 3359007)) (node (node (lf 1378133375302656034) (lf 134151559610406) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 114912858267791) (lf 130855172161606) (lf 114912858267791) (lf 114912858267791)) (lf 8255266891) (lf 3473749))) (node (node (node (lf 114361021636750) (lf 1116979577060089886) (lf 114361021636750) (lf 114361021636750)) (node (lf 67624193450035) (lf 8559964868217642598414) (lf 67624193450035) (lf 67624193450035)) (node (lf 119311441748167) (lf 9224444009022999085138) (lf 119311441748167) (lf 119311441748167)) (lf 136905775308983)) (node (node (lf 990895282651873420) (lf 1135043453861691459) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 46734412161093) (lf 7305712376390724501526) (lf 46734412161093) (lf 46734412161093)) (lf 120410684874907) (lf 140204578824415)) (node (node (lf 3020201997) (lf 115458116829196) (lf 3020201997) (lf 3020201997)) (node (lf 99740291179273090748661770) (lf 9076707901557701165092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16443547845) (lf 3506473)) (node (node (lf 12416622771) (lf 130853829984306) (lf 12416622771) (lf 12416622771)) (node (lf 7583965263) (lf 134155988795496) (lf 7583965263) (lf 7583965263)) (lf 1957999) (lf 3162467)))) (node (node (node (node (lf 1630375) (lf 3228021) (lf 1630375) (lf 1630375)) (node (lf 65424633258023) (lf 127557442535506) (lf 65424633258023) (lf 65424633258023)) (node (lf 1522266157846519874) (lf 9224263847445717893170) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 9372026984762097385646)) (node (node (lf 118208171548823) (lf 837765192699297838) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 135249460641806) (lf 8389107741) (lf 8389107741)) (lf 5973401685) (lf 1121531562716496056)) (node (node (lf 10773132750418941878306) (lf 6862999530218191224862) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1468220762355195970) (lf 97866870046746) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 16980353237) (lf 3391749)) (node (node (lf 131404458745999) (lf 1228822) (lf 131404458745999) (lf 131404458745999)) (node (lf 5167947789) (lf 7748542329347709157414) (lf 5167947789) (lf 5167947789)) (lf 1621357445551554600) (lf 3293509))) (node (node (node (lf 112711552966797) (lf 3309947) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 84671790792716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311307530437) (lf 9076743947946906239044) (lf 119311307530437) (lf 119311307530437)) (lf 68727597867061)) (node (node (lf 32437673631771) (lf 1116992771199623222) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309039) (lf 7748542316153569624078) (lf 4228309039) (lf 4228309039)) (lf 16711884953) (lf 139105067163835)) (node (node (lf 1324087979945549858) (lf 7600896322462261133356) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 99135754527527676485877828) (lf 9002893898167406329882) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 14967070935) (lf 3326231)) (node (node (lf 11879702673) (lf 97867541135396) (lf 11879702673) (lf 11879702673)) (node (lf 61028197556295) (lf 137450899849266) (lf 61028197556295) (lf 61028197556295)) (lf 9150666052579048063176) (lf 3260747))) (node (node (node (lf 13892722831) (lf 783709902542848024) (lf 13892722831) (lf 13892722831)) (node (lf 16711622839) (lf 7453367388276404027404) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 9002956974950468698186) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1117027413064843444)) (node (node (lf 119857371906203) (lf 1117005965339246659) (lf 119857371906203) (lf 119857371906203)) (node (lf 1564861) (lf 7748380190965030502422) (lf 1564861) (lf 1564861)) (lf 138003542139091) (lf 1139548161054572732)) (node (node (lf 128104447402149) (lf 9298276023513268551766) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 137449960325156) (lf 1663051) (lf 1663051)) (lf 1810641) (lf 3227941)) (node (node (lf 102266796671155) (lf 1622086) (lf 102266796671155) (lf 102266796671155)) (node (lf 113813078204559) (lf 115462277578826) (lf 113813078204559) (lf 113813078204559)) (lf 137454927306954) (lf 3539287))) (node (node (node (lf 14295670941) (lf 783718698635870248) (lf 14295670941) (lf 14295670941)) (node (lf 138001394393267) (lf 6125057700878335901710) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441649815) (lf 9224480049914646020200) (lf 119311441649815) (lf 119311441649815)) (lf 1144050661371723958)) (node (node (lf 10551960982613777367054) (lf 6862900443329807499280) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953868503918762827842) (lf 8781532967083465801750) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 8191345281055680184474) (lf 140204310388927)) (node (node (lf 103915460010125) (lf 82472901722126) (lf 103915460010125) (lf 103915460010125)) (node (lf 129206509478091) (lf 107763280150566) (lf 129206509478091) (lf 129206509478091)) (lf 16040927463) (lf 3227955)) (node (node (lf 134702322573477) (lf 115461874925636) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965201) (lf 135255903092846) (lf 7583965201) (lf 7583965201)) (lf 69826438324303) (lf 3309923))))) (node (node (node (node (node (lf 548875) (lf 3178861) (lf 548875) (lf 548875)) (node (lf 12685058213) (lf 111063962566726) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 7305793456577180106802) (lf 14027432137) (lf 14027432137)) (lf 13503521126143666798638)) (node (node (lf 116560313417880) (lf 1116985074618228776) (lf 116560313417880) (lf 116560313417880)) (node (lf 138001260109979) (lf 7453232281387094294542) (lf 138001260109979) (lf 138001260109979)) (lf 118211661586583) (lf 66528440393833)) (node (node (lf 122606218076303) (lf 9297915703657241051164) (lf 122606218076303) (lf 122606218076303)) (node (lf 125907840344261) (lf 7748542320551616135190) (lf 125907840344261) (lf 125907840344261)) (lf 6241869909) (lf 3162371)) (node (node (lf 103365704188044) (lf 97866064740366) (lf 103365704188044) (lf 103365704188044)) (node (lf 128656686547147) (lf 130853024677926) (lf 128656686547147) (lf 128656686547147)) (lf 16040911047) (lf 3359035))) (node (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (node (lf 135802102669491) (lf 134155988795496) (lf 135802102669491) (lf 135802102669491)) (node (lf 14631469267) (lf 8781541999571487998020) (lf 14631469267) (lf 14631469267)) (lf 13577312605488242360368)) (node (node (lf 118209782210711) (lf 963865983540813870) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 8781451897892126474254) (lf 12685058221) (lf 12685058221)) (lf 5973286937) (lf 68727731871803)) (node (node (lf 125905692598437) (lf 7379535385880762466334) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430052551) (lf 127553684439066) (lf 14430052551) (lf 14430052551)) (lf 1826911) (lf 3358987)) (node (node (lf 8781505959783715618958) (lf 130851950936086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793849485) (lf 9002956955159259398182) (lf 121509793849485) (lf 121509793849485)) (lf 128108608430249) (lf 3260743))) (node (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 97865930522636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804051) (lf 9002920943954426413126) (lf 14832804051) (lf 14832804051)) (lf 1675405039931916340)) (node (node (lf 50031738740763) (lf 1135009369000796218) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 8781596013080202592270) (lf 12819325103) (lf 12819325103)) (lf 51133398212635) (lf 1144052860663447738)) (node (node (lf 12282355879) (lf 9371765740242601426990) (lf 12282355879) (lf 12282355879)) (node (lf 119310502125765) (lf 7453232293481722200100) (lf 119310502125765) (lf 119310502125765)) (lf 17114587351) (lf 3522841)) (node (node (lf 11879653521) (lf 135250937036836) (lf 11879653521) (lf 11879653521)) (node (lf 61028197523471) (lf 130855037943876) (lf 61028197523471) (lf 61028197523471)) (lf 9150666052578913616040) (lf 3162451))) (node (node (node (lf 1225023082331250702) (lf 810734798842003486) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 16711622825) (lf 9002920912068589207564) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 9003083075740035301450) (lf 47834326425623) (lf 47834326425623)) (lf 69826975031351)) (node (node (lf 1279072875734867980) (lf 1144031961552699459) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1515697) (lf 115458787917846) (lf 1515697) (lf 1515697)) (lf 122610245066955) (lf 69827243728991)) (node (node (lf 828759099802173604) (lf 90169349013516) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 58829040082955) (lf 7453367401470543560740) (lf 58829040082955) (lf 58829040082955)) (lf 1892581) (lf 3211559)) (node (node (lf 31339638579237) (lf 1998964) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439662223) (lf 137452510462026) (lf 122609439662223) (lf 122609439662223)) (lf 8389533773) (lf 3375457)))) (node (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 1499191) (lf 135253218738246) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 9076680887656518287410) (lf 14027399313) (lf 14027399313)) (lf 132507192090799)) (node (node (lf 47832447049751) (lf 900814488306475052) (lf 47832447049751) (lf 47832447049751)) (node (lf 1126004373065261210) (lf 107761669537806) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 135804653068439) (lf 136905775554793)) (node (node (lf 999903581552459918) (lf 6862963501421172195358) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 116561924391109) (lf 9076743922658138800150) (lf 116561924391109) (lf 116561924391109)) (lf 8389369941) (lf 3227907)) (node (node (lf 34637770711055) (lf 130851414065166) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 7231925408891845099558) (lf 44535388921925) (lf 44535388921925)) (lf 1908841) (lf 3440961))) (node (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 135802505322675) (lf 137455463252086) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327403610195) (lf 8560199085085080240196) (lf 64327403610195) (lf 64327403610195)) (lf 132507124957392)) (node (node (lf 1261056277933662230) (lf 1135002771931029550) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 16980091053) (lf 8560172033800502018062) (lf 16980091053) (lf 16980091053)) (lf 16711885015) (lf 13946306041455445884986)) (node (node (lf 1026919682631073957) (lf 9150539910550412492830) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1035945575865450695) (lf 137449289236506) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 6376087583) (lf 3244303)) (node (node (lf 3288719377) (lf 1261594) (lf 3288719377) (lf 3288719377)) (node (lf 990906280989769868) (lf 108863597101106) (lf 990906280989769868) (lf 990906280989769868)) (lf 136904835899593) (lf 3424585))) (node (node (node (lf 25840603750411) (lf 756683906732064784) (lf 25840603750411) (lf 25840603750411)) (node (lf 3825639449) (lf 115458116829196) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771141) (lf 9076743949046417866822) (lf 134704738771141) (lf 134704738771141)) (lf 136905641205941)) (node (node (lf 10404369013426366930954) (lf 1117002666804314147) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819292319) (lf 8781695092272004923406) (lf 12819292319) (lf 12819292319)) (lf 67626072694859) (lf 2072701)) (node (node (lf 57727112241189) (lf 9150485876150976970798) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 108862657576996) (lf 128107132035269) (lf 128107132035269)) (lf 17114587295) (lf 3293467)) (node (node (lf 1466419) (lf 107763280150566) (lf 1466419) (lf 1466419)) (node (lf 131405666967755) (lf 111063962566726) (lf 131405666967755) (lf 131405666967755)) (lf 876619) (lf 3293523))) (node (node (node (lf 114910844559501) (lf 954849988058832926) (lf 114910844559501) (lf 114910844559501)) (node (lf 67624059232307) (lf 8781596011980690964492) (lf 67624059232307) (lf 67624059232307)) (node (lf 103367511432038939215151126) (lf 9224416987425234813010) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1684415537855774774)) (node (node (lf 121506572230797) (lf 1117024657037197379) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 135249997512726) (lf 614467) (lf 614467)) (lf 122610245001371) (lf 140204578889967)) (node (node (lf 1417261) (lf 107761535320076) (lf 1417261) (lf 1417261)) (node (lf 58829979607051) (lf 7748542328248197529636) (lf 58829979607051) (lf 58829979607051)) (lf 16443580645) (lf 3326247)) (node (node (lf 64324987412517) (lf 108863597101106) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125265038) (lf 135254024044626) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1639378441600843820) (lf 3490145)))) (node (node (node (node (lf 1630351) (lf 3482023) (lf 1630351) (lf 1630351)) (node (lf 34638307680295) (lf 134153975529546) (lf 34638307680295) (lf 34638307680295)) (node (lf 12470404365078758056002) (lf 8781541989675883348018) (lf 12470404365078758056002) (lf 12470404365078758056002)) (lf 9372026984762366017710)) (node (node (lf 1252047979033116695) (lf 1135001672419401772) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094124085) (lf 127552879132686) (lf 4094124085) (lf 4094124085)) (lf 9076798002144061571222) (lf 136905641238713)) (node (node (lf 417827) (lf 6862972508620426952734) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 91269800181786) (lf 1630279) (lf 1630279)) (lf 16980353243) (lf 3318163)) (node (node (lf 131403519221927) (lf 84672461881366) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241755211) (lf 7453376409769309945894) (lf 6241755211) (lf 6241755211)) (lf 66527500509225) (lf 3178821))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802505322663) (lf 82472767504396) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 8560235113882099269700) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132506722107568)) (node (node (lf 14564139161) (lf 837769590745808950) (lf 14564139161) (lf 14564139161)) (node (lf 4228341807) (lf 9224254820455253835790) (lf 4228341807) (lf 4228341807)) (lf 14564368537) (lf 140204713140459)) (node (node (lf 1368103) (lf 7822230229749414133804) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 9224173762259030786074) (lf 57729796874311) (lf 57729796874311)) (lf 8523604047) (lf 3211543)) (node (node (lf 7583703057) (lf 130852219371546) (lf 7583703057) (lf 7583703057)) (node (lf 44535523139599) (lf 130853829984306) (lf 44535523139599) (lf 44535523139599)) (lf 136905372803241) (lf 3162443))) (node (node (node (lf 9961593105864873598986) (lf 963849490866397200) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12416639157) (lf 135249326424076) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 9224444002425929318470) (lf 14832804037) (lf 14832804037)) (lf 1135043461982748884)) (node (node (lf 120409073885339) (lf 963883575726948419) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325151) (lf 9076491721079005593622) (lf 17114325151) (lf 17114325151)) (lf 104576584825608357357961290) (lf 139105067245757)) (node (node (lf 10920940896786848227364) (lf 8855337977568157040698) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1044953874296258756) (lf 130852890460196) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1827033) (lf 3440927)) (node (node (lf 1378133375436873762) (lf 135251071254566) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 131405666967695) (lf 134153707094086) (lf 131405666967695) (lf 131405666967695)) (lf 16846282987) (lf 3359063))) (node (node (node (lf 114361021636748) (lf 1134993975838007326) (lf 114361021636748) (lf 114361021636748)) (node (lf 67623924949019) (lf 9076473702282449567758) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804250415315) (lf 9224471030620763357266) (lf 135804250415315) (lf 135804250415315)) (lf 140204310323415)) (node (node (lf 1302559) (lf 1144050653250650179) (lf 1302559) (lf 1302559)) (node (lf 42336097181701) (lf 7748434234160559046678) (lf 42336097181701) (lf 42336097181701)) (lf 138003407855771) (lf 140204578824383)) (node (node (lf 4094009357) (lf 130851279847436) (lf 4094009357) (lf 4094009357)) (node (lf 99740291233316286277107722) (lf 8781596025174830497828) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16443547813) (lf 3506477)) (node (node (lf 103915996995749) (lf 135251876560946) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436465169) (lf 135255500439656) (lf 5436465169) (lf 5436465169)) (lf 69826572574827) (lf 3195235)))) (node (node (node (node (lf 108862792450190) (lf 3277173) (lf 108862792450190) (lf 108862792450190)) (node (lf 65424633258007) (lf 130855977467986) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 8781560004074392862770) (lf 120410953392339) (lf 120410953392339)) (lf 9372022478413690945710)) (node (node (lf 12282175639) (lf 900815587818102830) (lf 12282175639) (lf 12282175639)) (node (lf 12685107381) (lf 137448483930126) (lf 12685107381) (lf 12685107381)) (lf 5973401673) (lf 1121530463204868280)) (node (node (lf 10773096719422698307588) (lf 8043591150937750011934) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1468220762757849154) (lf 107762474844186) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 14832803997) (lf 3449251)) (node (node (lf 855780697969049742) (lf 97866601611286) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 114912724082885) (lf 8560199068592405823526) (lf 114912724082885) (lf 114912724082885)) (lf 1621361843598065704) (lf 3342661))) (node (node (node (lf 94568470151309) (lf 3342715) (lf 94568470151309) (lf 94568470151309)) (node (lf 9076653869361651925158) (lf 90169349013516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704738771155) (lf 9003083072441500418116) (lf 134704738771155) (lf 134704738771155)) (lf 66528305913909)) (node (node (lf 50029859676187) (lf 1135007169977540662) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 8560199055398266290190) (lf 8523341879) (lf 8523341879)) (lf 9150562459341049888920) (lf 139105067032763)) (node (node (lf 1324087980348203042) (lf 9150539918246993887276) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12101460473106039095364) (lf 8781596019677272358938) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 14967070927) (lf 3375385)) (node (node (lf 16174686383) (lf 107763145932836) (lf 16174686383) (lf 16174686383)) (node (lf 43435743043599) (lf 108864805060676) (lf 43435743043599) (lf 43435743043599)) (lf 9150666052579048063144) (lf 3293515))) (node (node (node (lf 11745353871) (lf 927825091357073432) (lf 11745353871) (lf 11745353871)) (node (lf 12416622761) (lf 7748524300655548481548) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9076743951245441122378) (lf 1761367) (lf 1761367)) (lf 1135041811574325428)) (node (node (lf 119859250954395) (lf 1135020364117164099) (lf 119859250954395) (lf 119859250954395)) (node (lf 1564857) (lf 97866601611286) (lf 1564857) (lf 1564857)) (lf 121510733439131) (lf 139104999932092)) (node (node (lf 128104984289447) (lf 9372081014206750490710) (lf 128104984289447) (lf 128104984289447)) (node (lf 58829174317131) (lf 8781451909986754379812) (lf 58829174317131) (lf 58829174317131)) (lf 1777873) (lf 3260709)) (node (node (lf 12215287987) (lf 1654858) (lf 12215287987) (lf 12215287987)) (node (lf 131406606491851) (lf 127556905664586) (lf 131406606491851) (lf 131406606491851)) (lf 8389533803) (lf 3359067))) (node (node (node (lf 12080873624) (lf 900812289283219496) (lf 12080873624) (lf 12080873624)) (node (lf 138001394393243) (lf 90169483231246) (lf 138001394393243) (lf 138001394393243)) (lf 122609976631495) (lf 1144050661371592886)) (node (node (lf 87421577519247) (lf 6862963493724590800912) (lf 87421577519247) (lf 87421577519247)) (node (lf 11953832472922519257092) (lf 9002893895968383074326) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 9224371956933029675162) (lf 1148555360443678942)) (node (node (lf 846773498580074636) (lf 84671925010446) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314784459) (lf 108862791794726) (lf 129207314784459) (lf 129207314784459)) (lf 16577798375) (lf 3277107)) (node (node (lf 16443154611) (lf 127556503011396) (lf 16443154611) (lf 16443154611)) (node (lf 14027448525) (lf 137454926381166) (lf 14027448525) (lf 14027448525)) (lf 69826438324271) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p31014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6a62b28c851019068e0d182e103511cbe013872e9bab00ac6e9c3931955335e0148cd69b5b17446d64ce585da33923bcc8450ef136f6646875a99cb04546724cc5822e33123b7cdbd0edd3746646877a9b9f083c22f8ce68e631f943984dcd88d60c7a6e5c6870cd9372627a838a9b8f0bb418f8cd18cda1e9c414c80f1051253e0898cd09077203c41d4901925a253c024890083af045c0eb4dc58ef61e8e41b87a306370bb418d4dc38b9632ca6e0c2ed063e181c3f1cdbf0f49135e26b86e90fc61fc44244ce785da339c6404dbf904e203241ccc830f311c463888838994f045c6534dbd8f1236ee2e587fe9adf0bb408a8d6e827f04fc38ac0090e2a1db26c0c1171b01356613b8d589b7317443728827101a18226dbc56500121c543fe46b58d6a33e420e4db589ea10a26d9c2ed063e36c600487a3106e1c2a3fdc7fb083936be3b3813c9b5b1b943044dab8f721824405c83710151ffe3ff8564992b159c18847f98ff23252678c11519e1328e0fd80848e5f03e402b800919461cba6d4c1c300e520462e9860706ea1efc4084da78a821c121abc411039601d21aac3550abe0d5a6d2c2b10dbd354e1ff8d529b47101c28a85608ca7194c28e86dc9b4315542ac83ae9b3f12b42a28d9d880215826cdc03d055a356a676c00919da032a6ccc44d084d3396672813c9b2f160440ac3491029094e12981569b2b15f42df4d93874a01026c8c56f1b11363e2ba856c9b1b161c30a4d8b8ae636262bf856c9b0f15e41894d8585b602bc3c7874390621d0a419c78f05b520562b885bc8fd31fa416d468b84aa1a2c05888330e8b1fc43a24755902a21143aa4d83813202e2412c8371049360613b8ca68e271c4c00441d3822a074a679c57702651cd62bb86588e3f116c38f47258e4a1cd2647cc8f0ac932a603e80448feb15dc67947b18fea15922e3c56519520dd22e2c5c70ace1712399c8170f611c7e2ba831480d301a4399871f0e8602c26bfc56f0cad35f664b87a09af71d843cec7e50f3935e6260845f0851169e2d3856c8e8f1c943a34797802602e230ec5650f2e20d43fa461b8c3a15ac30d4d77850e078a6bac2ef00520dd26b9c41d0f9b00243e6880f0e2535c62c286149adf1d9c09f4ce58ede339418e4d59843632e23f4c7e90f1d1d4e2038d5881cf1d4c0734d6d8ae20c526b5c5531ad61ba2376c5530dda35ae42187e69ad30b340dd8141033d359e1518d65858a0ba26b1c45b0105358621284fc9abf15e40994d5d8ae604ca6adc1b90309356618283529a9b100429f8d551a9a15841bd84b30629355e20686369487087c1108a429aab144c28a83149aa70dec1f6478d8f1a0b6a6a8c6230c0d35362008d4d0ac1353e1bd83ae9a8b351416d4d4d868e0fb26a5c1e1047920be39287f28fd31c7c41747538aa61d4c42087e88fdf148c01e80f48fa721043e947218e421fbc2a94d498aae0fb26a3c323003d35163c58843908a210a3a4c7490e6f20dc39b478590821e126a1c4b90d39350606887cb0e97209c3a54d3f84ee2eb269ec571062534ee17082dd030934e62dd869e82ff0704153812502fd34de0928d35854e0832699c5830ad934c62bc83ac9a5f12cc203830506b534b629086e09a571bdc30b4d2984b601fa693c2c505113496100815b0265347603f8d1d0109336666c87369a47099468e4d21860e15b268fc1fb03c1347625b80b89a3712ec05c4d1985920422396c72d106e1ee268bc7bb0f9520f600080d10d661d3c3f2883c9a2b342c3d24d138b0e15b2688c5850ad9343e02b8d0d8ed2342e413872e9a1314cc3764d0783f6077a682c44b17a1340e37785850d05340624284288f0f21143c34cff8bb20e2a67ec5d70ad933ee225842699f31f2c67bc827107133d61a4832e8faf15dc2b647cf908a1f5a38bc7cf0c921c5c4104807906a201a679c20b026933c63b3813a8fef1fdc2b24cef8b0a1a0239cc80f0e711ea63f287a88e1f1c3c0044ced99461d2a675c44b084933a600487158e2e1c5238dc71b0edd339e3b7831f19cb1c6c3d5470d8e1a0bb43d1831e99bb0bc466e4ce3906e1cb266bc2ed077e335a65cc115197204fa670c7a90fca1db266fc2f108ca337618f841d19b71e8c66cc8370f91335e2e78ca08f77209c3dd4cd58046334e18187098f2e1c24383c707001133460078122996b045465a47638e361d8a667c3a50629106e178841a999b325c3e34c91801232440914cbf822a32fa665c7e50f9d1fee3fd85649993159420d87fb8ff6331e40787cc8ecf15943b388370fed3316178841d03ae330e3e787e50f01330622f867a997f064409f4cbd829e04f265dc115043a329e2b28ca703ad32e63b3870d0ef6075a65bcc830ef5074e0e9877b0e1a1d9c09e4cb5843a075a659c7fb0ac91d6641a8758996332bc6538564995f07bc0ea4729906a1ca2656c44b010932ae17785cf193932a664287ba994f1fec3bfc80f0efd32961bb80090f76328e413870e9943326c1bc47bf8fca1efa64fc2ef07260dda64ec37719371c443dd4c99991a1ee264bc8350f2d3256177856499270024648c759106a1c1a647c7f7191b20dc3d147118e22322e3fc85649913006c1224c87890e10a2642c8270ff1320e41b87669903045409f4c7f8b1a19f220bc11703a50fee1788416836b0fec0da85950c4d) (ReplayFast.packedGroup 6 0x208279bc7110d6535ee00783011af604826b5c14b026514ee1ee838a858714ec1618d6a9e673ccc1814e418fee1f9c720484390861baa79ac4f701b93cce089861c9b5f04546d74f318436105a797c6870c4623ba77ec0271df93cb6268841a9e5700ac1bc4c9b99360dc2794c00f05fd06a60d48dac9e4f10d41804f2599663c8e3bf84169e431d640914f1f8c46224a3a4c749012d3c7608a8767197d1ad637286b49e3713d41c44f1987623c5e07480dc9e2b1b444ac4f13874a0e1a788c44d08493c3e2e787f89e1b116c1894dd9843e376272dce5b0be5339e10e8ce69e17003c1814f09829e04ea76fcedf03a93c1e2348dca993b0bbc64e4f05841e07940ef4f0382963a32777c113001e3bba780c38d05fd3bfe702831e8cd31a1c3344efd81f2015a77dcd7b02453be63d4831a9def005c00e81a69deb1d8408f4ef3832204ea778c02719d10fee21a83fa9ddf18741804eed899e1072775c11519153ba605c80829dcf0dec27d4ee58ba23b8e10d8ca69dc3003c08f45f78bee159276fccc308353b763bc81929db71d6c641813c9db31f9c2cf4ed78e2a04f276ac7591bb51e8e1ba87a30f713b4e19a82ff1da335f418d4ecf84ba1a72766c0f50552020a6b0c55b0aae12dc2588d609d97144c28042ad855a0612764c01d03453b1e25984ab065d3b163118e5b0be13b0e27b84269d830cc42e04ebf8d0a19b275ec559092d3aee1de83749d73119418f4dd19ba2105a75bc46908313ad61c9830306ee3ace21584c1084d3ac62dd865c9d5f087409e4ead844204f2755c45f1d5310ac2124ea78afa15b2752c4f708513a8e03a80429d43087c0eb4e9f854e06e41744e9d8d9a1b1c28b8e729a57175c0cd8d2a9d371a1c2cf4e99886a192274bc21d082d3a5620486369d270bbc6784e9183ee37f2747c1c50c653a360f281329d170874727c13d0296393a744c1330cba052c342813d0cda3a1e414876a9c9f393c0994e8581ee025a71ac4691c693a0e232831c9a8b35143754d578af2355c0e481c50261080e0b2820319e53a062158e7f8982106a6d4c40b1b511af635e865e9cfb117c18f4e7b87260c0a73cc77f0e2539de213842508ea397a649cc93023d39d636686c5054a1b82739c2ab0dc1204612e869a848f0efc4084243848e0b7c121481190220c6a738c449062539be34382210cd939b62b88349062139ae22384269cd315d422483149ccf112c2128427061e11d41a28e5e9ccb112c69e4e6384ce1a6a730c3310621397e26e84e90ac1397636586e105ba1c1272dc8070f61396622484249caf01ac01f4ddd81d2375c040808504fe0a146ee47098e120bfa72ac7a91c61394e1df8e518f520c7a727c1e5082d1fe61ba87bb0ff1393620486329c970a1c6eb4e49880618ca723cd17083539163d4831c9c87175c6c74e418c46167271fc0dd01de158271ec69b0b8938ee2b7856c9bcb13446f24e39843e385271bc42b083538d611080969c670ffc1884e31877a0c7a717c221190138b639b80969c5720a43f24e2999320de23e2c7c50e45323e647831c9c4f0e34712c42b0629171e17783930b8d388e18884ab1c43146c2b04e1f8b8216f41338e1d895e1a6a70dc4c1083938662b8856c9c2f003c4e74e1583de105a709c2e303013846198842b0625383e33685970279383619a831c906b0afc41a86ea902f205c2b24e0b877e0dd464c831e9c130c4418a83310856381e18e8e0599b61062701c0950e721c4a700cce91bff1e0420b4dfd84fa07826f9c27f1be537ee2eb86cd0d961bdc36b82e89bf3080c0ad8cf29bef15e409a4df5881601d26f9c28505d137c625e80829bdf0eac18a4ded83ca04b26f5c2cf022137a60f281d49bcf079432e4c858dc632126f2c3791a2e1ff26f1c2af0dc1378620c8cc3082d377e1c6842b061d377613082e89bb7002c08f4dd98fee354e412866c908b175c2c387d690830a840c24837886a106241ac721109120c636786210bd9209e0748044903f15e418a481b850e078240bcccb083120461ba8331071a0c42407cd1706ed202620c8803999a0c0a400c39906e91ff6268841c8fe70efc18f47f181d202123f2c66f083a1b8c26086cc8d6b0bc435a47db85de20423cac26501710bf617582fc86070bac181430185d60c0217fc2eb05fd047e089811e863b0bb418e41238226048a090c11302410476089811c86eb0bbc1ba437785de0dda1b9c2ef06e50dc6177837086f30bbc1bc470b8f2a1c2a3d9c7f10fb51e263f887b280131e2400447838f121e0a39ec7890e791d3e3f2874e8e771f9439d47c5902e1f123ecc8310fb11ebe41887ae8023210400847e190821f82016c84500591f7e42287de8fdb203c40f474d901e1d323f5c82710111cae413872a8fcf20dc4014791906a206a393c835100115963fe85648aa71fcc2a947238fda154a38ec7eb0aa51c663f3855285b71e4416d402d8e4e00b2008c71d00211c2e391801080131c64004452d8e16002226bc52d0d46142c26b441985e2106220ec2f1083932be08b8cae83ab045c0ea413d822a04f209dc11502750c7e176831e9a6f14fc6a9475389661d4a417c25f1a6d1fbe15687ee82ab05543c7c2db0f1e1dce41887728f270b6c2a9882f0f25375e07480de8f171e2c16d4cbd85b61e543c94c858c42185a406c1151979)) (q (ReplayFast.packedGroup 6 0x1f243e38c8d192e0c0c79f831ea0071f3420d42478052091a792c1171e493fe62e58ff89bb3045c6ec481785e2205a384c2eb0e1110ee251843a9ae7045c6b9472d8ba61cb27e6c58b1f993f6e0148fda9963044c65845a1837e1682720c5cb1c81171e2e785c69f77045c8104f33801e3cca7dcc57720053df67dc8fba9c170d147be4d9d9b3a0e1a313c0291c1506c60d88626a03f0bb480f4fd984b23f62820c5d71a213d3600c8f4c9b9b0bb46e6503f8afe4102786c57f207d05ae2ba8f0c82d305ac17381689fe3175c7f84fff86a23ffa7acc53d1eb13dd62b98f749ebb00ac7ae4f778ae63dda7a7c5db1e9d34ae2c48d2a89530b2c2544651896a1942806c2d720193f4616b8fd09a7312e469c4f5184d23d427d4c2cb1f5116ce29085b2a0c315e41884da58a4a3692332c6650b3d417e1c68386a0bb10d482dce8308ca3812039c40500e54166157851d0dbd415e19a8f288a0b0b84173823c8a0714142aa8502a0ab11ac18e5053846a077a828c5170db92b3e0dc819e8c4f17ec3134abf95722b3c1de8abe9b0b15ac2b3839f062210041c344a98d861504381443b816210ec3e98740834312a412a8d84828305040d0490d996e04f205ec0bd12191c5e0f787170831413e3c88648a09b062c032504b8afa3862824c3e319fd411e1f1838aa08b1b9433747df83fe07823a8c7df0ea1410e28586a709b141062b7868f0b7940fe2b7868f0b7d00160028c9ca07b1b9436888f89fc317347f04ce788ca339a81dc5c91b6d40e61ed8cfea06f078c33c84288c9b1c743ec846e815f1f743a380ae84fb193434f41dd8466077c11985d70dde07742c4867d04c609f41419039206e193c2b6503984c616240a4819705d140de2c482330dde19f468184af0d3e175c2d8856c84fb08cc0f141dd84fa3f7c15581dca06b0e9478983891f8e40ce6a68310a063095c122502fa03e1eac18d502d84f607824fec2f105d627f2815c53d092940a63a580cc991f0bb419a8c8ea04f146407a50258e023d5c382465184c6194434f4077838601da811c4b708b94086013800888ab113c22a8560a03f04540044de580563792396c3c303221cb22f1c5e30c91407607c8090a037061c2698d40a0330e241ff838aa02f14541d750158af2112c18a50138f820de2808c77d0f96075420d81e5201f10ac042500d8a9e1c027d0c5151b0e101c7d0500b8ad2195c131865ea013078412b81e2a00f0e941c250058bb639d2801c2c5026a3dec6795001868e0c4a7b1c3ff1e9610a47b1842686bf0bfc1af831a9fff10f469e4cf9883633e43594f3385d63cca7fec57f1c313fee29086d89ff3322c6df8d5099930bc46644ff78b020d242b885c09feb05742e0470d8e1a1f227f9c1751bb51ad623486b49fe31bbc6b84fef83ca3fb613581d49d8b172c76246b58ba21ad27f5c0011f553fa63688f389fcf0cc40a585c29fcb079403f4fe38d1e196264dc21b0b9a329a002c005000e175464d4fe18da2396a73cce7903ad3f7e13e86c69fbb07ec6ae418789a610720c1c18305ca061a7edc3bf1b653f6617382e304ae06140964fd7878e0cd418d4ebb8ba63aea7eac4ad09253f462a78110814f029c0f18d190592043c2418fd0814f0b3c0538fd3821e3f462a184289f9f134c20d4c95874a32527e6c6830cfa11ec34f4fcb82f605f41744fc985a2151c33c87048ca70aac3294fc787ba0e1a7e2c58d0ad93f0e2ec83e3070d3f0625786989f7f17641c34fbd88ce10627ddc15d0b060d5c038840f0b813ee60ae858302620d5c0bd85c11f6f103c03a4c1f822e276260bc0e901b5304e201862e95432a8460b83c3078e304a60bcc1f077e305a7dac2d70a9e043a7d9c5170dbd3ec6168870295432a9c55083bd15453ebe0ae857304c604ca7d6c33505fd3eae21a8ccc9f53150436187009f4f12e425a8d869f4b18547d1c61f037e18da7d0c53d0ac212b42558d869b3b15e440f8389062212cc29f85131b393e0629e8f809f3f133c20d4f9d8b0e18627cdc13504be04c27ccc429084e12ac24c4f97881a18d27cac2071ea53e4e09882a702653e4600e83549f1f19f434184af0d3d3e362a587029f171a1c7b6cf6d0b3d3e2624084289f0f14fc2a284289f0b0cd41804f8389e610a27c0c4ad1b453dfe1e183789efb0e8c1a385609ef709647bc40a7859e029c2a481108e5b0de439680569ef3070415082e89eef05742c185c29eeb05740984ccd999a0c0a7b9c7d108313336666841a9ee3119c66e4f6f866a167418d8f6d8f5220127b5c40d0c5d3da62a4810a9ecf025c18f8f658e7a1eaa7b1c4ab1ec315142b04f5f8b0a1bbc33d4f5d8baa13541bc4ca185de3282332cc83191a0c74332813c9daf045410d8ed69eb712bc34e4f598956107c24b4f578bae15f471d4f558912109269cc2671a7118462a382d10cf21c022d9c2af0dbd169e2d985a68b433d547ab856d0b42184431a4f578c1e18ca7aac5ab0c6d3d4e078807e9ea312f434f412f8ae604ba7a7c4f307113d362ae855b0aaa005400e84951e963d2428c851f084d3d2e28a851b084d3d260228041038601d27a3c55b01e63d162238293810a020413080b885230a4416e82929e87199c3044f418efe32ba79fc38d1e7b0ecc1c34cb9832232e279dc02119d12086181879d10413ce6324841b1996) (ReplayFast.packedGroup 6 0x138487c519d85d6334a6eac4d11ba9023e068808f03ad466e3a680d0a333332c41550ef871643bc1c45197859a067a6a0c0f91a82106a8cad18d0605464e3b39188a32315dc2b98bf4a31f11a440b4f0b9e164636832841aa317009c89f5189843632fa3e2c7c50791461e00782eb2271461613b8bdaa307031420e518197f615bc5f9517f97ae15bc5e94f8d8d020b447c6480f8b9e203a64fc02b09a2173c64f50c78056431a3fed0ad0fa21ff2407c393101d404e01583bf225a404a8bec25d0d3d45ee164810ca2db15a48b64c93829e324a8bcc3bf1c521fca1b5c46705da36dc2b287a91996444c1b5841ca2ef1bbc2b486cd0d8a0a9437082891a4e156c16f869f20f145d62ab8110a2e738b40eb47fd88ce1ff28b8c08f00ad377e1988ddea2df172c5f0472f85da0efc397516da1ba34647e886cca2d7025c06381d68fab1ccc3ea4de5877e37928b4d16918c615c461951698ade15d46175167886a205a8b2c3352211458e19a8cda9b630bb46d89108a2c32d542b78b58901f00ac268880f22bf10d4796515d85da3eec1df87c11ae91876176861ca2b715dc5f14a41801e003452051598f524422668ccd120a939f61d98e7ca2af1bbc3665155874640128a9c4351f7933561ce8cd4a2a3008c00447cd822e0bb43e64cdba212336c7de514f866a381623384351c0a4422039c1c700e51c4608b84d304ee1734388908aa29b172c5f9514b838a18da7d6c39d1f593e1621a8f84a293008c67451479e6232de65b912a8e9f03443a78780a28b05b4096514385da0f1c0c8872ea28302b4048513f8b9636da89ec4f90715187630e8faca2773b6c0905139804e36da89bc5cd165d3cf61c68f3d063544d619a87ab0f3e0c6c79f9056a26710fc2104d818b9a360202ac027222603e402a51318d0a167a778c2ed1de1426e232821d213604f2897c21b03ad426e84d876ca257053c8954e2d9c5a1dea80dc277203544b617690208fc31f843a04f0187120cd47804d158da23a6202acd1500a942761d9909d071144ae10d813ca2530794090424b8126025c12580b0a24f1eac3e89098a23f119c88f9108a24b172c5db5123866a278a2f1c43503de178a770c5cb178d1c5e21a87168be3159464587b10f3a1fac3ac8f290be21654770475d8eba17c2662c7c9198a1cdc890c0c3012d447e66d841ca23b09dc2e68cb0907f1e0c41f5111871a4442801c4d10056400a768c3351da2415a88dc14f13a1446626985d11991445e2e58bd4a22b08cc3404fa38ad2159c3778fa31fe1444e233831ea2230cc4187509d88ce4272386c4670e1a3ef2887c38b070e13041c68ccca21b119c885cf13074a0ecc84e83888f9b1f347de4d7d860235f4884c4670639441e32586c6a20b15542ad8494a20714fc7655101805629ea87fc38d1e6543f60a7898ca1f703a404050f9920a15841e68386a1ef106c54a50f58aba146c7a450f3838a072c02150f187160e1c29e851509fd43be1ec89049beb00fc6fa8044a1db0a9c0c042a9841a0aa404050eb84c61a7a874c261096202e2873c3351319439614f81e292170aa4153890b05ca0aa41538075007d432e00790caa1c708cc0a44fe9899e3fa2864c5cf1525422e36886b2a10b048c2f9875d8fd61d722f0c00f0bc141e62b390c88bc7003c84590850bc5330e66184189df73bec78547fb85d61fea6e2c0f3008925466e281d4923f173c1c98ca4923b0eb47a4490b808a102c01f4905874241e205fc6871bb102f605f80bd120a030448f40bd818e02f205fc90b12a202fc48e4f61871640647b050e18dde1b1286fc79f060143762a1810aa1b7111c0798084a1b311dc2b050d7808a070c0204f2382423c8c3af50d585aa1c0a869c629080e1712868c5170db1433e2a283eea19b1b8c33e50cb8eb2325c3c881210602165c32350c98dde19f2863c4d106ed43162b386810cfa12c42a384949e7315a41c683890982106c79c87c70bd63c8238bc1ef001e106438b87c70eb2325c09185eb1e15430e26090c18dde41c285fc23303bd42f6162828ea17719ec7d8cfb10d0142e62328816a16f172c54c50b58de20fba859c5130a360e22858c39306e142be0a790a8a15b00ac00450ab998e3cb2854c221027a3a1c6e545ab8ad2159c2d550a788ea1092852c1ef1d2d16ae1a685ab0ac2150430a4f639ec60e22849c4db09ce424a23cc47908821092851c0ad010542862798426a13f0f3c1d08386a13b130466e509b8f52332c84cc31f1c370ecc70d838aa12f3b441805095860235f418e50938882158282ec33520b942462798f4f1ec73d8c1c5508f896a1092846c6851ebd420e39b8094994b13440158ca486cb0d9420d4f3183de3cc241cc48508491e6e72383768bcb20e418045e1a11617842f1c3030f3e1e6c3b187ed0bc6048a2f0c5e50bc2048c8418648a117003c08982eb19661ffc79987ed0ec619242f58122a113407c3ff508783be2a321b3c5d5153d0d8e1b183672005421600785e50bc2048c74c90838fda1d7a840c4cf0baa33226bdc14f066a35ea83fc6850d0141f61078d02a0e315a48388388a0f709dc2698cc4a0f30e9c2b0507783de41d613b84d31dbd41ce0de803ea0e30e9c802506f9d8e1172836c0b91a3641ae258832ea0d3173454f5067886a2a6a832c4c1071a0e22831c4350832))) (q (q (ReplayFast.packedGroup 6 0x86c53e8e9915112a06927883f002a2a0474c8aba96db09dc2698b6d17371f2c3e88cf70f06075c10d908b17352db69278fce8ff72eac5ff8bab0ff615bc2b9811705d62db42e58b5d001e005c89c8a9e96db31642f18b6c97571fec79b856f23aa09dc1758d41086a326c5d54f379e6e1fea5b4cb691d32311a79bc56f0b1e3cdc00e911923ef10d48bf4f3785d609dc2e88ee324ba44623fdc7fb17fe1fec79b91d5803a2f5279bc27709a63504215843517f620f42e48d909a8309dc7e787d10f06075c10d8b86907f09dc26980271a811fee92c842b086a1fec92d82eb17b6300c8ee81e5002e2a7c013883f001e082c5ae483f8112045c389877f23ed1fee3fd9258907b477491581e50d9e075441f86b28ff71fec00e87fb0ba209dc26984350856045c17591d5002a3cdc07c883d0d9e48ac5eb51d58ff609dc26984350856045c175801523363cde2e88f3715751fee17582770ba23b8c215857f0112073c3fd845f24ba1a3c8ee86810cf6095c8ea525d886a27523fdc5d109a6045c3fd525b803a2f6a901c1171992480c6535259a23227aa909ced7004e005c54f5119822e4462746ce8d20e942ee347857f207e170c0e4801d0c6615642af849521753b069098ec09e7b1ea479e4d519aa21f8c18d5257a0062f9292ac7a70f561dfc745c71b1d15330e2328cc29d833234641831b1d8204ea841c4351c0d0db6058908286d3119c1b4836d06de3dc21b4c1171b660da46b951b18bb646c289ec5db2279494e175856506ca36da928c33522ca447c3d084c1192e3c028d7c46705d6087c66282f92462447c88487810f4e3a84716c739018e025a662c467043e48543a380c9018a38b4750474788ce331420e46eb81f246ba2fec70d1f7a1f24412873708ce478410f82730cde19b404a85fd0a6e1d1c375524f886a2f5a926c21b1d1349245a784691d11492e9249207169d485e3b6882b17aa485c640524997b236245e94cc3998610643e487d119061e0c6b58e96a48f1e1c13c50478982411a922c335029e3392921c2eb0aca1ea4232831d05f2205a727c21b1c9d35ae0f281d11ad5330e2328cc3196949062558680a47f04cc09a815b1f9548f65e78025149548ee2049236a1ab151c86a51ed8e7a1c6c8f652398b8648de0e48632a46b119420c52338b92489a918c7a91996442417c8fbca44f119c1758565102e1ea4913522f805613446b9522d8bb234428a8c2eb001a454279bcf3724571a3c32b508b8b9a422a914c5d90c65489e17c9108a44b2f6c2ea8bcea447119c26783bd19b94816268802b05d633249028c9ca307460c6744c218ba617546104f2b89a23caa910ccbf14f5487e0e38074a43b151c37f4cd999b2106290dc5d515e13b060a58ec0a2930bac8a441d383ca052c0e952198ba62faa8c1c46923050b5e16b8704a3071cec6659182a42f17fc3374e3988d210d46618e38a42b11a410f81170e2635cc39c877f012e031c7504ebf904a3afa822c5d12089484e31086069bb311a410f81171bb10cee08b82eb1dae39e466987091ae605440a9827304da0cec908c46323d51c5638a8cbea41f03e40c88914a41b1f5c54d520b843a32fa3a3c2550e8d4826006896aa40f11a420c91ef843647ba902c2fb1b6d480e0648db6a403332c77651ff971a17445c351fd8ba227aa55ec02b004e2af28dfcbdd226317545f85101822e46fa863cbe70ba22f82723c4d11c8e431a73cc1171cf1023e3a5877f011d41de01491008f9f0794898865c88e31f3c2384e99886a41da353c6a71d3147ee21a8cc89db73b6c08f475d8eba047a8fcc5470e0547de0ea841704ee2bc410d8b8c95af087c56b51f58436087c5d45183a30638d26f3c02701f247a43894dd9a31e3c946ec842b1bcd3cde3678f36a3e7134c13b919b804e03e48cd87129f1b3e3433d51f183923922425c469043e045c6598ca70e72331c71a80c708391d1e0588747109547be3e487d119061e0c09e8f031d2d452600691489d13082c74451ed9c6a38bc0278008a3d710c421687929bcf1a146f351e98e72025a822ccb3105241128f3c51b0a3e3d228f2c5db0715478e2ae8559080e13fc1c251e188d2330c75051df80522a128eec68f0cb903be0778f48a3b7003466a51d98d1e19ea82cc68f026a197482c8658a3af24142b084e3070935ae6b5813ca3ab0b4411e51cf822e1d9e3b391cea3a70b2c38251d18a420ec28e7c21b1e4a3c0c09e51cd8cbe195c1318f5aa397176c8cf51c9822a44e258dc5d717c12b5e56b821b1635470636791c0a38f3afc32e51c584ee2d728e1c5db0ad947060f2865e827f086c09f51bf85d6400a1f3c113029e0f9a2f8c2eb073a05d42f84cd585d63352700c21b1c0139e610d8e78a37b0cc42158300a37715641d651b98b9635428d0c00f234146de2e987fea36b00ac5d8516f8b9e45ba210c5611cbe1114210439b86760e6c79443e78e2a3bca1eac3e707aa15828c3c113230d432e21a800f02260bac0f790ca8e9f1d3c0eb436580021e746658365060546ce1708180a343044c8d051b189f20e22043c1e501c6105404391af815a024a0d4c5d1035146b60078b4ea197432c3834a33804628ca8d5ca9107c6445a8d4c76d0279469e175839d0042334a8d2c2af0d8d468e21a8bb88fb70f0c3ed51a185d636da8cfd0ef09da) (ReplayFast.packedGroup 6 0x2612048c21b022e39e43fd8ed70e2614b4139826d049a1ce46418c81035a024489f8a98873729fc8c48b5685b7086c1cd82db004e360454f42db8436045c73c87fb1dae1c4c13b827304da09340a88739153e024616d80f91bce1d1404884610161118e0b8858b23860bac061817108c6009c91682eb002e2a7c54c82771dc9118e73c87fb1dae3c0c8e2439b952e1e3c5fc417196fe0e6c2b480c301a202ec0e7811705d6086c5a7857717ae05c421a8bdb24062a0466a91771496130484f841b1f461f4481091aa87372dfc06182eb169e05c45ed9041222e473a0f3c7fb1e063b5a0b8c21b05d63602061c0d1018617f40b8801703ce0db45428027022e0bac89f8b8686db159c2b4801706d9021e08b80270e261dfc39c842b01f2021a0f3c5670ad2005c068877d03ce0db61ed86ef1fe2187c0df819f05be0b341638fcd220e41e20f3c2eb022e079c895814f19063b5c3fb8027216d079e54b918b230105c65bf80c30ad20344175821b0efa0db48bf827304da44ac0a7876d0eca1dac76b8edb0e761e7466587590efe03240b88b6d0736106c090846303cd030e2fe80c30ee3162c8e14717804e2a12061cb7f01a20bac10d836d17a644ac0a7876d0eca3b5c39d8ccb0eb2030c064809108360484056842b03ca020a2fec0d105d617f438b8b8d05d6034438b878f002e2a1238bc71717f2053c9094717843609dc3c781d70ef6005c641912b152d17f60688bdb04ee2dfc1b6c21b03ae32dc5e94155881a3a3a068c36d02aa003c000877101a2119c00a89bb0ae60574099898501f2082c80d811713d2279c8d792430bfa0ccc702436d82aa003c3b880d1137615cc08b92331f8905560aa82eb01a233144f4415581a2055417581170ffa277a0aac7710b0605542b9815d23860db44f3868f1b223c347bb85d9081a3a3c098436d886a3a344f5415581a2119c0aa856f13ce1c5c4dd41558ee2160c06883170b1e022420982f3238605546c885d921760cc46be842b2456477415586df0ab615741a941559376279c74c836d08ce10d48a987cd0fa22d740f781548eeb272c1b6c2eb06da1d1a3b8c58f01a237644e5836d801e119c10d92310eda1e04640813d03ae105c0d6826d049a055c3ba87710e8a1e140f891531c0a1f24199836c9bb30bac06887471395055639e87630f0604840918b6d03aa06cc109821904da05523a3c467043637643a380c9018a45ca6ecc21b08ce045c3898d731c5a39e267cc1d5012633b60f290a296db44840eb40d181a2212e00e89dc810f466c676808703a91e3e08b91f28cdb160c5b64253802a2a42068c0d105d6094c2b7866d001e1e3c2c089e910962d0c3eb85c91bb1212e175884b0b92326e2c08e3a8f1f15bc2c78bd916fe2d3c42592070b9210ac926466d84a60344175866d0f1e11a448f8c9b245e2e0264dc58116da247c234821f20f62e3248fc469022e460c90a87811d42326c06487370f9210723c7c11705d61e3c48f8be48f1f16043c78c0516db176c71d478f822e134c13b919b002e2a72336c25301a20bac5ec8469043e41ec5ed8f5717b22dfc10f8469022e460c90b884a84a703442c789e7086a2db400789e908d2087c8f0841904e609b43e487d10e6e320c4128783012a105c12789cb0cda38bc09e81ad0f1e094a5b6ccf913ce10d45b680d105d6440479b8f391c722d447008b809e6f10d408b82eb0bb63cdc234821f23c210644048de70f920e3439b8fc719362a1279cc11724ad3cde5c58435022e0bac00b8a9d004e3eec29687d119061ac48c48bfc8efb10d43be4cf993ce10d40688cf9001e2f645bf8b4f1c0315cc9034cf993ce10d406882eb17b211a48f084190f922dfc39b8c9b9c6a030c90a4b6d96da16040688e01193610d479b85730ada172421a80d1022e33e48c78c0499f310d426982770da233e279bd1c523c22d6a700c0d119363a6471c8c04993703446008469043e41ec6014b6d96da2f6a068c0d11757045c6ea4b9b822e0bac48f4a898f1e055a41ec0b90ab603d23fdc1171c01034606889df0ff600743fd883d0ae6163c04481cf1736326c00b8bab151210d48b04bab8bb600345d54a898bb6045c5448f0b8fa21e7c8ca4d41801a28fa5cdc57f0abe11ec1a686910d0219ec7af85050de62e6a64dc00f0ff620f42b785db022e005c5448a7d18b310d44f34a8985d62a225b4cb6904792eae8cf8966973708f43198b6984b21712544d0210bb6467c8a88a308ff7176c2bf8e3b0ff52a065ea8b7f0436172c90147fb8b1e20f42b991f70ff5079e0f391ea8ff71fec8bf8b4f002a07bc007811705d62a440138f3919a51fee2ed87fa94fb1f443cf8f0a907b176c6c447fb97ae10d45bf8b4f0efb3cc43c0879d19963c2a068c0d113d51ac61ed841b098233fa068c6b10ade15cc2c7877d003a03423bec27709a62a045cd91f71f9d1ac613b84d30ff615fc916877d0d6210ac41e85c90ad91ac6347827709a615fc7e790750f961f440f28cf70f063f8c0eb86cf041e4334358477d8efa29f4544883f157700545494a7d94fa2a2621a8a1694fb09dc7e7883f0fa21e0c0eb821b002e2a1a3bec277188e2da421a8fcf20ea1f440f2878303ae357410d815d172d034600b827709a629f4833802701f203443a5925d0efa44ba53ec2771f9e20fc3e8878303ae)) (q (ReplayFast.packedGroup 6 0x277410d801706761c6c785843503e10cee6408985057306444f241f1802e0bac10d8115035a07c415bc76f130907c60668b2917f606bc074820b08a602120d6c98502af00844b54153841633ca068c2eb009e045406887fb001239e476b8091052e053c0a88153056e1e347858785086a07c2068c04f043603340688157169e2c840a7912b01863c8c38d81e514fa10ac3f8819582ea292a0abc04f0b0e0f6c1c5838709820e3407d876d225626ea07dc79d199614bc17f40d185d6013c08a80d1169e44ac64191170fed0346175804f022a034400b8dbb0e3644ac1cd40d1809e086c0668b571652053c8958f230e36079453e842b0fe2294c01080171531013e1ae80d1032a03ec02785c9022a119c8b382eb0ffe1c6c3c186b081f7119c175811510121fec73c8ed70fc2159412686ab0675013e233811904360334893873d0e361e0c04a8097027a320420b81d7049e0ae40d6804f0ece1c3429c80fb02ae1dcc3ab4767886a1ac68c88e4e832b065406885690b920bac8e7446380c203820cac0d1032a1ac45e985730ece065435880d117a615cc044813708c611a48f7841d208e007a358c3db0d6203448c88d128d6310d435887c7192e417c181434d81d237d20cac0d1032a2f4c2b9834d0ecf10d49038bd30ae649221a6cbd30ae6046410d8bd7249610ac7444195802e086c1a68435032a1d9c65f876d0f3a332c8ca4767952e16040688a970ae60bac08a91c3153e17443b34195869a10d417581151532065423491ed1ee506560688bf30ae616040668b2905d62ff40ca8a530042079a1a6c0d104360bac08a834d15121dbe3b78cbe95132a5c2c0920c869b2fcc8c082518b0215b20cac1af08f60d34348832f0b7a47c42e1411788be3a12068c137022e06542e4846705d6045406887fe832b04dc08b8a8908ce0bac5b685f5224e086c08a873d0e361e0c0048095012e320409e841704a20b0402781ad03d606543bc878a9513119c10d91270e7a1c6c3c18095012e320409e841703ae094416081ad052e2a221cdc71b07352db62338115224e279430080d181a210ac40b460188ce086c38d80d1190210ac300870c8e230bc43884b1b8802478a55dc2ef236d2a060149178923f04548a1491b801a3eb2404c2ed19d11ff617790ac8fc30bc46b947cb85da40ba396c0290e59168620685a08f1f176c848477d9f42207a3bac5731ef91d2e2b7922a8e8b176c58d41b187ea06c238ec5d9213d1a2e2e78eb48c971c6c00b839a8b333b1c2658080834f0b4c0d341af835e13bc877452f87721072265c4bb20d50ee622f8331065d045e4e589bb00aa277408b858707b617641c5838709820e341dc845f065e26bc4f184ef0859045e00b811705d6132c2e489852326279226cc9e71b2227a2265c77d13c6326c4f34463a2fe4922216c34d1b450ee620e88090fa210ac068438f84c2083219dc11705d61c4c39c80090fa2086c02a8d731c06106404b8431085a14bc26c87e10161074e26080e0835f43bc27190f881a3086c39e8783019302546768416810f03a403f406989f2375a02ac117010e119c0668069071e0cd48b28cdb1c0a447c3d087a50f4e1eac218842d235e132c26887271a161ce43bf9151019245ac000821300aa2aea064c467223e336c21581171b6203140648cf8819b021c233811700d20e3c19a9165191e336c702911f0f421e943d387ab0b9210c421691af0982132c64b87271a161ce43bf91511e0245ac0008213002a261402ac46701f2015412583b90e861c72034c08708ce033419a9165223e1e9c39c877f22d6086c4e5405588ce03e402a8057012606bc345806907fa1662066c775010f277400e89cb010e2eac4ef408793ba021c0e9833b002e0e3c10d80d101760224175898501f236044f585db233e157c2ab810b08c60f6c4228cff13ce13040664463930a068c4f2862f0322188c48d438f81a2278a19dd209010d074e043813f801e26ea066c43501f2000420d87c90f961f4439b874b0f0640740668417015a038c7f2408f826a074c0984087810e023c00e813e84a707041578184827f2e6c175813f1702247c5f2413f81a20bac09f8b810f1e2f9c08b80270a5a320c10d8e79197e09ac5f08b1b208202ec20986ef0d9a1b1c28b84fd0ab20f947d1417185420a2209fc0171525023e175808f1f761f0464f813e811f094c047413f810e2f3a047c08701a2045c1758bcf00561344047827304da2dfc5e987fb1dae0cec801922f049a05441c792108123045c09f408f89a200ac08b922f0e1e023c38940878122007404382eb02e2009c90a8bd882e305c45484087812200740b882db05d6045c81d82eb012216340438171022e00243e88a91169e1e3c5ed91c30fae2f5c21a913f234e106c5ea90c31495021e0b8808705b7009c548408785d6045c81d82eb01a202440b88bd321960b6c231858d15222f5c3c78fc5010e2f6c13586ef0d9a1b1c260864b198235ca231c11705d6002453e42db85d6045c89f8bd482e30054048c09102e20b6c00b871705d648545c542db96fe05c604882eb123e27a2061c14f1db5024608b82eb018605c404882db0ad2005c5a18577150a009c7dd87d1171210d48c68cd285b702440b8858b05d6470c00b8a850f1e2e32048c17101a20bac231801705b60db404885fd804e) (ReplayFast.packedGroup 6 0x47862ba8fc4a3b70efc6ba4cf58b0233d28eac58b0cf547162428ea4a36f002489351af86620c4a690c32f1a420e1a8d5c5811c3138de71b830ea353452488943758b9e0dd28d3c5d90ad9467e2158fbca33b0cd4384519b8b9615928cac44d03fe197a8c9c5cd0ac94646233913ea31f0ecc032518d88d244fa790cf210f6d462e07c86e510f140a607c90290e1d460e1e187f8a303002c648517f8662361a6a8c5cb1aa145e664187f6900300942e78800a09b0ecc826509f85e2427a8bbc0271b6145ce1e185d31e5545ae641852ca2cf15f467e51618f4e20a46e5513f85e244fa8a8ccc71965452664687f6a287003c090513fa242107289cc41f015537fe6748dfea25f160c70c4e2d9c5a04823d1c5d3077a1e8a11fc23f015544b61a48d3ca24300243e8511f8b0a19f430585bca2330e64655510789f60372880c15d0b060522872cdcb21c720a465950e1863600243d550cd8b0e33f2865c3bf0635430e20f80809c5b33a43b04113822638b279dc1131e7536c60898db09ba7044c6e950b9822642e285dc11322cd42b60899252a147044c8a850458226411284fc113230542560899148a113044c844508182264202848c113240937560898dd4a0f7044c8ed4abb82262aea83ac11323f5379e0898de6a0d7044c89f50678226469a809c1132025324e0898c928be3044c2f8436b82260daa810c11320411876089861c9923044c648472f82261cba778c1131de1417e089912c9013044c4044ca582263292801c11320051ff608987fc991f044c6474fe182263f821b1c11306c5396e0898e5a9b6f044c6db4fdb82263f6a664c11319913fe60898ff89943044c6504dc38226370a787c1131e1d39060898e40902f044c40b41a9822606a264ec11319393b160898ec48bef044c2fb47f982261fe22e3c1130b8d14b6089852c8e0f044c383470f82261c3a389c1130e251ffe08987fe9967044c65947b182261ec2645c1131915159608985648fef044c3fb4ce9822633a2004c113001136ce0898db299af044c66b4cab822632aa823c3c7063d40ee089919a8e13044c384503182264672817c0b508a6020280ed01b1bde40042b0501b88a2115c2b04005822617540024fe5816e020a7d6c2671ee707040b64e999f4e34e41a490eb1abd307e165828e8fc3332c7de423183e6077a08ac5710b85044e60f81150462044c0fd87e11be21a6434d81651ab937c625a8df08463044c60f8cc503f61f840f081df058a22147a8869f096a020a08ac2310229383e2bc8f72910b15cc74c4231983e044c0fd88851abe08c40ef4885983e07ec0ef8c1f03f642fc7d687850fc208ac118812d03c20a841748f91038a2212118c159183e07ec7d682311c1e34727f1c45b0aea19727d6c22303bd383e7078c1e822b04544e54fa1866a42527becedb01710a5e16482969d333a646ae4f739d32357a7b7c4c11b313ce611990e5217d23b62c690e2910b22144f448cf8852109c2558545093122164f388850d0e278a442c8ed119e22142ca89e28db71b6c37084dd0a3a109a79bc14502593c8e34e8f5b211d3c361e386089e031b6c7d98dc50dbd044e08989ba9b4f1c146d3854708513b9613081de9db712c425b84249d6b31fc6608ea1895e43aa74ccf7902691f863f08c1e9d1b149415886e0824f0494093865e9d1312ac28e85608dbb0aac36e4cef8e0633bc38041bd837a186a742c2c5048938e62bc813094fb00e453e4e2d9e7646a2711c1c10559383e6b381e09c07070c0e3812c9c0307642138dd980fa037a6e2c445084d17a60a785e89b7715844828dc48bd33b442f48f6e9acb095c6b24db185e233a26bec82519063234232821d1c1e3a0a662c227198935ce03f80830a3e03d2116c1df03c204cc09a8225045a3de2689c571069e1702685c5130a8215820afc19702be05223abd0b30ead33e60fd905299db07cc11381de99ab08d43414cd39eaa122411a905300f602aa662c1f503bd3306119858d0d0532de0f1903103c12eae3dc880b1b592e6e30f861b0afa18da5b6c0db052f0b3c0f1424d852e0932544c52501e929f629180f4849b09343c547fb83fa1f860ef8fb903c11f1e212857507351e3620b877b191a41523c2c15d1ab91dce32f86570972098c34e44058082101402e8f488edf3d7c8208d0304ba15c434f47678ad63d8a3abc4ab1ec11c562eb90e08e1b144c25586b18a7a15821cdc39b0625192e6f8865c8c0300941ca83768b33133c2ea86ac8a5f0a2c16480dc87370c547c08426856f388c18941f1874a0c420d7cbc703222df207dc11500421c52068c191176d03360ff87f0809f045402780cd0b92176407d922713b9033602780cd011204dc08a81af01a2007c1f189dd135e489c89e81e78b9a27aa068c1af019a161c1ed81e701a226ba0f3d209009d06be08a804f01f627944ee8467224e180491340fb8436005c1758115056e2792068c0e90b3206ba027c2eb022a013c06885c90ad21ffc2b2871b0f5244ac8b291cf0bb2192c5a740d1809e4944175811501a207c400480fb03ce15dc5eb833b886a3c2a07dc33b01f6034219dc11505d607c46db911705d607c408a8ce90eda086c00b833a83e303440f889dd01f7086c2c383db07160e1c88784c1071a10d407d876d0f0204f420b89e70296079467941f181a2)))) (q (q (q (ReplayFast.packedGroup 6 0x242c106406f80de04fa488cf5121891cc66928730920303e4495478d8a7a14023c2c2c5059e036a169d26905a6036a39fc33524b11cc691f820705d11a267e58f36847708ec681406f801a01bc4b542fb8b1a056c114814880df212c03789e70aee082c6fc87fb13b200644ce8d1d01d226bc02a89e1051b11343258ee880df006403789d9046207ec68f81df1a3a359c0bd8f3680df0a3439889e3066a00644ce8e0513c218e417d878513d201bc34484250882194434f815b02591a262c684770cea1a7c0ad814880df0a3439889e3066a0bcc18b83550032267470289e10f0a27a417d8015130a3d1c09b878d0d1201bc22f84812546323c18e810b135e1e9c07c87391232092c48880970e7e06ac2e582191db901be2c686810cf610942148229046e3cdc2a08441040e01f42b082e900de00fa3c6c58d002a26147a3878d0d0219ec2128429045208dc79b8fd10a82110410389010ac201bc174478d802a26144ce84812546042c4d780f912591e16343846b043e334217dc16f051a1cc44f183350006000470289e1002a261496789df0f1e27ac2e692910da23f843d8845f08d60bec3c889e90c861634957907e8e631e147ba910103ca07ec00c820f255e27644ce89e908d61e3420b83310ef63afc7bb428d800600040c592cd003a006400a8143028e27744ce89851a0e276414689e30ae6357469281e51d3e066c4f285cb078e466c79287a90e6245c418f428da59a050c0a989e7028e341c4ec8015130a00644ce801d13ba05f40c582f30002163c19a8f911aa238144f289e103363d1c7e586e11a4a4b3c4ef878f250627ac14689af0da209dc4ac52cf87264a52966cf7513c6062c00e8015028627744c2812d066a08044858d5113ca065c0cd82e89aa30f1c6a852cb866a3a0a396c0f90e594b26122815905d14b1e0a38d068fc71f8c18f52c595ce1cbc5ee4231844608c26d5c5d31b563dfa961c3bf0052494c18a4d498abe3522123c7a90f7e091a7bfc0290ba63dfa960c6371eae18ca544c2a301ae2a226b2c29f1ac94afe29f83ff0ac14af625c869aa577151415b43d5869216042b88485065e44b41ea842881931ce43bf80c89a6715cc6994f7b858a04d47bd8132a48312d492051d98afe476286fd02121bd4486890841888ab176c22a830509da0e2295cc2dd05ca067a940c58525014ade2e68cb31076422a8bfc42b22fd4366213842509b6436295ac5491b6919ce27a8767250619cc1828327084519ce1cf83a3062610f42b0847f07b20cba2d1c25d0ce6168a134c5750cba05ac04181df04d2027c68d45a38b46350a959c1bb02ce0b7c0cf4ed98d0e3b643fb52b18baa135464e52af845208dc7e552ad8dde175c7f88fa50c5a3a52423c26502d91f663ec8846a5570c4418983ff20354aa60f785e085530aa4041508582ea4212951c01501d24a8c20f92a781ba49cc06f52a581d2375c00b927301b94a8e074928d0fe14a8630c927d1b193aa622f8ea906014a7e17282e704194a762e783930c394a6e1de85c6a533053c8a14f3f8f521e7418d8f3f05fd282619a8a08a2ab13e48d886ef22a94a0e27a928308514a5e0368040a52b0efc78746478c8e1e443d84839889620e2949c44b1d854a462e68c8ea51f11347614ecd9d9a0202946d0e901014a0e2b484f525054a2e2588080a51303a42024e61a00e0e941d98389063615a473052878a7e34dc187840107da4a1621284db1b3d4a0e3ab8426a0a30bbc1cc8fe08dd314cc37446dda0a21b74158c2b101094a0637785d70c2d490e2ed9242a4c7028c6f541b1895a0c8493140fd8362014c16080fc834b0b7417281a4a4ff11542b083a3061949f616a8700877310d420c83b906013e5e25685609ef30b147bc45b9839216e47cb41bd839606f293dc3511a7949e60148ca0855f0b8c15752778ad2195a93ac269097a02e2939c2c9022149c604c8fd0a4df146c203856080ef102c03b46e98cce1ba2936c6711c39019e1fe8066832b06545a7526b97a6188c5ea4d4f87fe353a157c2e505560abc09a8166a4d30a7c16382e8a4cf133c64e46b38efe331c41d81d5083619043595265887a158270fc5690ad6387a931c40106b135366a68388a4c3176492fc3a51b391f1e17691491d051d5622487c681fb1d5407e49d5939a27540f789b88cbf107c32f49ef93da0cd44f7525d84ee27aa92dc9ed13de0cd44f95259a2920c6a92bc2ef0fee323484483610635494e1c687f8a49f0f4c2b0524d801e112c5e5524b85de36da924c47f0ac1490e2708388a467003c73d41b7962a05d451e4067836e019a917c44b240d38ce27b8d771c02206a687ce2f01f2343a1eac53f0a2610f41ea85611a9a38ca06cccd3091247c406c8428a457150c2a484289e3b174478e4bab8ba20f0c5d58378a2af175c8ab522787fe0d3c18852178a8a0c441ff82b6a20710948818428a42b12ac2495213899e3282908c5cd0b9e2f9a906c07f010207942158de085fb0cd417e520787361092670c13b19c20c7a902c71d09c215823cdcfeb086a1e6a2d7c029001109f628985670ac2342c29f868323aa0cbc12e85af04f9480e8fd838707160c14386832ea3e747ec8f98cf4a3f70e7c1c351f38e1a0e2a8f8c23503c501de01d8076a3df0bac8f6c30323d7325c3d851e38ba632828dbc2ed236d) (ReplayFast.packedGroup 6 0x3f28e9c54723a54c3636585410d8d4c2e2d2856ca6130b1c74f4635838a18d2358c5150d6127fe0ea8ade939f26fc4ff814f139d452629f84e1079a158281fc3c70ba2452418f48318e9620c481f53078b1612141974e459c8a3eb2982d207260713ac2b0519d801a46728f8c23523e2122425493009c530ef47148e30a603077c214842524b21a0c2bf8650a5ff1bbc60f52fd8a7a12642ad850081d703ac13d80daa51b4a342124d0f8322343a97dc5db09e60e0a97cc3d9079a158425a90d8a5ef10247474f3d85d60cd430e8f3d0ac91e6e1c9879aa5eb12d493d52e58ab2176497247998f3e1d8c3cc8c8325e704f4166cf05228506ee1ca87f8828306ec1668140a5e313bc80352ef8af2473a976c0e9007d4bae27a838507b20f342138429254e12ac28f85609b5b16041a485710b7a12d489647e38fc636b225cc40709720d4a974c3d9079a406c9558e0b06294b9e2678cd6a01f0bb46db47298e52325c01a830301c6403a158c16b061e148473982b11a5934263338d089dcf155c2ad8ee687930c641f983c88ddb14cc37652e587be3e92971d0550f523eb2970c56706254b7e0a789e29a130afc68448438576210c12652dd8a421b7a35fc6bf1f654b6e20881cb0c6e15f431952d98ab2157c24a52d7804a327296ac39319394b4e2ed8382a5a31b0c7c752cf873e158222ac5db1e2607c4667840108a9484e9098d1ea59b053c89d525983c61a0433f85850951059e2e181c902cd47f617887b09ff306447fc51a985e246a28fdc44b084545b622484269f5b0bb42b24d21879a47ea489c20b0fea054c7d6865c89a747f44f24445866a4152116c22d137615a42b392591c3215d44ee89e313ce111426989eb0b9a1b4448986850c8a208c3f687631966000c090814f22e1244e2ba89e709a627ac36885cd088a15a42b38e1913c649644ee89130d0e27a42428d2107b63e32489c6450fda32cc45a88f505563c02269c5690ace49644ee8017130a15d44f38e1913c608b44dd929309e63e0c4d78c8708ea12144ce916d239627a434c80f912d6060c3438175122511162ba89e7045a26ec0f7844b13b2428422289ea845b15e44ed84d3001a08b44b551f98d0219f416591f8a54715c4917529183f237f270fc2e71c3a15ac2b48e1f0392170a92cccfb09820bb42ba89e709ea13cc4d789eb256e497422289d8a40f10a421390df88fe24c62218560888b11142258cfb240e109426085750ae2117c4f389e30b9a1fdc95b8c83104a09ac0f1820f1b96437c4f444458d420bb417882ef13ba27844ef8017089611144c28cfb084a44b44f384f509b6006c7b4848508ea278c4d786dd133a27a434c80f90da21a1c498524f8af2484e0fd90f99ef6077a86fcd1f03c626ec1078233101a272a480c6d112013f1e1c68f48888b3f1c72c89db05d611127e3c44d1f8e1d544ed4fc7884e13d44d784c12142121c4ce845f05d643e47e3801713093f1e81d8de704d6497410781e313b1111687c84251f0610a4215843f088a27ac27384f50ac226bc1e6801d1396479c4f285d121be15ac8f791c9071a3f1c4c250df879a10ac00b832f130a0cc486f51e78bb2161c197926f070d45c600e89caa2c713cc6cc50f9801e26ec862c44d041610942bb80830cba028493a465f8d7e197a838c2331aed419e2b3865c9fe30b7c17181f505153aa600690669ca3466c1e38e509cdf1324299841c8c4b173c31283910bd924be2608cc889a7134c2e6878f13d5134e2b989e305d61ffc3fb87b1191a325c269836d13b9134e94189af002e40844c2436d866a3aa4706422d8ae6278c175806f13960db44ce801b08f2277426989df0f1e27ac00985cd2326261411687a9085210947eb84e713ca1c747f844d386da267403789cb0002374c2e784c1045a10a21b6c06f1396003c4dd857313c615dc4f3800d12d6134c2e785cd0b96277c4f589e50f1e278421a804f13b207ec68f881b06da458c4ee436d935e02244f18567002e472c1b683db130a34646f889e91d8e03e4343892e89a7022403789cb001e26ec2b989e30aee279c006896b00063bac3ff85651b7e1c6c73790c513c242ec83a923108d213044ee89e921f2134c4d787f101d24a9410080810aae02e2269c4c10ad2375426989df13d641c41c583db0dc60ecc4f286230c0943e600789bb001a25ac00b898500de272c2bb856705e6000487c8ec724820ecc10785c7197e277c1ed89e4a1f311742ae91e6a18b01bc2b4800d12d600047a38429084a13042208dd313be139c2b090f9120a007c83fc3d1070d39be001806f1396003c4dd857313c61fdc412857713ce117c85d8c8f13c227742428e6f13d108b600789bb000608b48a4907e845b117c001822d13c21fdc40b8c8d05f20c746b5c01b13b908b600789bb091227a411689d900061ffc38d8cbb043a35ac792507f88be15cc2bb89e313ce383485d89dd090e27827f8c5130ac10ade20482b69ce315d47384f918a9249ca79bcf61085108b60fd822c9dff333c1d28edd8ad20e1a75fc39f203538d694483869ba317549094dc787ca493a66cc46919b238d26b3c15d02a535460ff81de9a4b10d48404cd188ca371c18f8eff0c7e37424dac5d71fe2187c0df919692b30e4c4da42ad855a347237ec6fd046e3e3a496c5cf13bd24ae41781489233)) (q (ReplayFast.packedGroup 6 0xf6c2c385d91cf61024380442d885a27821adc5570a7a0d6c1974e8796a6446c5f44e7b800e0f6c2c385d90c3236349be927c9a7f139c73d49bf937e10b61ed85d9070e001c1ed85870bb234fc197840719fe139c216926f21b21c063808fa49a7f001c1ed85870bb2121423f847519fe1ac420492a093a32f3469f8b1e937f0f6c67f9203000e0f6c2c385d90a2a26fc2778bc31a424dec70585611f4a0cbc23d8701a4fa1c0430c82e11d2926fe9018515000e161c27f854125ca4dec5e1496f844225bc71749ad84423ab44b7ce870cdd200e17591eb05fd1c5e2b083b10a7a0e0a003c3db0bb2001c1c344cb801a4ce21fdc96f001626fa003c3db0b0e4dfc8e5855723ca00742ec801707f60b7c1738007033e0cbc30c842d1d290fee4e88007a6fe472c23d845f07b644f42658587003641b4859808101c6005c8f2801d074a0e344ed878f0982001c4c289ad05d613040fd81ff1376003c1fd8ae720522c921fdc3fb1802463457643fb886a200c1fd4007800e1c5c0ff9383004e2c947f58b2aa7072a547f58a9a8e2f4e0c0138717151a2a540278a72a7072c745698b25009e2c5a003c00700024e0a4e8c3db227a161c00d937f23ca472c2ab801d0f1e0e9438e85d9065e10b47d292ad0dee1b0c12281e313a14e0e5708b1f20522a3a9c0c00f138527464ed89ad93b226b44ce804f13c126b64cd89d100aa26b29bfc58707b6132c00d906d227a42cc8f284e11d9941b6130906ca3cf28c40ba8a7e89970f6c2c391e705c642cc04184cb003602e2901c3db1f7d42ce2c383db1d8e176485951e787b6161c2ec937f1d8e42ce00d878f23ca480c1c390b309da11748f384971eae4ab29bfc3db227a176404180850996472c07a90270a460e0a9bec3db0a8233fa9bdc3490ae24ddc18953799ab606140e28618a6ef17641ed91f2a6eb05640ad82e8841305640ad8577247e08241745373872617ca942c57106211b5e36b86589f7b44247088fbca18f11943f94f878b9e431a1f5c5691f0e0fac9b89285084d4dc685984b30ac145ee915917a84bb113412e52c9a59204b28b0c22108d6458470642cd8ec61c6c0a782cd10194bce17587b10ffe1d6438d92f2a6df083c0ef536d8baa1ffa890c43508d244829b5c5690db61b128ccc8372332372a9b4c2ef005233a2870c029077e43829b3c45f1e210976213856f03c21afc12e513b829e088489d46db8db60aac6fe426983fe09a2816c1f9205938060f18e0103c14d96941922c9dfb11948934d0d832246246868efca6c703e42338096a6c34ae46ad535f882a0dca791c71b0ec64bca33acf050279097621281df0cb6097433a8f22a6bb159c8298235269d4d6e007870f00121eec345c79f0d154d661d4830e896312c43584da988161ac201dc03b1b511686205807082c315a42b5801902c21a4c340932d0b861256256849485f715ac0b085690d2616fc17d85a11eed3b9612d8ee4a6af112c226857aa6ab0194009917b01a601029a9c5691ce94d462ba85711f46157c3b750e38d0e438c335534f8dde340c820864f0cf9336694882e903ea08940ef494381f233624a0d0b3096624fe1f085609277176c6c74939874a3f0a49bc3df0ac118f649b863d127e19044a1463d8c7e18f44a04937927624e431d893698f7002c4b64abb8b96173463d45af8b5e2aea9a6c3ab061d4d2e1788bd0a6930e948d85347843a24329a2c5cf1e554d069a08b66a687202c30353418aee30ca486c90d1c294cfe17785cf0ffd2e5610d8b94a2a3133c8a8533d8af201ec1008d1b062548ee2e1923b0b7948e691c85bc835f06bc547528da51a021273dc4db0ac120c61c98e7b05fe10ac1988830a6771a142e25339873a008438447db805206443ed46658fce19926cac62b1b294cde2598d0aa66b28f4523827714b14cce1478291058a077a87cd0f903c13de62b981fb1a3e3f740ef8f79026934be07492a501ba15642a68f49065e33d469742fd866a0bf4755831c8c9f193c75046dd8a2e1b72169c2e105a5447e2b4911ea1c30bb48705029804e40a2325c4530c95479e1ed91e69c53174c714503f85da40fa728c2ed1ca1343e0138d0ea55b161495652b180564ac294ac02925294b2612c92c89b570f0c6d54bab80522eaa933c5d524cd3ad61198eb48e8f0bb43a34ad781122b5a98ec55926390f2629883c884d3116c13450b18b9e42c28cdc2ed233548162769204a22b163488a4fe584023f925b6c28116d93fd62c18ff49dcf3b9c95f533189ea33ea6a0c00f1a81353e28a8d4e8dd30afc37452278ae2489a7dcc20b1f713f8e0ff8fe282bf160c0af51dd8ade47727bcc2591ef11afe15286bea57f145495f526f896649ba16bc54f05ad3bee0078efa86c70bbc1b1508985da4222652c2ef1949400e17790028b570d2c2d5532f8d1e15bc32b82ab23b94cb634085470cf94cae207921ea6530ba47e581631c714c9e2338c8ea2430bc48904b95843e2e52992d2d90e1900e601c83b0a64715142a3861ea2a3454420e53218806187a98fc6ef1f1d4c762af92d90472124a945c4ab25154c6e23d8560a6330f8c89e4dbd9b7a047a38cc5310e314c5e94f8d1c961f2c3c10e8af6a48f491c3c5531580522ec2989c3bf23514c4672f8428a61f0b1c95c82888e33127c18c83f308e311c438c40fd8a72) (ReplayFast.packedGroup 6 0x308c0c48c4b1f820904623430d8d0e23d216bc4431bdd0906368868711ea1b6428e8521061d062617882ef037e2f740df934b08be0b5c18681bf090e12140c4847508fe13742b0801d04820f4c2eb85870ada0bbc1a291ab0af23f040b4830f081236347ce86e30316124c2488b088927124c47788d10b2a221a249c49310fe164444144938b2e164c466449185de31944b78b9e8483112c120418989ba06242b4922f0481123607c886d109a013443242b1868a0c4a120c2eb05de06fc5e04189861a11fc2428487037e0b5c17782eb08fa107c0c48fc923a61c1435c81e305ba0b7c9368241041a1df46198c3515f2302410f82b084830c340c4847f090a1c1416b82df08fa107c23a84871dd1062616b830d08fe121423e81bf04821b1c9a591ab061a11d4243845f05ae06fc242841f0efa3f0423f8561068a4d640c480b909ee020c1a29359053e03d4946418985de0b9c17186310312124c246825704be00742d48b0918ca12445cf8221111916a617785a9138205d451c8a69215e29122d4c893112a164c43d449385c60b9c0c4863105de318c6338b7314ce188c0ba8892891b0bbc31e848d09221a1c5ba817514d112465b8817514c9123647188b50c8223d2158c8bd117e18ec45d424185ae0c3423f848508fa11d42b08487037e0bbc1758e730dc21b6c16e82e505c6090415891ab04a230cc61a8af9181215cc10f8b6703de22ca158c2d7061a121423a869b083e06fc318848d068a0ac2246c2ef05d630bc6188c331e5e30d223ec47d1ce906fe18682d705e2176c2168493037e11fc24284f3200a11f68e98e5c837f0c3424981bf002e11f42ed8d210a720bc421682d709221294178848d14461a1c510448d85e2287223ec30d0bb6124c0df849105e210b469084a50c5e23bc23e85610a8a151c2a4848d227a237447b88750bf22b1c58680f9167d11f6178830d085a06fc2ed8d2105ae124c24884a50c5e23bc29c84e108be12b4255847d1b0e16a41788c7118d62c345bb90af003a2e922d4c623143914e6245931a89c331cc3118c6c894b16041a485712471124669084af0ac214f47b041bf89260c34178842d05ae0bac61c8c3b094a44f459c8539187a162c24891c3002e41bc57d8f69155a03e4270887510da19c443c85f90c0621cc43281bf0b5218c229cc30d002e14e433082f105d6129489e8b390926176c1868aad0cee2bec7b480f910ea12bc8e58ebd0e2d19de00d830c8a730bc417584a5227a2ce416b8c3b09260c343438c370b02005c8378aad09c2006c57d44e1811203e47b4886f0c7e18ec4338e7310ed1296195830c8927176c18684e109261b1417886cb08aa490c1d189fc8927148492143cb85da2f3a186c2f105da2f443c7833e85af0c3416b833f85da0bbc5e742d789260c3417782eb05ae2f041a48e7085af1b54186849305ae121431c82ef05d60cfc61791690892363c35b87731ce10cfe36a830d09260b5c24284870a8e1b8c22f83cb0e0a175c2b6801d067d0f2e36a830d09260b5c24284870dc60bbc175845f05be3d6c00e833f0ada1adc93b844917810cfe31c82ef05d615d49a08c3515f22e4c0a789ac85af12142a382ef05d60ca419285810b0e1c1416b82df05c20b547ad863102d630bc61882ef05d60bb431188cd10e622ac47788db094a14e41f98053067e0f2a249d2a1061b458c1864455885a492a186c30d0aea27f2186c5db0daa151c17882ed0ada19dc8b1903908aa2bfc52f830d09252bfe81c85db0ada1b542a38d21064a2bfc93f50398bb615b417582f105da0cb461246d58daa1d549a591630da930b62ba84548dab0bb417886d517a10c3617582ed05e230942ba80030ac612b425784ab061a195c8338d87071a1b3c0f2908516d51b5636a8aff895a05ac81c46d585de0bac17886d50aaa15642a28aff185a176c8e5871695ff4a8457f893a8dab1b549508c4193fa30fe1d192ce8dab0bbc17886d517b92bfe192816a8dab176c57f83830d8a0f3436a856095ff176c17582f109c215846908bc28d330bac372869915662bfa59ec48517852ace1758b3d187e31048c58ab2a6ff0a4444e44dd89ba39aa34cc58f0d0e1a6447b537b85de2f029a5c2ef05d62f02950c2ef05e22842925c48523a54826176934aa27f0bb41758bbea1e339ac2b0433f8f861ebc19f503985d60bc423a8bc29df3205c70887c69d7715e4917468b8b9e492a23dcebb193238c21edc7c10d1506b68cd83c71df1001e00d8006819b003c4cc4007a0720f6c0d68cff0982007423d842d05e2001c00b898513d626744e5804f0b9a27646649075239210ac4f380cd135d40e61ed8cff0982007423d842d000e003c4dd89eb133a272c02785cd13b241d473dc7fb13cd06b623d92091cf610b41ed8cff0982161c198832f08be44fc00b81ac9cf7005c0d683db0bb20e1c1c6870908f710b4209800707b6176423d89db1e2640e48788e7a88f717641ed8cff09de138c1c3847b13b539ee1ed85870bb24a849bd83871f4a0e8c23dc3db0b0e1764690937b1c161584197847b1cf541b6042906d01014df60068960a67310ac06452a1885a104c00383db0b0e17641978b1b19fe0e1c28a83b0a1d7078c0ef92ff21d619f2901c1e3053e077a8f5c175149d42ce5f886d117d93fae2e68bf09f4b15049724e7b800e))) (q (q (ReplayFast.packedGroup 6 0x19c7058c3f003a06d414e8d871a7a10de1788c13143a0d061fe816906810ff61788a1e86830bc44e186232236220a14ec06707b23afa0dcc2f118ea31bc63c8f2f18ed06d621e842280cf0bac00189fd1f062f32001c2f105d6158c4df8003178e019c001818905d606d43728bcc836b158c00182eb05e22f0c2428bca834f1a8c3d688e881cb1f1447840c19f82124a033c00305d60bb40338bbf0312000c17582f1137e2cf490e4067891a000c0c482eb05e20bb444c85b311f2019c47984092296071497b9229137e15f461586d11c7630a2033c189091a22642d988f900060bac17882ed00ce30ac61286d1185236640c4848d113216cc47c800305d60bb40338c2b0da61b441788c2500e622241bd8f81083e238446988e507ea1654250833d0faa10da033c48d113201cc44482eb05e226fc060837b1f02007447088d3002e16541fa82eb05da00ec42d83410f6a1e24392881900ce06d402583f110f206e40d340c18182062424688990b6623e4039888905d60bc4176853b11d600ec285885b07fa0e2c19088d30eae16544728341094210e2060c2f105d626fc0398189091a2264001856906fa0dfc47088eb0a5603041f88bc6818323ac2d988f905de366c0dc88630b2e00bc06088c9058e3bda060c29d0a160304821875101c9165e0c18f931ab512362b18003091a1ac400182eb05e22f0c524847f0b2d1ac62b4816f00e60bac0ba81311699123617882eb0ac626fc0018189091a05d45e68bc717862d34242921d17960cb437287d717921b447fd88f8891b000c2b1848d05d60bc45e18a490b2f11d44824563a27e000e1cf82f105da09045e88003060e48ba255d185164109061938003800612ac28d85610ac6165c1d2824121be4a82120c2ef05e20bb46218e71090209022cbc00308964824001851b075e158c29c82f1085a18bc25590df05e201cc5f4849302d63f022b1c0030a3612ac18592bb00e6158c86f8ff70a724a849bb91f30c6605ac70f456380060e6e17882ed1a09000e69e80031b0e01cc1cd801d0ac6405c21382ef05e22dbc62d8b9d14c6053c0ba818310f5158e1cd801d0006361c0c482ef05e2117c1d583130a7215d400d8563084e2dbc62d8b9d18be3174583911b2151158e29e84fb08ea1ac21cdc00305de0bc41768c43062615d4213824108ee1ac2001c3a50746000c21384f509623b32001cd3d07460e946c3838d00061ac47b081b18ad20c4a001c07305e20bb425781b100062daa0d8c4af00e60bc4216862f09262872001c2f105da000c2b18a5f189a05d4249862122961d744478597112901ce0d880730d320e6c2a2877310ce21041bd8426908301cc34c839b0a8a1dcc43381b1108212b46cf8d3f1cd5219e255893090830c3c0394773873601cc20083ff061e01cc1cd83ff080206c434c841f0eae1b9e2b48310873706240d880730d321b9c2af8557095a12ac213839b0aea43442b48f130ae2159c6c384770db60bb41c38701246e060c0ca85ad912e224444985ad0ee50e6e34c80730dce12ac1cd46e78d3201cc37387d38ad248ba3e2c8f90bf2237a373c1b100e61b9c1cf86b107151dce3b98c568f5b1a8c2fc88d88ee71b4462a46e780e61a64373922e87e317e41f8471785da060c0ca8891112616b450646e79dba06c236dc47508fe30fc37383830ad21b6a373c47f08ea30fc1e6832121be0c3a36dc47f08ea30fc36d834506211b6e23f8475187e34fc1c243839a4234fc1c146b986560c9c78986b78ad207c234cc2f113c116b60c485f90bf6226486a888a8a1b0d141cf9060892f0704420407385d60bc45e18073227e121c1758ae080e744fc17882eb167a0bac5e5818905d62f3404481b100e6072424b850d093215542ac853d24523d82286c073039206c42af9237245218dc2be85ad0ad9125e0e481b103120bac178842d243a48dc7248e4d0ab2157c208801d092e005c0d192eb0db501ce03989fc891b15542ac85570a7a1514877871687e317ec4584073a27e062435b921d011206c4175847500e61a6427a8381083e0dfc69f801707e23da4764848d26561e5400e81af1162227c451885d114a228437386e5094e143431d469988fe02240c486b90d311b561ee92ea8d730bac00e8017254e068c0d78da5116222a435188ae8d3302240d88699079a005c7b48ec9091a102c1c2469988fe11d42b0801701123da40c48dc5084e2acc744903d0ee501ce35b913f08fe11d40c4921d011206c400b86d5079a158469f90ef00e61ae476486988d731ae478d4699836234fc2b08dc50312487404482eb1ed22acc3b986e50d3221e442d88b1178a06bc024815d23ce060c44c477381123da41758b3b15621b4407c84271d1221da36ac1b1002e11d40448dc91ed23b24246838b1b520e1a246c6d5091a1b9447985fb11c112361758b3b091a2ac236ac2eb0da91b6e7b481af0dab228c42888b110ca1b940258ab08d73148c95346b7836219de003913e88731eb43e98438836306c49a5463b85de0bb43e241b1a542112c0d8430d85de062450d86d114323f041868a1283630cfc31d8349254211fc23a83450ac20c940d88487084e19c628c906c8c7b15d48e6851722d918ee19f8d871a7a00740b442d78ac20b5c248857106b116a61d490608923110c9a6424185da0bbc6228c4905d6) (ReplayFast.packedGroup 6 0x15a4187906101820bbc1788d2121e600cc2258c5b22362dba0d3c29d009217d40d383491ed50c365c181911529069e00180490bea0a741a0830d000601242fa829d068210340d3870d070a15141f7886700261252060c29d009217d400180c1003a0d6c20683410e1a005418690cf07090d6e00e829d009217d4001830f06b60c32060c29d000601242fa80c106b60d04206801d034f069c904435b862215a42b88c13070d030600e829d00060304186830e8183000c14e80490bea03041a0c3150ae23daa060c2ef05da0074060433d88960a72186c2ef05da0306060829c856713d41c28c870da90a769a5837b056644fa024c2ef05d6012414e8bc0858315641ad42b38cee0bac00e81ae853b012433b82eb178d02be25984ad084901260018049015e0a741cd818b24120a5c2ec830f062a159c213842509ce12b46cf8561081a186214ec04905da2f5214dc0031e9d0a5e26d8e6a835717641c38389079e34fa0c4c2ef05da0306178844b188502be19f8049815e000c12a8049068a0304184801b084a109c23f85610a324a32060c44b00060c52024c0030622000c8308255048206240c5804905de159c2b48575003a0c3c0b48295035618641979307018231820d5c3d303550a5622190df26224c14881832e84ab10f41a3830e8483090469083831a7e0f6487842418db610943738345034d062602482eb05e202bc0c489bf0db609046098f6b065d090636d856b1a4206e621281a7834e10a20d5c2ef1429062617789de8067000c1778881109e21ec0198a4c815f4a8417882eb137e2faa024ce6d000702bc0c480490356000c17781b90482285c2ba8449056106260dc8073031218e402481ab00061214120855d08121b647fb830c848309040d541b999d606ae175800326f5039628d9264815f000c9504071a0ce123432b40678a2a0a72024c2ef0796000e001806701ca0acc21484e7084a01246da834100a6102c849405380ca004c14b810c809301c417582f105da02bc1fb80af0566000c03380e51b6a029c21484e7084a49bc17882ed00a6235c43688cb0a6a0b04024849f10a6102c01d8d3f11223b6c25a81ab10be2374045825508da1f7465e8295053629f44304053815e0acc00180e51b6a029c21484e7084a49bc21b8053081621c44358d3f096a21d40dc835710e506e61f9849f05de0bac17685fb0b220f240dc833c815f0acc001806701ca36d4053842909ce109493783411f0601c417882ed1146229c432889f0a6a127c1fa804b10a2102c69f8edb096a2174456808b04aa02bc23643f585d60bc41768aab156e26fc9838ab10dfe2ad437288b085670d04033800301ca3e0c6da807105d60fd415989d105220ff221bc053009a21321fec2eb05e20bb4434889d1182014c1fbcaab003a10da159c3f50682019c00180e51f0636d403882eb05660a444e880891f6a0fdc45b82cf1fa50fde17882ed1192227446088c30c06199c2988d090fb211ca159c3f5000603946da8fb51f0601c417782eb05e2437408581091a32155415982dd059e274445b88c9118a230c33384d70dbe231a1fac07106f70bac176801713f50d06038913f002e0c1e00e82f105d626fc0d141b98f5e1f0a072c9fd00e3019c00182eb05e20e941cf8439137e33d431780e5060a0cbc2b5858b002e0e2c03881a708a230fc685854309da0ff4183834111e606e429d434185e2138429b834111c21b943118c6e868317e40258878860f214c42c85f910b5069e21e8d3e81cb10e4033800309560394273842281cb000c03383a5087212ac00b8cf505e20bac4df801d073e0394293862f05e22fa403881a307fa0d0418385430a9e069a1a0c2f115290c1e31181b991b621cc0258858834f23ac47288e711c223cc42d8507093a0fdc1f8863a81cb000c033843909560dec2a1838b073e10e400180670a160e9417882eb137e33d4317801d09560dec2a18be906821b8c18383a30ad6176c00d850f01ca1a0c33d82cf1fb208f43fd8e9881cb039474c900b1a85039637180e50cae06e40d383fc86f710e400b800300ce10e425586e30aa213b41bf8557073e0bc417589bf19ea18bc00e83a3074a2fa4038834107ea0dec072850f8b661b7c1558df687eb1b8c178858b0fae434485980e486f70bc41bd853a81cb0bc40728a1e86f7158c1fa88d506f621521fac5630a1e12741fa437b809621bc439850f093a0dea2b1c85711ae012c43843f58ac60fd446d45638ac60dec42c456380960fd4439453b958e2b343728aca87eb0bc4270837b11ae199c33188b91d9e23721bdc3f506f514de3118ac48a174b8419744ab987e382c19785672001124e2558bae891b0aac36f444f854e061221cc003241236d41d1839f074a47ec2258d3f1db63b321bdc5370bf218ea033c06700060dec21c91fb241110e6033837b00060bac17682f1085230921bec58b25f23e32033c06707b20dec1ff800306fa0dec03380030882108a21bc9bf035d0df62b0829d8a36108a033c01d07b231044fe855b00ce1a841ee83d905e20bac4df837d07fe0ecc70581b5182610dc2bc8d871f4e113c36c829d0b1615b214ec3fd0d420bc437f8a1d0926052c1788439053a2ea481e8ba688730bc4564903d15950a760c88ef30ed236fc8dc41b5a5ea1292033c3d905e20bac4df837b0006)) (q (ReplayFast.packedGroup 6 0x3cea3d6c00320750246001809086d3000c1b4479980063b8a07dc00301f51e5600190448f1b000c73c47898006473a1f3c00307cd1dce0018de68ed3000c8e4475d800641aa3abc00319251d4600190208e4b000c6c0471780063242389c0031f751c3e0018fe08e0f000c72d46ff80063b5a36fc0031b851b560018e408353000c0d446d380063baa35fc0031d8917de00185f68a5b000c29646b980061c1a358c0030e1d1a8e00187128d33000c3ff4677800632ca338c0030f61198e0018c8a8acb000c2b2465380061fda327c00319d1002600180088c9b000c6534647800632ea31ec0031b6d0236244808c8c77000c9ad4635841e18c62448d028c471fac3ce88308c07202c76045f9885633222f5c45b1ad9179e0d3844b19f63d2c212847f0a0117967fb88151b5a398a2f0c4491cb245b431e878c8b733c1409045b1856239da2c8c3350b2116b600185d50aca1efc6598cc723fa325c267839321623ca418c8eec8b2f48047d645938006175423291508b23495c30e45638726476a0a0c141065d15460b7894e8a77000c65845379b721da229ac1e5259914c621a83628a4f05d44a7436fa4422ca21b1d0ad06c640c41b78ccc8a33053c3cc90568a23173c21b450d844210da285c14f086d138621a85e089af087421b44958d1e16341198019222a4cb496c8495223e48e2259c4651df112ae8ac919a8183000c3ff87b101821d8c393842b0f9e450a24ec4352171126e0018fe10da20e347128648891b15e4105845b23ba244a243d24f1a3d11ce233821b19c911b67c58e82888715e492a8579198645fc741443fa252077a1fac68507e910e61718d1c886f000c6d7441180060e748f64235885210940f193010a8212a43778eca811b10a421291f1046a334c681808c8803000c79243fda2024c247ba43f78a3214021facc8d19060c747f3813c87e7000c32343f1841e35421f5c00322d632fa1e7c6f305d10f36001846521c90f2e21f832087930f0c2e3439b8ada1b04045438388be39621c0c5850dde3d7c25a808a86f70e2480c91d086b704f419a85e4867f0ffc710433d957e0cf463083bf18a50cf61e383c318890c1e10e8a9c85e3087410d8b0a85df150434142ed8a7a3e5a175c5cd17b50aae17082e505150a7614f828a8537000c678424181921daa0dfc30d17d5069613b8a7a82830cc4060c0031ddd029e2d8864e8067133c1a48311225a0e3421583771a2e3e7a001c2ef05d600cc0018bc0811b48ac765400380660bbc1768003179d022e33d917d0d05000e34c8003034d01ce2c5867b266e10a2019c0a705da0bc45e880170116000c060816d05e20bac4df8033037e0504039801d19ea068c0b4889b20c2207c1a3803305e20bac4df85b9115601cc45388a3014e000c00d8795070a217499b808d07e22c320a0c1bf01820bc417589bf006600740a081a310fa0904001816d05e20bac4df80a71cda18bc0c181a484830bc406080a70d7233d474341bf800603040b683d9064609020b6c345037d022e00e82f105d626fc0d18033011621f40a080c105e2029c0018e6d1d0d050606082f105d626fc05380330006207c71c850d1abe39b40d186350ca221f445588ad0b262872045c0c101160bc417589bf0066000c0a08259114239b40b681690382207c6fb888b0ca617ac45741bf8dce34820d2ce390349022e00185db070e022c00182f105d6029c191830f178506960c182f117d62d4c5f491eb1e3d030617882eb014e2f0a045c2f105d626fc00e81a30bb6000c1c48387229212dc019885d037e229c1ec83cd2362029c17582f10036042c432808b20362bea053c0030536005c7a7829d05e20bac14d89bf014e147406081a50dbd030614e865300060a6c1598189067a07840ef82a52179029e001829b05660624155833d00660aac14d82f105d626fc00182b3053a22bc18383cd07b20cac45388a10a2210a405384db070234fc432837d26e2126c25a84b70a6a1bfc44f88ad10ba0304458433d80660bac4e8937e860f0a740018307083e0e12183c033055622bc14d82f105d626fc001803311420cf445583070bd6222a19ec0030066179c450430782aa071419785810c610aae183829a853b0a6c17882eb137e005c76482f105d60a6c4df800303120acc7a7842709ce005c14e82ab0702006c08580331142228c43288af0bd6179c44588ab1d1e1044206885100960fd2155c03305d61afc7d981a5055622740f089d0853b000c1c3842705360f348538d3e85370bac1768bbf067a000c7df8003053a207c176833d1dfe06540c18385053633ac6b68e69061e1b747b585ac867b000c89f829700910c8686c84e7084d0a76225913e84ab0f3c49b40c18cc6022c1fc864c809333ac2258d9f061d00ce19f80c106420954019829d009217d4001833d052e0c3c18a8569084a367c789871686830c3c18a840107d50cfe12a833e867b0cf419040c181820c82192c3d1127d0c86904825580060a740d3801d00920bc400b830c834f069c6754241a0360c3a0d3c255089611fc243830f068a0c8419292070ce215820c4c2550481030614e8003202900ce001829d009217d401985b903924a143184033853a01242fa8003034e0c3c18885690ae2304c0198387031100ce14e8003034e0c4402485f50ae218c431781c50822) (q (ReplayFast.packedGroup 6 0x31447c88cd12d646c41c6913d09f227741ec801b254e038c4c280210d621cac0ba803491f323e4005896491f328f453d802111f103ee10d80fa923f2b848c48bc6921b0a1c486854b0d9924366bb82871bd6038247ccb21000e1d7459440a389f235dc14380a301c123de53d8ea9147923c6010800891a32d3c0038b569187006c56c48739f5a1d1e66587a908ca42622ffd35d2081031606289ba89b3176c26c8387071613b448244d987c20c944829242818b0314459433b952a247c5f5411fa11a167a062c11f018a0cec00985db09b226722fec9e91b22178c4f344d98e8e086c23391270e361e0c09e811b082d0cee06285fd023e176c19d83a51e260e241d984c119be337422f85db1e2622ec6c783b3118a278c4f4814f130a279c420890d20fa279219dc0c5023e23cc2ed833b25be426c2ff8a8f11a22f2c013858509b117fe4f1898520be44d226cc8730a5903162fe811f0bb6230c886811f1186276406289db08ce278c19a92451c0a083c6a889e6818b276c00784670bb603144f48d9120c6279a062c4671dfa088484f85650e7a1c6c80f8097190220ac062818b0cde337c37185ff076613644f248c39186236e009899c9187047c2fe88c3074a176c78983890766130466f88bb1b1e23144f189e913b2331446d871b101a083c96881e291b713043d587d106360cc471b48c391b6047c47988f111ee230c54748f78bb623d689a89e291b70cec08f44d98afa187a19dc5db11e623c477e88db0bb60cec26c48f3801e276a478d05f1309230e01388c3175923be2e58a528bfb25ac2fe88b291b305d438b45fd823e23642fe48eb9f860f8c95648d98016008c6d887610bb623ac0058023203e23622fec96b023e23bc4788023001617f2478c78f178523be08f89db0bb6002c011901f1dfa36c43b0833b09b223ae96f8ff29187230c5e248e98b0a4d3a473c3c7108123960f2936f101914d6107853489e713cc67d48e39e0a1dca470c14f1fe5237e91a8e111d052376782884e91b7276c46ccffd1dfa27a22fec5fd13c1235e22f842b1f4123562c288728bfb13cc213842b0852117c6d985fd2061234e5d98bef214a2fb22fec3b3071a4bea1a3cbb317de482c5f543078856109a08fc9dd023e472c183800f068d17e618784c10bf10d1e4ed83a5068e11441874307860e277400b8007130a234c4f2430793ba005c08f85db118a276c45989dd060e005c2ed8e3b0bfa002419d89e6860f047c4ee88b3002e176c2b390350b02162c00392df11aa2fcc54c8027060d23564c288d38842278a468cbc7151e10845e248bd8ae244b497491f2823f23344ee88bd002e232c00388b30bb636c43b6811f13b624ec4f391ab13c64b7c427813d03ca07bc10788d1210d047e45989dd002e232c00480070bb60cec4f38c9b13c64b7c468811e917b277400b88bd119b002c4b548bd916627742c088cb13c64b7c6d8884f0eda079409e820f130a162c00381df11990c1e09b8db10eda3c2409e81af117a23341838a8c91a3053c2108db114a605d477a411f801e232c6d8876123ce047a466c14f084236c45fe8bb70eda3aba465c023004e28c2464c14f117b003c45e48c78b961a62462c3a51e260e242b8903285b70b6c5e988c3829e22f66d8884f0eda19d245dc8bb117923060098ae2917f36c43b68bd3029e3abc5ec48bd8ace32541d28d4d1e2522ee2b38c95199e3c4c6c289409173009c3ae48b7802e2a52210c02707cd0fae01383ea865313cc45b85db0716406419483d9084122de23a9132916b009c81846c58bb640642bf837b07621b2c362855505964092459c78f13c111568508f8309e6176c680847f08a91476007800b149111f65e8800717d5115623e851d0d96115436248b184421dca457d081165d22b60a7886903c522ae0c88baa90c3174c43048a98ad6331c71548898ba62222152d1951b321f7c1528fb2914f188499d489d9b322274788488988ca2222452c0251479228e00789b283530f0c0d448118d36204413181de9143087c200459788ce165a44fc44b084a33ec44ec45f098238a244dc21f0c9922667298fac912f087c44ac1ef0801220e2e788831659224e0f7884e912300a4345488f872a4b5a446cd791941222e6d98d790e9522264378e30910f00a431e43c980520f2212ec1ff04b9220e5938815165522066a9865290ff00a41ed487d877a1cfa43dc3bd1ba121e6107840090ef130467d48758aea3442439cc83191a1bbc2eb813d0276083c0c58d031cfa187a35ec57508b607fc35e87de87ef112c67d8f55084a4a3424083f690e31d8c34c486f991a194a436c755090a3404212843d10ca3b2a435c191053521a6107843690cf08d4901847721d521962a0808a90c70e04212474b86f21eec35845eb8bd6116c99792dd0e9521861de91a890bf39548cd485da3f2078a42dc7a300023b4a42ccc970ce10f6e00483da858312146809103084a0b04765485780121e7a3d8c1750f6121560f2895090a7180c32948518ba62ca2001c00326d91cfe001873e909f000c716484d8006438a420c0031ff1206600191788b5f000c2d740bf800602fa40ac00321c91ffe001911c8fef000c97747d980064ada3eac0031db11f3e0018f1c8f8b000c6ff47c38006464a3dac00320511ec600191808227000c08947af8006) (ReplayFast.packedGroup 6 0x161c4798e43003627642fbc9e313ce451c4ce433b85b6175c19d822686f7003c5d64347844e0dec16d83470dde16142eb842d0bee21d42e792df198a21a47c745f791e6089a266c00f17810dee11382db085a0d1c4f48227001e13444ed85d7000227742c38d8f25be278c4f385cf195633246ef87d4868f175c19dc00f2096276a16dc42d13ca0b0e268917303220f0c2e987b90f7e36ac40585f70c0d089e1bd8a95044e0d1c16d803506f62f7455e833b0a5a19843508bb317d21334161433b97ba2af419d46038b9e20c219dcfdb08be1a8c3bf86610d422ecc16186ef1a0647641078e1517d90b0e8708fdb093e14b4671901f10260efc90c8beb202645740c882c2844f0d1c16d803506f62f7455e834317d23f6c22f8abd0a5a320c80f8813062e15fc19d85d70dde340c8ec820f044e08bc640818b2502187c314862b07da0ba42aa8dfd1ce63f7a19dc57f1fb6117c1df921906762fac57381910c121b8c66a44c7848e15921a3c60305b600d41bd8bdd157a14b4641834717d22ecc3848bee868f2af41a342c380ae18241fc84c705850d1e1df86a30efe0d1c2eb857d11a6363c2e3c5c717850d1e2968c83068d180e01a837b157a180c3994757829e1d843b688e502411cce1a18be88c070b6c01a837b17ba2af430147238bae412a301d01f0f82204c7ed83bf17de180c2eb904b1786158e2e785628c0748645f581911e860faa1bdc2db006a0dec54985cf00564222266c14f11a90dee01a82db20be1f041bd89de87730f1c0c8860286f70efc9a243438c9e0d0a16dc03505b62af401a868b17b90d0e3b684cc85b700d416d8a93006a4324015863c85b70d0c01a83b905b600d41bd80270d150dee0138db10eda2f7c0a7842117c20dec266884f0b0e2ec40f78e4317c50dee1bd8bc117620154375c01b15c90b6e5e7802700121f048b98bd50bae1c8c16d8baf117e2f4c43a814f11262f5a1dcc0350dd60ee4399802700121f0464f89da877300d41dc801b225a10ac2b880270eba2b943a289431b122f921dcc0350b02009c3518cc70d72325c5e0875717c610d41dc875d2062106c00d8be1071a13042028ae51d1a250c38a8be48eaf009c64d875d0e891bae01380090f821d5c5e791730ae21baa3abcbcf0e47009c00487c1193e2efa266c14f0e450dee0138bdf11922f021a1c9e1068600d451884cd15250d0e1a1803506f61d5c3af896b1b621d842668ff30f97053c5ef475f8ae200243e090cd0ebe294c2668be08ebf45cc4ef4757868600d43ab837b1b621d8452584cd11c231123abc37b00121f042b88bcf22ce45cc2668a608e67400c215912c8e47237409e4709829e3aba1f3c3e717bd1bae8b38bd4899b0e643ab43dd8ba618f21a1c34313b50ede2e9886a86870f7401a837b0ebe1f2c51a8a6326d20e4c2e786a300121d8445a87090e721f04215833109420ddc6ba84cd098e0ecc1db83c30e4629bc39985870686006c19781e51476117c37580828f9700d41bd80090f82327c526475f885a27841ca87578b9e32922fec21d24163abc65a8e970cde0534421442d806a277a1eec03507ba2f421a1d29906850f761bd80090f82327c5e7437b8056009c51941cd84361dca01ac78f006903162ed842d19361152051c57106a207c2031c00d0c7900d64f089bb006a028c8d883a5227a0ecc062837b2632004c0e68ae100c62f1a0e6c01308c607321bdd1b1074a276c1b791b1071a44f41d98ed10bb626144ec89e30bfa178c23289e71ca23d5c4f240c5806a028c8d883a5227a0dec1ee8bbf002644f41ee846301890dee01a80a31ad60dbc8d883a506f62efc5478bad000e247c317cee110310dee6b580a306de13e489e8035018a0f6495241cd93b206de027899c816f2ccc0038b3480bb1a1433f4035937600d4051801306f644f41d9931900ba294c51b80638b9646a202ec37b014646c40db8035227a0f8461f818307a20ecc23184f9263204dc005901b002649ec031806100ba05a496f862f01c207341358df3016e020c0f281210eb61d7c646877f222627fa395c401023610da0dbc035014644f48d884f907660dec23189db071a003c76985db13c627640db85fd13ce1b1610e8cd086f700d41bd80a288c713e489e828708c50dee89e83dd13b906de2ed86c51c750316571804f175d028e06289ae806b25ac01a81b701461cac89e83b300160c5c6d987cb08ca0cc48d883a3227a0ffc27c89e902d6455485a9004814706dc8d8913d09f2028c01a837b0e5700844c2437b80160ecc1bd89e30f960cd44ed437b80160ecc6d9846507fe0c5c2ed83b106f615541f78f570e2a30042f18bca836f002c01a80c514f600843d78761036e2c7c00585db1fe61d740a78b2920962c9a0dbc00b14f60084004879f234223dc2e5843512362ca45958f57164d028e01a81b706de028c0108a8c86df13e489e85db0e55028e89e83b309f2002c2ed8db308ce0dbc05189d88e57028c486436f921a2b7a0dbc36f001600d406285db163a29ec01080090f561cac5699113078e2ca40db904b0eae2c9a395c0350016031453d802100121f443d587af0ec206dc7f98717029e079459390530ae2237c596436f801600d40628b1f163a29ec01087af00121d843b6879f11ee06dc21a894f12362cac0f28b271eae077c107836e806b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x400788e50112277c948822713b6227c917844b0ace10944f389e50cbe27a4662847710ce0d1c05c81d90105168e0e689e08a6b1bac5e7442d89a209066648e27193907360e6842d031e02a428888e5002626742fb821b08ce44ac22d82408a231a2c05441cd91e614440e6842d0152218c449451191ca073494e88e5029e07342168607117d0736216818f015200d40e68bdf22561db45e080170f5245945e7442d93b214d446e818f015200d44ef85a313c6053c00b89dd13ce197c4f488610a2227921a1c18f085a0d0c4f1453593b217f447288f306870d0c01585348bfb237401a85fd099a239401a87570f5245945e048e5831e278a470c01315bd237646d80a891a7004c5744535935e206c29a8d76839b00d40e68ae49193006c57448bf815222d600b88c09153086c39548538ba62f1a264c5d3077a214a0c7c4c9031e3b0c2159293251e22a44ed92a913cd22a60c784c91c662762445d19f01910fd61b4836a831f27841fa80a90026005c01a82f313be27744ce8861031d0fd647980a9006a0fd44454893977e224c1b5862291270da4311c01315c10fd64ed89df0d1627841b1843513ce15bc2e783f50aca198c31189e89117276c4f084c9085a276440d81ff0a62279a437c4f1020e0372270c017175d132627089e1254623cc2648571245e13844f044c993b626bc216802b07b61322434c0231499132601a89af09c213245ee4863802e02a23c3c0090f820e543008eb320611a2e00b89dc8bfb00d40548017179d138601a89af01521384007800113be1344009801713ba26742338e29031d138601a89af13be1326015868a839b004c054418f93ca1c8c4ed411b88ce3f6a054c98510c607344d785c70152046c41889e08237002c9498a4e81531a8427085c7099200d40e689af0236218c4ef818f0bfa0c5c09b92df003e27a41db89e50a2e02a405088e9010d17f600586a1149a063c5288a57029e0edc529851191aa173c32944c989c2218c08d803513be132496f89e913ba0edc00d89e50bee175c43a44c9843a4b7c288418f877e11948638cdf0f4e1eac264877f10521c6c2fe411b8b8e138401a81cd10d2218c08d92a313c1046e2b8811b0f0e15c44f48d89208217244f282472335046e08d88df0f52063a435c5cf178121a64348863006a277414a89e090d3218c2e3800b039a26bc43489dd1cda44b400d851b12d60ea42c089e90a72406c2788d2e90d313842e3800b039a26bc08d89dd0b0244b400d842b0832106c75b845f098234bc4b1486391e6171a1fac465043a191c3298677110209ac45483f48f0f15c45f2857f1b1217243a2827983220f1c429418f843a1a843b687811d5e320474b8cb503d605340c782790f0e09322e3c5c71309099e133867c906303a427b8ea51e6a375c0528f908f731fc47408dd683a703dc0e942f5877e00a41b1800921c23f6c3e082f526bd13864ec8985006a07344d78d77041e13843dc814f027a1c6c005933f050e35dc4188a4c8f7307344d784e100161ee41438d77106229423dcc4e1006a07344d78d77041e23cc2b8916722de1ee42b8916713c920c67258c1709e2498a270c4e110622a342708831006a22445d84831806a07344d7881b03ca218c864883090c700d40e689af103607946bb820f259a22445ef484380362a82418ca97029e21c409047f38bae1bbc8d2834689c3138454685c7912210b2270c42d130a00d40e689af1c660a1c01484e1077e1fcc2eb904b0b8e1f7c94883470b9e204c60085311795204e43790c689c307344d78d77103638cc143881309c2175c12b813710622f42270c8130bae07344d7828710361f7c74e86f70dde175c825881b1aee095c0f28137048a006c5eb84e1177d20c664d8e9d0dee1bbc6444813806a1fce8b788868f73206465f42db8afe0b6a3b7c3bd23c5197e23590ae8c6b26449a38992839b07344c245b1877a174c44542279b323c4412e87df03fe197a0e6c227006a16c44ef863111e60732318c44b19f61094260845f0b9e2a022d8c1cd044e002c479844b13ba16c44b545ab8b564c1a2f4c44b0b63399c1d48e7687cf121443141cd804e089c01a85b1039a18d42968c8300121eac351877f07ce0efc3f9888b08be174c2128f1119d618c41c0876f043a28a42f48a028edf203470a8a268c6328942f48a0087cf14b464183e7142628540a7912b101a3abc4d2820f0c62286231ad2a3004e00d439989de839b16c411381cd004e14b4641863513c644ac3afc01b133918d6013852d1906282c0a7842122563abc09e8a0d134618d450741cd8b62089c01a92a3004e1a8c3bf873303991d766e39306839b281c00d89a5039a3cc422f8f11142d16c601a82270eba276401385b08ebb4a8c4ef80270e670f6c4ed45b18686278a224c5d313c90a562c0857107aa0d242d88449087a179414a84091cd91c262eb86ef0b0a4c8494046c78786343235ed20b15dd17a60a783bf066a17a46de90ca8c130f0c687460784361442113c2271309168e7f186bd1aa205ac2d18d8e85b71a3c8ec8dcf0cf90b0e2e987f8844f278411382db085a13441df8cdf058600d4479831719ba117c4f289e90a2f175c82088750ede35249a8411b8fa21e0c3e48c831d5e046c74b43478dde175c8ab833b8d8e145c37042db85b60d1c113833b13ba) (ReplayFast.packedGroup 6 0x10949468ecd08ea409c17180b88e9f01cc2f480c88d3f1b84364451f924a0bdc4914505981e2cc46058b8f0442483a275cb1f172a03e448a44df9ed204fe86e8428819326144ed80c9126e01cc1cd801b13b2173c09f899d0d4226bc36389e50b0e33f4422857313d2278c15d89e6827f01bc4e540c980e60e6c418853680e704fc1ae80c907aa162c00d8485084a0074680844709be0ac48818ecb0ae64c1c2ac854100e61a0c2dd8505026601d403e84eb075a0102275c0c906ba0f5429b839a89bf03241ae83d507361bfc29b413f86ba03241ea839b027e25821eac58b07aa0ac42c584850eaa0f5400d8d01084a137c275843d0a3e022c1a293071b8e1c0c7c682df0d3d04fe1cd813f140a25041fd80c90b16006c242800106ba3d1c00e8d0106ce1bfc4d782b10a020b442a08683041e1d3c3e78afc8dff121421284411a02006c1ae80e909d6147c37f92890082103c98346ff890a162c0334635843a178621b8f030801032600d80c886cf385c4dc40c9819229cc31a85e101921bfc4c383670fed1bfe06488e48c6b178406486351306261c37f899492a34df44c44635873601bc54745e181920e6c1ae893f11ca258422581a712a244b41c689af0bc2258c87e8635130d258e9588a8292c326040078988927f2604005896091cb00744c140c981922672454c21d011d032606489d88e5700344b640c9819227aa076c21b0e5615e4047844b202a03b43f78cad267a0202395ca05001a25ea064d171019217543fb86ff8baa1bfc2bb87888dff175410d84370802052c0f2812d13ce276c0b788e48b6b113437f453792d600344ed437b803a2df2064c39b0192267c1bd8ad9243626a41f2c21d0e550dee00e899a81930e6c2da893f01920dec5af8b6316c20f0c0c885371c5d0dee064837b019231ec5dd89f50786254468789ae8193250c45483e5043603224a8c44b0fe243ec87484248193112c212845f019219da454c5cf1151250e4dd8891801e224249fc39b127e16d44a08001184227d41e19253034d25061bd8b4a927f0e6c49f89eb13d2175410f801d0eaa2754200493f92761a2e00e8e168b6b0e6c49b868b127e26f43aa80e513ee27e42da89f2927f26ec3aa80e5127e28ac8a38a2c927f086c2ea872a8d171a2c00e89cc8d171a2c49dc01d16851a2e4f589370eaa1a2c00e89d68d1700742ea868a926f0e6c09f889191e62d3209fc13f07351d3e07c827709aa1d3a14ac2950c1915ee0fd92c903bd0e6e4488984852b12142c58429084a1fec2bd82950af210f41cd457b8ff63de42bd493182663dcc09a460d9ef2183248fd171026e23e60fd8d1f003623e248ec2b103f6347c06b8d1c86130f5418449138f862f32486c1fb1a3e23e60ef82c5048a0b8c772828f010e3f6235ec6bd15d5216642c83008ebb0214309c1331c4604d2201c2011ab90f4e05489ba84fb161c67e84851a02100c21283d3088209f2306c4851a02162c15884eb10d90c262c58309245d174e2ea8bcc8b6b08842ea850a8b571754602452197ee053c9798bca835306a40c88afc880f11fc95280e906563d6483643e58ba617545bc42b78baa2d720dac2b70bca06d41f28cf48613121468084250562137c21e83090eb90b46168856d090a34042128513080e351c6e3860d0d2216f2203cd01090a1094983834b266e01cc34185b50a0a465c30d42d1890a340421285130806351c6e3869124824754168861316d1100e6808485084a144c2d543e588060f92001c7fd000503962f2912d01ca18a4290406780ce101a072c5e50c52039247bc6d126e523961c9870e880f0eb420383ff065d2376012802914611b060148a8e8af70f9c24284251a02162c220808b0d8212a42b68d1f0af50f9e24284250b16175c67e83e70fae4d5a45fc5cf072647ba436c425198a3c44220869f1f62022a160c425237a0cba158c86d058103b622580ed20020ac49248424914b087c3b9489780362bc2146c5d517f1080e2b9820b04060a32449c01b15b51d5e34d923a8e1b058c1a6437d800e0df2152c6ef0ead03b62ad80ec84bb09741524411801a1042038c56700e106d62af81b482c308a40b046fd8b1a1bf2169c2df05a509f6386827c8bcb16042f24521887a437a287c5210a1d00e6291803890cf496421440c58826031206cc02b1149023606c808c87f735041fd4863883e4c92339c6730565210612e9194902b15cc7fa446388c60dba0b6c39f02d902a608c80a88e53003439447578b0a26d239dc57320b11bfe2bb89128dfb0b7c37e468b912e2e2232fcf6f0e950ade1ea85810eaa179423f83490ae20adc73643e58b0217942528e4905ce1a6a072ccf51cda0f94072912c83532c0457e81a91605181e0ba905081db03b47a2451f8ac2137c211851f254d17f630c927d0c2917de2ac891c8b4700ac268874a85770874200864d102a213421b81ed03d20aec29981511a8914460548b5088b30f0c42041cd96a602a605488e4831f081468d40a98b4607340c780a911b6003c8a3834393b648bc2ba89e6839b23940548013133a00d44ef818f22561db439d821b259a0794061816f029e1bfc8a381cd015200d40158025135e0d0c752845f012e03dc79a80e9251e29521a1cbed149e1fc4976882708b2116c03683ac831f276428888dd031e00d42d18e330686)) (q (ReplayFast.packedGroup 6 0x15a43c48b16844303e416089050602147c110821f13990dee59b8b19016e088406886e5128d0ca62bb8009105a087c31e8b2b1b962aea160c0f905820034180c8a511622dea160c291266a290c49042b3861236d41849283056613d4016847508fe24149538427056301f430941b9835e022412181a3052206e44e8900d1ed225344a28667129509160108a3c81cb039418441b5890a3e0a072c0e5036906e60d181af0cc213ac28241b5800e104c22a40e58612176c01683290fad031610082e8812310ac42b830080cf00344b9402d805a0394048802d01ca06d4054802d00ce0f5450c81b5015200b41ea80c5036a019c00d8ae50152088490887cb086d06d601682b101cb05b436d81b8818b03143aa80e4818b1d540da40738db606247c183a302da0df49838305064100b64c28309018a00d4039802d000e09144e382958b16121468082950701091618480c500e6230c01a89c9062e097446840c5927601ce016830900e60914062829500360b04448899d000e0dec59688b917f90dee1108007068a09744f24345965e0fac5ff42c1805a0c24039824505820dea122c2950b02006c00384f505664a0c00e8427085211d423f92a724de48ec03e8e0110221a5c0ef828104890a560628581090a340421284db06fa4c1c763829485830314003801d23fe461c58b4073805a0c24039834507ce0b041cd84f51a023d8c2e485208737003c003839b17fa2fdc2108b2c85830f9c1a2800f003a01cc18482c109ea34045c542c197162c5c2c584851a021d4426d879f06fa0b021f3c02d061201cc00e834507ce01cc00e83451126225c464802d0612001c0a792f30ba209f21f3c0890cc2003c0038407084609741108bf3259a053c1f344cd89ea3d8a211c00723fe1a643a88b1709ea0acc213838d085647ba203c6610112003c5fc8b8d029e44ec1f3c1e503be0784162824505c60a3c27a8f630b924bca1cdc58b090a34041c0c4e710d90d1600e80730612001c0d78bcd16fa2f1c5e28f090ba22062158c067056100b601680070613019c4ef42b1803a2e020d3c1910ba20a6a0a0c25d177502460338b50805b02445db8091151a02445a58091003a00b40398bbd034e2eb400785d1056205044d842b18ba21da214ac34b1a7d069e5de8b8f001e17440d381411631024600e802d00e60c5c04888d114fe2d745a181a91185024604889e484fb006c57541a58ba206943cc42758efe19da048c0911309050627a82b3071a0c1c7994091803a00b403982750122050427a8d01003609f456d87cf043a26a213ec2b3071a13d468081a90ba22e2c3298f330dca087c412842b0cde117c2114141801e174400d81410d321c4c4cb41418ba209f42c584851a02109426d842b06fa050213ec27d004e2b5c3e78b1684fb17448d040918036268413a802d012213d4680801d179609745be409184ea007413e801b134206bc58f8b7d004e024213ec27d0036268213ec68b114606446ac427580e627aa126c4f51b3103ee95e85be819f174444d402d84ea0934033802d003a01cc4c58067019e2f8403380fb0ba21a6431e871b0042462452240fb974631a407d8a6a805b019c5a8802d04eb019c4f8425d84421f3a016c02d049b019c375402d805e00740398067099a09745438ac31582086c2e884010c9a18f421b827704ea00b40a6824c84bb01cc00e806717ce2e045f081a984361f3a0d3c5d10ea21a62078c0271525033e5208a5d00162d9a039c01d00e61e3c03385c7170101ce3c78067003a14445a3800f1725019e1ae807300ce033c0d4801b01e21d5418480e50b0e48bc22581a719f6179c2b48425251a353c6d087010812035c30a861103c506a61ae839b019e03c400081a719f60e342608f87193903c6067806700362112067c07306ba24dc0788587019e006c909891f0ae633b448e8d0081e301cc49b835d019e183448f40cf80e638cc49b807300ce006c74881fb09ba077c07a8fd91a39032e1a285a880cf0d7403385e90896069c67d85e7084a43ec1d484b080cf01cc1cd835d019e161c00d8f47003a019c1138937242607ec68f890d0ad215cc0ef826b05064a44719820f048a15ec7728acf010601fc22080e31b8e187c37186c30852117c06590c913262644426898c8197077c107899d1106000407c87490195019e03980cf0b0e006c7a3835d090a1bfc2128f110882371c98381a905620d2c0338f4900fa03c499981e083531214212827d0701033e039835d003a06a40fd90db052a01cc68f81fb03be0b14135921300360e6c3fd88f9048a369c71993531dca130403f80e3130a000412e874d019e2c7c1e48b2884bb1ef47bf89e4835300741cd896106ce006c0d48d010dfe13044d7825d001e26843968a0084bb266439689c483530e6c039801d12c2006c1b381a9135e38cc12e84290982276c00789c5138e22ac4e4425d80360cb420341a986ce097400780a90352280c3048a0084bb26644e28609138d089e113825c85a301bc4ed40c98e5627b2039c3e700e6032400d91c5003a340416889cd130e13044cf89f50e5a26c21f3c0730192006c8e2839b1072007468084c105a226744c2800107ce21441ae89b3136e25648c143e78002272c3638dd314010b4600e858b00360b441f340c980e6032400d874f108b1374949844b19f6) (ReplayFast.packedGroup 6 0x13443b78cdf13ca27a49a285170f7a49747a041938016003c4ed896b03260d044f3419380ae1ffc4f54057874a176c2798f13071227841d984c100323dc44ce4055930a212c10989af00ae015401381930c76277a0c9c7130f82064c39688570eaa2f320c9c193049609b43f189da84db1d545e3424b804e22720c9cbc104961f8c5f040c7a37e3eb202bc84b042626bc1b989e7004e07bc427814b1de21e0470a820f195e14b467189df077e16c40c985890292062c02b80c719ad064e77887811c2a009c0f7884f04921c5c0d98caf04da09cc09b878b0ef2064c397801915d50dce10989af06e61c4c3e889e713c2457c4ef43739096084c4d7843b0b12276c7788781004e128c0f78e15109e083c00c814b0292062c962837313bd128e0138be306e62fb221dc02722de18f2109c9af1096084c02a43838b12469a125c027070611fa109cef10f02084c12589db0e2610ec4f285890bb238ec47a443b804e4d9c23f424b9de21e043aa821393ce32bc3c7925c80ab26bc10989e10032267402a89da842726bc00c884b05e6084a10cc5db1189084e01386a30e723bc43c0899d13c203e43e6846726c6086410980930876128c0f78caf04961c5c427826d0e8620ca436c56b117521a6574866d15e110ee01386a30e7203e48c8843b0f9913160f789e68877119c262843b0125218e2e5866690b3119c7284373877e417c3e0900309a210ac1b9911121c1215e1df8f5c90a30b24345438fa1f60e3c3f8484d8bb223120c7c45b02d61fc40c790fa906706cc41943eb81d21d541f54845a44a18f241cc0dd256a4a9a40cc811069a10e60c090ed087120461739316900312ec1ac47e58ffe2c92391c7e30a2f1bbc2eb858d0e46006428b856d220a4b649a98fa31a9240aa3f1c5891c851f3e3f884b7010d1f2e007800b14b51f162d78bd48f0f13e489e80dd0a9a4a9a3afc02d13b91d3e00c8ae28e9b300c2e88bfa8e93162467e472d8eaa2f02395c00b12e919be33788250ca51bfe1de88008c7f119485c84010c7e220236dc4650fc91b1e2e589e48d63172c5944697805610b2120c4cf04811a5614782a385463472348c02b10d11a2e145829f087119ce9a186528ccf119c33b91a9198e386a07dc0fb0b810f962b783e48c2330fc1c343518abe1a441a8923883a711a408481d3231917e619185f887d7112c1f58cac8c1b0e8483f460988d63942264c191099117a621a84108bcf119481f45c7877a466c3df90b08b531d1c3e1457b8afe1702002c4cf000a389c66445218ab6155c27d405d80ba191227fc02708fd1016202853f01e613fa28fc3350a091446014929a8a0b194c646831d1d562162275c303063e0e341d98384891313d407480dd014a36d2242d2310ac911fe1e38db288eb0d4c91c445588ce3792211c4890851108643184990a920372184c16f0611101e9768059182d0fae87d826112310f9e2688ca087cb1a5491c43418aea0d021eace651ffe0d3c14b85611a7e120c8fd40a38ae20e9405181f107364a241a791d707c24bc21e5c3c703221f8a1d5c3c71d710e6e1d280e92512364c7a48f13081e1b9a1c0c3310f8d0df675a86c30de20e2c80c83ee86f71f4446f434b884e235c21443459db611040fa80828683116c667427184e21e4a196c57509650cae2ec871d1ec60f2c69f43299a7e0c9e220832085fb15943d4879d05f90c261c6870e86030e9422583411dfd0b0e24491f1085103be1d580ee806715c401942c188560d9215bc4cf00524632159c02512d50a5601689e0851b21c47f941a58052069212ec3e50c79088635887bb0c01044e10e811283730e64933411382263c0c3e241b5a2b62d420d2c3c3058506260a780c082831e0c745413fa3ea2c3c56e402d802e00b2084d1e90d4503960128a48819f00343c34073851a2f7a026c2b716a100b601680e5061201340038294805b0074072804d11f200b2026c01b061201340038a99009a2a3402680cf056601cc5398309036a2a7c0d28a84819f033c02682b314f5033e02680cf151903b6011863c819f013418480071532013403980ed04ee17440678a770c8e29c2067c2770176033c0d28a8a81db01340728a9e80e7013409b88e4809b01cc184804d0ce626ba039c309000e279402683090db63e0c3398291000e00740d180730036090c076810916f6050456f410984ee04fc65c821b021104fe5c58adb04ee03e410f86e5124240344a940ed8612013400d86db031200741d28f830ce62ef45c68af10612001c016821b01da0d12026c04d0ebd042656d8aef15d62bc410e819104ee2512026c089056626bc04482b3027e162c24281090612001c072801d03460a4401680f90372340421284db09ce10ac1be93071d8e368c69f83870696103c2b4804d20f64cd40208f1100fa022c49882df0e05013648b8929009a23f20dcc1a3052206bc4e8891682133ed408482cf0d0504fe04482b303722cb4072801d03722eec07c808904860acc14889d7043604fc92e8f69124106e6184800701ca007404482b303722c5c597825d165106e607c81b901ca00744ec808904860acc148821f027f497409f892083730c5c0168309000e039400e8089056606e412181a308be11d423f8f69243a0cb4193832b04420dec1608387120a15b41228a3d0ae6003419442c18b92))) (q (q (ReplayFast.packedGroup 6 0xdbe231846706de4944831863086df417c41987ab0fa245948a98bf70cda3002196c007065a2a42084c00f02110cb6007800708c6077400c810997b22c84571802701f211a4890832d02110ca64c2836f0652212a1b7c84b00ae01544c28019001e26742318467135e009c2d7432d87e22f5a18ac01d0e9d09b600e8bd882bf057c174405780ae276a0b0cbc70ba22f32063c027163d015e42580c713c2015402b8161131609b42e7898f062a264c00c81dd12fa165c4ca431588ca12cc3e390b9065a15943298571094226443d48ccb104a2634219831f1dda19a46e58337077620d2136c01910c225f20b0c93f074a00644be8161131e176484e8f1282c3218c18a84aa80af002c000831700aa015c00c826d03ba05841b7921113be0efc8d48dd113550dbe0ee82330aea1bf40f19203051e1f344b5426d80aa015c1b7837d046600642c6800b0bba09b4897896b135e077c42e865124ea43ea1bec055003241c44d7826da2de0004136845509a21dbc4d3436f80aa0df402bc36f00ae0f1424a8a1925ce28ba24ad21110ad0f162c485f50d42175c3f180191c3224b41e28a19262626a21e2c8130aca194c50b83c51425015e1b7800b0bb2015c4f485a913d50dbe1b789e513d2179c4f5436f8016015c4f289e91112277a02bc05712d506c62638bdc818f278442581b1018e0dbc2d5898482c308cc2b88ffd02c2057c24a81df03c6480c93482e911da0b2c6608c7f1a7216dc90b861a8b5701540ee9211110e277a1b7c985109606c4063892d10ae27a21a0d21b15c90ad62d58be4818f031c4c2805503ba006415a801910e2267215ac3410b45031e4c282b506de21342ec85710cce031c4398852818f031c00c8aee86df0ad402a85890d3215943d4905f135e0dbc42c83b31d7227a242cc5d919fe0e1c7d2839f0e010ad602a82b5068221622bac5750705216600c85a38b9a2bc21a0c5d908ce0d04010910b0e2d0ad62ec8463003226bc0138341133906c642581b110b245bc15a805500322a645498a73077a168c91189af20e22a7a15ac85922de0ad242cc859130921c62338565102e199c3d4842b0ad246bc884485980aa0df61be82b48b5f11fc4f2437d84660c5c2e491e11ffa077c0f1837d09a506c642581b110b22a745fe85af17c9216642c898490bf3f6c23f8be090b311947ed89de90af119444c89de836306c44f448538042295a1d5c5cb17f906c61d5884b216e159485c87a9085600644be90550cce0cc40d843ab9096214c26985650f520eac4f2485380aa006442984651ca2269a429c4630bb620cc35886669067176c82f8efc8223150c08847cd8bb20e9438e838901ae3d2215bcbdb17b22f3c15b8ae2851b2f6c52585cd05191f160108a4a8f8300743e28bce8f630efc39f43c58f5220941e2478ba12e0ecc88747798f3e1eac1b647438b9e2d42308cecd089633ec9438edb09ce18421e6c5cd0ccd015602a89ba878b11943e390b9079a3ae43348339066e10cc1e288348e5b119c0c3469d8d3a1b5a395cbe117ca0eac5ee453b80164cd400587170a76002c3aa8a548e4717345e647178b9a296236dc5db240a0e241c583df12091ade54c8a9310fa2a5a32fc82904d61b6a32bc029178118ee0138b1c8c632cac3368b268bc7173c5ee40c78012031a2d8c4c71761145e2e78bb08893232c53d40bb8b962faa02ac9850176003c4ed8055089202ec1f588cc8893112447980ba8893112428b80bb109616c402a801901d2063c40c45b1877e0d740058001062e1cac2e7881312f21c8c6e8897a8893212c28b80bb00aa11242f185b100160004395897b10f625da2f1c0bb00aa212c00083bf0892002c65087f9098e13041c6857512d600640748dd7104e204413f81808b6300641df800119421fe4260838d01d24a9c2ac8f488a2f277c05d800b00aa0e6c4b5437ba3462eca1a0c467236d08ee2e68bbc818f1eac1bd40bb93b2261405d884b018e0d0411d44a3877e00a4446889887bb217c6bc876e86830efc01485cf0cbd08ee05d80c700aa212c1a0823a86d31a3c32b932f1e010d061a089df02ae27921a0d367207d08ee94789ea82af4a0c1c140c7909602ec0ab835d26d208ec06380290a5a3234863863d06ba17242ea8f8705ea301443a85d284772784014863d00520f742968c8d218e0da47ed82f508be0d043f18bcb04762b821a0c5c917fa4784429415782ae0d044ef443b804229321a0c0bb1096079c1a089e10bb221cc4f488751b22276c79e89e286e72fbc6c88be886832784194c1e705690c5619886b6856b27941e391a9053300644ce41b38b9a30120abc84b017601540ab89df0176212c02a866d227a46c41d9838d0c7a00840d98c2d12d509260e392ec82af277c336913d23620ecc1c681570aea06ce4ed8ed313c5055e1c186c6817726140ab80550176277c01493690f02279c0f78887195e385438b884f0baa0ad40d982990492491a136ca1510b226920abc0551096055c4c284f5099a176421489e508be39420abc15713ce276c2f189e084971b4454f415782ae0152109c02111b1055e4c282130736079c0ab863c842746c41d289e7130a25ac0f780210f61064e1948f6280ab27644d7898500aa212c0c9800f0002277c4ed82130aea116c18a838d2529084e4ef83bf0c62279c4ef831713c2) (ReplayFast.packedGroup 6 0xf468e403393760cbc4f58033035212cc2bf866113c2029c4f3849b899a2792053c9e70b9a163c2bc8047026e1b448fe86630bc2201c3c88cf713be49842ec84d502de4d8424d85ef03a2029a26ac5e1042e084434c878323fa1e4409a813103ca052c324864503aa0a6c217868d04de06343f444cd8af21b7c0d387ed029604cc09881e502de126a259c5cd0afe121c2bc8bb917662ebc5d886d123fa194c40383b9176e17646ce838d021217b437d83df0c4235c20d4c03313d6121c2bc8251176205948968451003602e422b842b0af209447368bdd15ca086c0d48be11b8e33d422f85391bc248341d481e50c2500ce4f584870b9a15e401984c717a212a601485cd0af20902019c0290b9a006c254803309571fdc57344a99cda0e340149267176512862bc84c717b50cbe22d816b02a61c7c10585bb0a1e196a136c1650af216041a4912d1cda072422880070ead0946896845702da4ba413642438e1a04c20e4c1650af216041a4912d1cda006c0b5845108ae02e412185e50d36094420485c32476183c1d7901d0392371c3058f95065e0ba47ac854905b23c5c1484495804a44621a8c57f06a10f962af83e4837300940dc44698b9a23da09fc1cf027d0b5e01682d688ab173c3cd4449848a1122077c55d01dd100e0168f98819b03344d043cd80aa4aca1e2c16511090e0e49c884c848b009c12240f1805603c21bec20b1ac500e6205803886df0cb45a4416582ca100a1a0c77500a90cb600a80548647428c3bc4315a54a0c062aa85f685f313ec95242db8036063a15bd12d08ae39b42b890410bca18a41d7428781d22062136c53919e900ce2ea8032846b00346d8422d8cee331c1d2822d0ad21b9c6678323085639fc803422d874a3c4c2fc8388842715f4377868f05b619f41d982a483bb08746be92cb0ef61f243d3865f1969074e2b287a9063a0be440b415f8fc21db20abc4351d51046e2c286fb25c904261cf83a3203649ec2b040a7990a1aba02bc5d9099901564dd898500aa015c08d823303c63ce485f80a702ae0a04084845f084a219c131815f0ca10426143805500ae029c08d90bf056e055c4ef801903ba484454084c10212109a0abc05500ae029c08d82b70466078c85f81e503ba3ce42c492ff046a0a3c4d7867d0336009c10988ed029623cc427411b80aa015c0538019050e046c719815703a60d042518ae483a7029c08d805702ae0a1c0e9822d08be11ac212842917ca10ac2608029077e0de43db8c97089648cc5e5422d83a60a1c44c80a70236015c0ab89de83a70154053811b00ae055c719921082370a64136828700ae046c4d781d308be11ac212842909822f9415a924d2025074e013921103a608b47ed8a81001e13545e6422da3422f020e9d21103a6277a08dc26d014e0a1c02a8057070608b408d845f08d610942148b2d180a10ac26087510f5a3bc4411826b03c2079432a8c010c921a942b2411b80aa015c053826d045a26bc013811a845b015c1c1800f045a276a136c05500ae029c14389af0532009c3c7826d08be11ac212842917ca13041df85cf249a1d2a136c0f90e92006413685cf077e00b45408f670982083c2138f9903be195437a936a84db1e3c4ef40a7814e0a62109c75525463a820e9c8771501046e3b9820f03be078c90181e504d60a3c42787ad058e052c26087670291029e044828700aa015c0e990bf0466078c053830121d2084c13689af0236035c861426d801e0c0422f90bf03ca009c427847f029623b40c5872f1429084e02a805703a60c0422f80a7011209b410943018466078c21484a9198109b602b828713be00a44f280551c52130408d421380ae029c14389af004e27944ed889f13bd029e02a805703a608cc0f190bf03ca3ce404482870f1e084c60f828f014e3304163845f11da052c8a1875b191a411c4f2421389ea046a053d0bf0b1a08cc3c7885d03c63ce460f828f19820b1c22f88ed014e3f143e9831483a727a414381d308d6173c44c41d3850e11ac02b8213001e074c136846b00aa38cc4d7802710bd074e14380570f1e02240168301099a13d42e481d28603003c23583010b9a394434c83298ea22ca2180c00f08d62cbc27f8bfe8427084c143860917c1084e143846b00ae1e3c10984f5084e112c7288bc684270a1c02a8057005a084c180846b062b281481f8a00842711ac1098315207e2ca218ace511681084e235821314b240fc52942138016238c10942b78466078c0ee8f39217e055c1c1828f25fe066c6608c7f014e23b2143c75f00ad046e08d842683a7109c467842b21fe0e1208dd0bf02133e2403e92a680af27844c28057001e04240e9811b053109b65f3903f17c10426143810900ae0ca402a832d001e09b4014801d108909b60ee826c850f0ca400e8bce8213015c007810908ca3f6c0e9c32913bd042602b832902120adc18a41098032042400e8ae28213015402b8329003a04246bb8287041e003c5e7802903a5042602a80190cc2015c00e8108856f0224330800f003a0ada196c0570652003c3e0432993c20a641b783290bb2015c007846720c60dbc19683290bb2015c00783cd0bb249442c48c031c762fe21b7c329000e2772196c32900ae0154196898503ba1764007801908c61a841b78ad315de417c23287ab0fa24b2c41b886915d9)) (q (ReplayFast.packedGroup 6 0x194c646892f1cc109c602e89dc84db004c834425195be004c546416993c201740b4422d97ae1f6413588ac82d348444ef89eb099e27742cb8cd711b626120b3c5b115190176002816700ba05a400384d3002e094434c871b003608b45738be922562eca0b4c05d000e005c0b3800502d2094696f84d30ce20a6c3ac8ff302db294c0c88a3082d301740b3800504d204dc00b80070346134c0b683a51e9205a496f8da5045a42cc5f5830d1265092e0ef8e8503c101760b38005242201740c641878eb2061a02ec05d02ce484400292df052a04dc0b486710d321d6438d824b0e3e0b6c1c68503052209440008121003604f412c821b03a22b9457884cf126909668da89ae84a327ac93389de8497005c12589eb13b2279c3ff89ae8497006c143405d82ce001402e8215a4220636338875925be061e7f9896a80bb27840b39211000a4b7c33884370eb2083c02e8001087d017600b8985000a09a496f829b003610dc15e86771076331c0c8818d030e279400292df003601744d7418793d6277c4ce89e7099e499c6e88187042a422c1c8839707821184138405d802e09a421b820f0ca6320c07480ef0496094417c805d24ce15647e3425195e23ab4602424b998a3f347e886fb220d059e2b8834902d6059c0b692e9117a094467a85e51c3e48a20b3ce6d071a44b4215834902d6006c00b81372422059c1258287135e0a547238bb115262f9c41f8ae4849744b422b834902d639b400b85711b420ebc955840919ea365c7fb83cd0bca1a4c9368ffd0c3617720b3d12d08ae11441a4816b1cda005c0b382df05ce0b8c0fa8cc5030217942048357075e4bb414781e082cf39b42c0857102ce15b412585dd244e102467a8d971fee49b41e6861a82cf16041a485710bca1a6c0b3424b8b0215c42b685390bba371c67a4241802600c20d2c47b0c4e2a620bbcbcf17aa069454841098026090206cc10920c2207c1a7901a814f1a4406c8b2280bb2b942868be48063237421d8a92800b00c44dd8005130a04dc0538013002e27ac02e85cd0af2046e3c4899c80bb17342bc837d0b9a2b7c0198bae800b04dc0bb8005023601747f580130495017609b817713d6279c2e68013090e15e43e186710cee1ea466587910efe20ec12c8fbd11c2110c2f0849b15de028c02e84c104da038406e826b1bd2184a136c10700c204241c242598b9a004c243801709c21fdc571411b952a04dc0bb8005090e096454d801f026e05dc0028487153e41a42bc8699151a1c442f0814104da29ec83486770efe19c43c8866319ee1b4409b81770af2028c54e805d0982046c0ea81e5026a357c309849701bd046e260826b0236037c29286d884db04dc0bb8309000909660bb857904a209b20bbc32f02e5046e260826b0d5207440708649014a040c08084150e06257a02ec20f0f86332c36885cd0fb2107435681d108be1b8c02e4005a422001412c817702360df212cc11b04b248442438579133a09f4019c653006619da13ec5790f122eba002d21102360014125c48706f9001608d8259090e092c908800504fa0afc1da849b15da165c5eb449b8fee1c4456943b595be165c5d7427d84fa0afe57287f7176109f6267827d057e12543fb8a36857f1254523427d82ca03a468e81e5040e4cf499490fb020a10ac60b826b0fb23b7c5dc424b8236121c13e411b823609641e584870026001690885790cc619dc34c8cf7198e2a4c54d8a8d1522092c2678141000a0ef42cc8cc9083a17841da82bf086610bc37643cb80262a7a1bec4ab1765096645b801b242204dc12c80a7002e15e4546878914e509f69088579177a1e2457842598036005c2438259225a10ac00b9081152509669088aa90fee29e208dc013152900ce6638c8d1f7900c64dd80330062046c0bb81a8848307c41cd8ccf163611441ac41a993b227740d0c9e9088627820bbc137014d046e09b89bb0066029c08d84d3006205cc34c89d913d615e40a08c01099a2ff208dc0072422046c4ef41738fea054c1be81c1108d046e01489bb0af227ac12089e0814f15e40fd81351abe24c40e0825904ca0b7c171818503b6021c1474031806626ec05389eb026e1234018811b02e6239c4f2417397ae13345ea411b97ea13345f9404797be2f3c4738be0806304dc246848713d617342b281a90af2011c4ef811b24c217644ec878913ce26744b586d10f5e178410b8d9d071a143c2d08c3f0e1e3e9c05a817702e600c447d81a1120507263b687811c9d06a60d485790b9e00a4263824117a106a62e784a0814f26ec0538137091a27ac4f38487099a06a42e687f70dd6001c13e41a99762001c5db40a78b9e26ec24380a703522ecc00d84aa835312a44dd40a78b9e2ef43fb8896806726ec0198137014e06a419781c907962fc45f684cd06122faa1e5c32f035204dc05381c902ca15e44f5849b18022f5c232844307962ee45fd81fb1fba498409a8613092e347403f809f03b5126e1978137014e06a40e489eb09360c262ec904a839315e49088be517ce2f3c5ee8be308ca110c7228bb1066207ec18883090269029e1978165225a39b40538451073e001c34d84a4835304dc1ae80a70b9e15e40d484c717a106a609b835d014e12a42e78c0517e2204c5ed40a7865e05942bc912d1cda006c2f2845708120ebc0e481fb026a) (q (ReplayFast.packedGroup 6 0x1e600280a9137615e48208079017a0c5c0c680d1034700c45188a9315320e641de8f0e831b46c41cf810f07de44f2068c005015206fc4dd4079800a02a44dd80bd062e04dc0c680790346034203cc165090e15e427c80d9227a007c2a2854d01c20374142861300f208fa0d1c18d000a02a407989ba831b06344c2416b8af205aa07ec51724c2449205ec005015226ec24389d9000a02a44dd80bd090e06940d180d103624984079c0fd030603ca0d8c57903e218d44f441a3815226ec2bc9041036245bc0d181bf8af245bc18b84c7008d06c643691c282d7116c0b5815304163ac20d2c005017a086405489bb034a03442bc81bf0bc606c20dfc4430af22cb45f28183077e4b0c795842b21561ef20d2c005015226ec2bc90410afe470c8b7818d03472a540d0ca93153229ec83b83bd07cd063600280a9137615e4820857f238645bc6c48279098e1d1205ec0bd000a02a44dd848713b102f600280a9137602f40d0410f8aaa13b43789004817b001405e80a9137615e482086c7130a278c4f283c7032219cc329829b191a165418d40f38af2131a05ec0bd01e6001405489bb090e043c4ec8005015226ec0c1c5cf01f9043e2bc89d901a2131c07ecbdd08862f92068ca9508862a7205ec005015226ec24389d9000a02a44dd80bd01a2081c0f280f30af241042bf916f026e12341a78331014e121c18b810f01fa207c215845720361bc400f848f0d06083c69384170d3e1e042608ccb048e43da07ec331062e0e343a980fc821f2a4c0d68be081fb4b0c3d18a9881a315fc1a78579026a357c3ae849704a616ec22b901b0de219ec17686c8817b001405489bb1b0e115c228906102d603cc0b28579026e36841d784fd0812034405e869b0b8a16f42b586cb055e1b8205ec0d1000a02a44dd90611b0e115c07983af0812368427e816b02ca15e42bd8163017a081c1e7869e817b001405489bb20c215e482080d11b0e115c0798da109fa04d41d784090af634ec0878613029645bc228833f02ca163c24389d91a3a15e430980fd017a26ba07ec0fd03a210da07ec089026e068c830838d014e060c4ab8955129203f4493418393be069418c87f881a3001405489bb20c2361c22b80f3075e10242288da1067e0e3421580a7090e15e418b813704d64c3c0c18d2705120b8416482cb030a186c0988df70296079403d801f0156117c0c68843063e33843d280d10f760dd4551418d826e07543bd87811906332c09d8419037d060e16e8207078903ce09b8005015226ec0c180d909da15542ed80f30af20c5c0c681351abe1d746f184970ea61b242a592d2831b001405489bb0bb603cc06c84ed0aaa121c1038e73031907c605d83ab088644920c1c5db01e615e406c848720c2060c69684ed0aaa176c0c6c18d0df240120c6c2890d95060e16e82071f260abc1e2930c81e705ac2d38152809b43ec99e87f0809740542bc81350fde32b2002c0051d7600142258427084a0134079804b0a7a112c1879359092212c487d8500809726ec002804b245e0134908844b084a117c2b8842709821d5401683310ca6323418e8bd3045a2f6a079c04d000a48bc2b8821513750136002844b084a109c29e87d3052e4cc404e8ecd009a3b6c0c68d3e813b0a5c3e98182809b0014998802d052e112c3e98610809700143aa844b005a012c079804d002607c4171838f07ee02746754269895a0d620cac02b16a10136002804b01e600b40ca804d0ca63234675845f089633ec136830f066209a2136c4c1009a0e344b392d716a109a618e8b4e832b001402580f3042a00147328331009603cc016921119d6117c3298c8d063a2772079c7d308960a5c009933103e203cc0c1c3a500923c4a079c2e31d9a03d41308084809726ec002826d009603cc2ae8559042a0fac2808cfa81e7012c002826d1376112c09b8271010208541f580f304d2109467d84830a01027697e84268097001413689bb0fa6112c0168137052e4cc4148827d050e15642af839f061e33ac0248331081e117c24c8f1303063b3404e829509260654146890f11fe24f402590fc852b0c743d58c8d0ca608ec83491370a761c4a143d331052e1d5422582710552020c76682e721da0e947514271889600b44008ceb04e20c3a13ec44b005a3d5400f4271896233ea136d2a3000909a6016801e83e31d542258f7d0551063661f907e830f4c8c24c41698c2e187c20483ec821329bc53688e71469030e2bd8e3c814719d4090405d80262a4a002c05d0232001202ec0a3030e001402e818d0b9a08ec38b8bf9001605d40a780c31bb6086c3b085a30f5e09b202ec05d02d2028c4f081090009028e0c3800502d209c405189e103e205ac2f5833103ce1f1c4f441f183ce19c43ac896b001605d409184c513b1028e2b88383074a028c66781f109a61c7c21583310ca6323418d83b3070a13046648bf117661f945f6418784d2001413e81871fd62fa452791eb0ce2053c76a418784fa001413492df13d617340c391fc84fb27840b4800500ba09a4084c9dd074a04dc96f81090ad23c4c1c48e35080904260848ccf03e2007c21583311272336c57586d515d109a6002816904e227842b8827d04d227ac2e691fd00661d644b5800b02ea048c4f3899d03ca1c3c829838d13d20e04188427d8ae20e0c66784d30856) (ReplayFast.packedGroup 6 0x8e63298c832082261477989e48433001410c822d9dc202ec85b88ef0d62003485187ab0f3e45347eb8f8517f508660028449042b14dc31e41b1978a2a3c4738bc6834301e40d881a10b0a1bbc0d4826b042a1dec46a814b026604c41008fcb058a3e3a10ac1d503ae0794107813304ce3e3a109c6530d3223543c1814b1fde04ca0d0c1b100f245bc34c87830342052c099813103ca08047e586f31fda3a742b588791f1d068603c81b1034206520e8c33b0d9906868b78437041e1a643c1813713c2068407481d104d607540f2813312621fc403f80b31a45074633b8cc7182e375c2608cc9083a10ac22f90fb1ea249c433f41a1a2de194c64181a11de6277c8488b28836304dc0d881a904d607440a5849711aa04d43bd8de883a304cc098844f26c2071494041b180f206548b7898513be1ec44f14195800a276a08dc653026e0a6c46a81ae80f3046c03c815304161fd42b98005036206542ed8e3b0b4a197432c845309b2094a0cac57303e1060e0b285731a4634740438612827f08746618465028210ac41691c6823701e40a9820b0ae600140d8811b0bb63d5c71d85a50cba10ac0c189e91986065208dc00500f206c42b9813f0235045608a8bce8363054c0b1820b02ca15cc2bf91dd0d1e06c42298f5f0dae1bbc174867d04723ee48158dfa827f01e42b9813f03a207c64f48141125a1a620e8c57d0bae04dc377868f0426476433e818b26460a9438483ec827f01e40a981630296082c0b28573000a06c48b784d7027e2f920d8c57f23ba1a3c22986d705d21bcc8ec867d263a11d203cc0790afa175c2b9856c83531bbc2eb8e9d0fe604d203cc0790ae606a40d841bf82823bf20d8c005032a06c40df804f00262bbc5758141118d06fe8b786990f1205040098aee83632f2c7708634835300142b9857f238645bc06889e1000a15cc3c485e1041e06a40098aec835315942b9857f2386059421a90bb08be1a0434186850de60fcc0f281351f96184c68e82410a6e193a068c7890c4501e62b980790bb636240688183a22e032a068c0d1216e18d454e41738bb613e48d8913d20320fbc2a685551e3103460028173032a060c5fd80d117f906565f780bb0c69060e0c883c719ce27a20b9cbc7078e04dc5e18bcb035e339a068c435198501e62b9800500f245bc06881150c6a04fe54e8bfd0a222f2a068d16f0ca6046c646872b152501e68b780050afe01e4068811595222f541e48bbe81a315fc2b980d117f6132454d40d18afe15cc32986630aca1eec0688115151e2a6421a83652535045664680290772432c8ed880905ee2f1a068cbc30ac62a5205ec1650ae63f2c1214079979e45bc2b98a9304f22f82002c005015201e4279922f0af24a4c58a802d254633ec260844b084a117c17981950e86194c6468b4f16aa2d44844831d063e327424a870b06720cdc1dd83970aa501e600280a91376121c4ec8079002e045405e813701a215e409f89e913c6278410e8141105a279c783899c827f006c03c411580f202f409b800501a2045409f85db117904561a4858102ca44b4228869b022a058c00d80b91cda1794204901b08ae15e47ca923b0dc24ca42eb8dc70dea33d45cd8f59058e1b2209fc079026e001406880bd0bca188473682b725ee15e44548e6d071a006c2bc808f04360bc453b87db1625046e07e80ca80f301e44ee40fd8b9e2f3a065c63517b102f605e800500f215e43b889dc817b00142bc9041026e034405e80fd0236162c065901d0aae122c378808a823700142bc916f00f22f3c3c4811b0026069409f8b0482372f54548845917a503f60028579017a41048b7813701a201e407e8bcf0236004c0d28bd1027f15e43c4869715a9046e0028079026e05cc5e885790d2e2c8207ec57f0af241041a88165225a006c065901d08ae02e47ca85390de24ca467a86830a7e0b1434f40f38f12230205ec0bd000a15e4820916f00f21e2445a40bd817a00142bc904101e626144f1845913c903ce05e80050af2410403c857f130a27748968e6d08ae0ebc2048d1302960edc4f240bd80f200142bc904122de1e2429a4079800a02a44dd848713b2001405480bd006a01e40098743027e073205ec0bd000a03cc2ed925e81e702f403c8013000a06942bc81370236060c07e8443030603cc2bc86971659046e08d8078834b004c074886f02ce406c026416787524a5a08dc0050af241048b7810f8026046a05ec005015204dc05e80d1137502f605e810e827f001405485650cee2664665821b08ce222a05ec9e1000a01e405e813f0026110c4f480050af241040b3418d93be0fd44ce416793be267443089e4827f15e427c85db236244f480c83a307660f8403083252556406c07083311fca09ac14288551c1d02f605e810f87a6001207ec13f0bc103ce3fb8b0a817b278405e844313d102f62bc8317000a02f42ed8d9d021e36241d1839f2036361c4008ecc817b00142bc9041014e45bc4ef85790aca1efc05e842d149e1bfc5f540bd947a1bfc5944079800a02a44dd80bd090e15e403c934901e603f40b340f3800a02a44dd80bd026e01e418b8173269226142bc81bf208203ca0b9c57902ca090c00f816b82f63f2c6f98101182d01e600280a91376121c09b80d100f22762068c16b02e501e600280a9137601e424383170351))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6409b85b517ae17d435080fd005a0aec5e94183925a04dc01380c322ce41042da81950bea1a840c18bb117722ed45dd84a322c209420c1c1370b6a060c251810f152e2a6c15d81a0830b049c54b418397be2f8c15d8be4824f0e4c17e4115801a0c8a079cbb10f122b92061c027005a00148b780c301e645bc0028653191a0614752845f063e045464789e2822b2f041de8bc6818745bc013802d000a030c079cbaf01e60452061d16f004e049c3298c8d02ca060c0e98ec31d4a37cc220845f02c60c740988331038a030a0c1c0270306074c76184f71bb1074e0c280268307049c26e8133026a378c0c28ec31d4a13dc0c18dd70d92108c2418d3b0e0906164f289df135e00ac1ee4127889a36643fa81530416049c32e86bb2615009e01389e0808f1ca43384027804e06540238017030906d65f185e9149906160c2892d000e1b1a0c2c1fb103626bc0fd86531906077c1078185130a001c65f89e4830b37544ef402793ba011c9098573032a1fec0c2802683532ba405d8aec830b004c4ce89e3229e279a013c047242615cc2b48d1f050607ec40d819503be1fec0138185152e2a6c85b8335086a381482d8a730bfe2a720c2c195008e1fec0fd881b242615cc0ef8d1f050615a40138185164e2cac35883351c0a420c56984650bfe2cb20c2c195008e07ec0ef881b1a3e0a0c90985690ae6009c10787fb0d8e278c0c281df041e26742ff89e913ce11948cc4185a2ca3d949b14027841e07ec21b814b025a0614224802f1f9606a411280f1004e199c539418583f6083c21b814b025a15940028235035206144c241a9964e28f49938fcb044a2b4a0c2c6530e6e1a64107905f26c6074c23285371f9608946628aee82bf0ba46f98063820a305a023c9d913c2011c0af819500c6005c0c281a3805226120c2c01706ba00142e792d5098213444d780e900360c52031c04702be0d740ca81a3125a018c4b5415f93be057c0db89df008e057c00b8005026e001c0c241a3802e00c20c2c1af15c2086c3178c8082e71af4539417194920084547415f8036011a08fcfcb0261044e29b8bcb02262a3a068c395004a034208dc21b02be04f2068c00d0e521ae2065cd6900f102ee21a83350f1501e62c2931e808f01e402385770fea054c10581c10176032c07e9117245a192c08d40cb8176011c2bb807901a2032a08dc6db030a0b8c34e40d182a6052c3fa816f041615dc5e986530cc61f9c3f580d10c4249ac940922d03163a4c5e740d18bde166c36786850e6902ee0028047041601e4068817302a6052c2bb811f023605c42f180bb17de3abc3b6879d0c96246c36d8a4e82e30cd42e481dd08e60eac3258aef0b9e2f9436d80130351046e5f4811b17ed047e0d1811f02e2091c85b411f866a1614377811f041e340c33e845f0d0a3db4706411f827a33943b2845f0e4e047a0d1d14d245a05b20b9c57710d63b84916813f9786046c5e540d182a6052c2bb80d1086e194c3c4821d027e23544f4413f853604fc5f9819111a62a5a09fc6530fce1cfc19a859d0bf62792068c153029615dc068411b8aee04fa068c0050ca605cc068811a808f011c4ee418d800a2efa023c079008e06342e481a313c227a40ee89e283532a742658a56834706340238079000a21ac5e58bc317922f140b9821d08ca1b143bd87c9082e075c6e58419083a0ecc0f481ed105620b4283842f0a5644f43d4871b163e3a0c7578273066e05443c9418d80f2011c0c689e10ca632344f4821d259618fc5fa41a197ee2a743d88be4831b0014329817397962f0c6be8bc482732f445df804f15c5011e4ee804700f204e40b888eb125905c6002916f1dc202ec02780130b962baa09cc04700f20014329869919061e0c0b888d502e604e40098c81041e23a483c8d031222020c6f8910508b905ce10981a882e305cc2ed801302e226720b9c00513b605cc00988db090a06320b9cbeb17ba21f45f441718cce2782084ca4b17ae2f442f48bbe808f277403c81cf026e06842b385690212011c36386ef02e24a04384861f011618dc8608d3721e505c695c8347261e0b1c0748acf20e6067a045c6ef0e12187c6a483ed0a8a022a0b6c5cf17bd011e08481a10ace01e40e786530d32320c3c180470dde23540a581391902083c47490791f1e04b47a882df0fe6021c0b8404780f2001402381b113c61cfc1d991e502da130454a9075153505b63298c8d047d011e03c86630f7605b435b8563008d05b600281b08213068403c80050212068c0b989db12d600344c286ef0ace00843d7852d0eda1e040b688d482e705cc11641a3800a01e40d081090ca615940d18c8d02e606c40ab8a5114623f5c5294157801a11243274109823204240d1886b0bc6432410c800d05ea055c0da42198b9e29320d1c6ef0ace194c34c8c8311aa1e0c0b6c14b0272320410788e91f1e04b417382e3030904e60a5818b02724a043848417229637b2084c0310ace45bc3298c83101618f40d8800d0212074c22f816d1902083c34186e322de068c7868a52834301e400281a10bb641040b9821904723b8485b8247029604cc0988f9303ca08047e586f303a23fb43bd8c8d0481091e15c80051dc204ec3b687a90483453411fcfd713c908e682082190bb61a643c18239029604cc09881e504023f2c7f686f31d39) (ReplayFast.packedGroup 6 0x13e05e804f0012009c09b8081030a13d44ef84c1005a484407989dc817b00240168027026e019c0278243017a05fc0c2816f098213d400f8101182e09ac0139211001200b407a80f30cc62f6c5eb87eb08d103d60138be30fb22f9a079c985077e49e2027c009026e03cc027406781ea080a027c031001200b40138067244a0024016804e80cf019c01392110062261407e896a80cf009c908803100ce422207ac44d04163c44050808281e700b400f84f50852109c05282b101b9039e011878c81a30efc1e18c26801b003432740bb81ea35ca02ec5570a7a2192027c1d30c7900260048194808f049c147403783f607846838cc5045e1a52004c9e1008e009c01b800709a6011c0048037009e39ec2b28ccb086a07ec0138005133a3adc83a90bb13d2130422f90f9198a15a468e858b000e0e2c80c838907b23e3429183b11be22412027c01b006f002402789dd0026009c02e87fb1ef200da02ece7b0aca332c8a9899c809f013c00440378b4600dc70283350b9a2fe2027c05d026e007c4ee8cf90ff6279c24e89e880132784002804f175a009c00481530296082c02380d115c2086c09e876d0ed6332c3bf81d704d627443dc80bb002e2efc2339339023503461058047004e0014009801b177e04fc2bb922d0e7606c205dca8f0aee04dc52481710a6e044c3d7922d0eda06bc09d404f8012009c05d823b008e013c4ce85c90aee009c00d84d3245a06cc0df82ea817700244ec8047036e011c0098153029615dc0138699028227ac4c281a713ca48b44f4400993b2065402e800881030b94171820702fa4512004c02713d6002400289e7086a19dc3f68cc7004e3f3c4d78d1503ca039a02ec02703cd00de2e68c028013065400480370b92011c0278005004e14dc02e8af10352174409c800715d5017600285370b92013c01380130102017435186b90efe331c64b80bb086a20dc793830308360fe424f85290a1211c465a86ab13d502ee3a6800717ad02064f380d101761e7c52888f1152d00de0138047009e159401b808120ea130c33b8cc7106e14a43ce86990e3610d4023804f000a14dc793830307f2127c068810908e2001c00b86610c7a01740b940d19f0a278a02ec01b0f8a2a4201bca5915e200343d783ca8013011c013805d009e00240f280370b9a013c33b85650efe1fb40ea80810d4e41d2040ca5515da00343d78013153500de6018af1086a004c0404009800a05942b98047026604d43098163092e00dc29b807f010a004c05a842b08ba144c06880090c7a172478540d181be1122040ca591d522a7a02ec0050ae6009c391878915c2004c0b88214808f02043fd89e1004e02043fa80472422017433b8cc702a60704105813713be211c043808308563cb4457405d93b2009c040820b0e7615dc0f84047804e03448df805d01021fd40b7820b000a293c0238bc281a3017404080d1056600140ca853712d61754267822081a31fd40b7820b004e00145e680d114b101760139211000a2f04526800d010215dc07985650f5e0172093c1fb013f077c0748087013e3b9468e40e78fe2021c25b845d0a26146c0c2817d104d0206093808113c207ec0f0826b004e484400289df01ce07ec2b28dd513d6133c83a8b2b1ba60b043f840e797922f3426787d88103020409389e1004e48444ef80e713be009c90881291806133c0e84129a0ea133c4f540e78ae600bc0138119000a2f145e48bcd175a1b4436984cf12261c443f58cf7211633243568ccb163e1894135826f085610cc2178e6f01d2375c3dc872101ce1b74094812b0eee2424483815102f1020690989e1036a02040dd81b883a311544f341bb899e17540dd837b199106ee2ea85651996198c3dd91fd192e1a642678cc90f123bb421883931ba642c400082ff02821c620dcc081036a049c0bf8be3176210d401392110e22332459184c1030906d6093817f0102009c5f88be71806115440784c1165e0616074852f1bad05fe103817d026905b622e8292810307440028bc3004e2f342678bc9024e1f640028bc3004e2f3426785d3242609ac0028bc3004e2eb44e88789199203a460b8ae1085602640404127804e001409389e1242206d41c9816d14aa349452c416d804a499c2f48c02824f2f045e18a4903722f32023c395004a011a07ec3bf037503d641e8d1c81870cd442d403782fe0ab2013c0270f1e24b4013875f004e030c07a92130ca6320c07e81fb03be083c68f82830ae638cc0028c81027a128c0c5814b025a05ec7e58cd91dca45ec03f803713c6276c0c2918f0e7d03f60168bcf03f6077c1078d1f0506484c2b987fb000a04f40a5812d02f63f2c66c8ced17c62f7c5e08ae522c22f9207ac0c3004e347c14181fb03be484c2b985690ace38cc94884dd005a00146b980f51fb23b6c65182e90856049c07e916f10d60864006816d066a0d2c84b8e5f0d860ecc3168614824f030c01384dd1c664a4407a8ca3085600b400285650f3a049c5e78bbf07260c0c0e9c00d12e1049e01380c3242615943ce84dd1c664a4407a8ca3085615cc0028127032a0e4c29b8302824f2f7c526891b1781030e013802d01862772067c025019d030e4ef8195018615cc01389e30b9e049a0e8c00517810686260842283071bdc0e840c3804e030c0168183175e009c01691672082)) (q (ReplayFast.packedGroup 6 0x19943ad413d829e079409e876d101a3abc10781df176504f619a817281cb034c004802716a501ce0049380804f034c004858500e6009c00789c6804f01cc06980090b0a2d6c09f807301a6028c2c2857d0ace009c5fb833501ca10ac0b98761100a04f20b9c56b1e7d009e05482b5004e0cd40c4402798fa319497385d506d6009a09fc0730b0e16145ec40738b0e277406980090146119403983352596381c3d0842b0eb21c9c4dd813da532053c0f2859f0d0a419a039c13f01a6028c2be856b00e600240548b5480e700240398b550e8e1db496f8eaf027a0fc45da413f88ca034c004857d191e26ec054813f17f2164c5ef413f8ad621ca09bc0d300122d32089c009169e02a45ed40e58ad61e2a069c5891395028e05180d30b122e0a069c5890146034c5be8589171215f42c48b850b0a162482e8b8a81a71624051858716fd033e2be8bc48147276c0518bed0146161c5eb80090b0a15f40678b59015228b2067cbf5066a30042e687c68147161405180cf086a0594007814f01a60cd46bd846d06b607940f7820f03be2eea069c58713b9033e00480a30b0e161406780d3138600249c0856b029e28445f783351d363cfc40240d38b0e2f42067c009039a033c5b58c4f18a2053c2ea8a090fa9033e0049381039a033c3d483350f3a0d7c2c840cfa2621592051c0a30afa2fa2051c57d0b0a161c00489bb0ad62f4c5fb8465001e10d41b19063142502161908327088e158469f8f8880531cfc1b0861c801700a40b2800b010a2f3c91685d90d3200145df800f02260b348fb4085800a277c2ec808501ca23cc06780a313c50216479808513b5033e09f8bc4810b3164089400b8052002c04289de8147053c7919134810b019c4f0400b805205940428bcf17a2292c9b2800b01a5021601481650cc2001406780a30bb204dc0428373149e0e7428c4137826e159484a896a826f27840549365165e2cac51e86d1073a05d438340a381522f745f38a4d01462f7c1ce81750e1e2f8c2b7836908561042067c00907f62f045e19365008e18f2046c3a90ac100a60b28173000a00a44ed800f015214c4046813723f902365eb85ad180500a60028165019e05e44f0835d005626bc014808d0d321d8c4ed8157130905e6479873313c1033e0b28005015227ac4f0896b019e276a0b9c16502e6001447989e3027f47f43ac813e82e7059400289e125be05cc9798bbe82e7278c05189da82cb00244dd4163800a2d320b0c0e9091213d441c415781d240b45b6815703ea34a40ef41579a3a0ba40f285511cad05463ce87a909ea10a4213845f085613aa0a0c05900da4c0c06e40858fbe07fc420844d1b322a2404240a3801e053c3bc87630e36028a09fc14f0b72142a076c18121da0a840f040e58ade03b202fccc509ea039481680e90852375c7c482e901ba11dc035805f00c224149aa40678bb2019a09dc6d921a239aa09ccaa50d7e2a9a09bcc97100e180a095cc9d1d6647ba011ca4b00462c82094c57d0ae6058c6ca862b257a170208dc2830bae060a08acfd5242a0c4a089d1ef20ca3322087cd4b03b504266aa84fa81fb2f8c0798be681eb0f5c073405d80ba3e22079c6d10b9a413c33840cf8baa033a076c5d91d4d039e0cc81bd00c90396117828103c5034e52580ed1641011e5248023163d00f60728bc0804f2b440098b10801300f468f81fb03be0b149098573004e04dc0048081008d0026004802d000a03cc5df8027001200f49098d1f03f6077c16281370ae63f64073828f250648441748e03041e00b407a8d1d01ae034c00f842908be1a64329871b191a3204826831e81eb004c079800502e2009c004803d2426347c0fd81df058a04dc2b98fd901ce0a3c9419211042903ce0138009007a484c68f81fb03be0b1409b85731fb2039c1479283242200b400289dd0a6e03ca073c2e50542451205ec02d175d023e60b808701ee4502033c71d0325013e27a9048807b276403385c9009e00240168027000a00f42b385730e46134c908928307c63f0c8249137071a139c04787170c1a24141938700811f008c175919d13c500f60338027000a00f407a808f0ba62f02047c005004e02f40b085c9009e00241f18dc913a2039a01ec00900ce02f402780270b46086c04784d324223f0c824871d007a34fc220928c81eb019c05e804f0b92002401384d32422168c38b83e3039242546e4913680cf00144ed80670ae600242b4802d13ba278c17e873f071a0e4c1d9838713bd03ce2b2879d0ca632341b689e281cf292429b8b1f01ce2b8205ec013009d019e087804f93b20024013804f01e6019a027c02701ea0a440278009005a00142b983550aee04dc83480bd01023c044c4802d1522439c4bf89951322497478a40bd92a202f2079c0f5009e15cc2b48009005a009c002813701fa007c23c80f309a61c740d58d3f074e3cda079c089009e03d42bb80f281fb00b407e8723226e1c5c0ab82eb0e2e04543e18bf881fb091410a40f5809e00240139283130a019e908802d13ba128c4ef404f800a276c4ec8027009e019c4d785c901fa15b42c284d280cf04dc00480670b6a013c07a40678012019c027802701ea17246c5913701fb009c0d9821d0e4a27aa07ac78901e7198c67b8009004e26bc4f589e7133a497432389e90342422a05ec4490c79) (ReplayFast.packedGroup 6 0x79400380d101fa068c0f840d181fa00b41c980d11311001e0f587bb000e284c19e81dc800f277c0f380010d82001c0bb40e5a5da102c41340a180aa162402f80e902fa01cc16f8785033624ac68e409f8bba34ca04dc7f121f60984761805f01d2026c976882702da102c60b80dd09620a7414f8f1105c20e3c6fa800901c9026e074809b00264a3204dc0e901360064946409b9d86017c3f882a7030a130487d802d003e0284788838f00122e045428cd716fd01ce14580da80bf026c4ef807309ea017c213407382ae01cc13682dd05c607e4075827b1ea6026408740738136055c09380e9013e2e048168b6d16a22f045ee80a904b6003c5f381e503ea07fc1748be30386345421a8072813f027c0b087f1010e072c25b85550aba0e9c94491d682c3118c09380e903ca05840ec8059007e01040b7838d04f1058609389bb02c2375c60b854324c6078a13ec09921f505860fc81f508c60584135828105d2070c1c689e7050609f43ec8bcc85071f645f8427d801e3eaa04fc1ff013d076660b828101d2037407581f505d2070c72b806b1dce4c2403241cb8fe2408c043416d813203a497680591bea02e4170917482c303a42608dd71c96037413d826d04fa05840b6809e838f10ac0798b8c82db209c1d380e903fe071c2ab810302d9071e976827b050207d417481cb038e07fc0ec8059104e102c0748dbb24e64a2c00d80b521f649bc25a85c519de19fc06c416184fa4bb4413840b0982375c13d826d01d20eb42ad851b02c243ea13ec4c11bae09ec093818105ce03a406e827d0fe2021c25b8d8284fb13046eb827b04da049c0c081c3071a05bc72581e503fe09e64dd81af129e2f243878bcc83af2e245c18b8d03ae2df2136c09b02ae049c074800517020e94136427597062e345c58b870d6a2b6a139c61b04e5058606e80e902c109ce0e48f0e8137055c04d89ca84e314541d6426f875a070a136c04504cf070c0c0414f97063fa45c6409b86ba03a4002814f205a2db412d81f503fe0ba40e1809b21f6146c22e855f0759026e0a7835d04b601ec002902d01d22db40fa82e90386026c6bb826d0ab61454133426d81d200141d685590abe13ec133c16101b9026e03d80e903b2375c60b851501360eb42af8292838703a40e1425b81d22db481681df010e096c1748267038701040e1882684cf03a4002826701ba206c3f88513237613ea133c1df010e096c3f884b7013602e212ec0e91bae305c2a184fb0ab6144c87d816181320a4a0a7c00513b6053c87d87f1084a0284874414f824e053a0abc1270659017e22080e9005a13d40b084890852017c210414f885626ec00792330f3e1d8c0a7887f1309053e00981568103053c0c285730101075e68a86d1103a1fac0eb4253871e242c3f8423d81d21e1411e825b04ae021a065c02d16fd00a606580b8800f001c014412b800e04aa128c0071e19091e00385e8848b001c2634243800e128a120c007114108fe003866e8477001c9714239800e141211ac007082102fe00380be8463001c993422d800e47f2112c0070c0108860038fac8433001c3594215800e1e62109c0072111082600387688407001c2f841fd800e1c1a0fbc007080107c60038ca083df001c40b41ed800e19da0f5c0070cc507a60038dc083cf001c1bb41dd800e0dc20edc00706f1075e00385f283a7001c30241d1800e1932019c0070065073600388948223001c13a40df800e1a6206dc0df0222036a0e4c1c9172e0f0c5cc41c9878e0efc5d041c1800e09720dfc0071c8906f600384368377001c14d41b9800e35ba0c1c0072341002e003800a827f07dc0fe813f1d6a060c0f141b78abe1a6c7bb417995722abc53a817915a106d600388028367001c32941b181d21fc404384b708ba15542ae84e31c7e026495341af8eb206ae00386708353001c2b2413f82ba04fa0d3c02b07b5068670e908f0d35064e68380548313001c4474183a58e0b2c9ba88ec82f311144c64173800e403a0a7c17f030904fe96388ec827b01bc09bc0070a3d0456003863c8227044c5bf40d3a3be2e02067c1590261032e1308265026502ee1188d0703f61a2405d408b82320cb203cc58900aa34cc06780d30116065c065801900f1032e02a815b019501e669980cf01a61bbc2c4807905c608a41a38d030cfa0a247a684af0dc21c5427b902a80f31bbc03c8fcb025a359474e40d38aee37e4104811e819f0b840cd8d2b0dfa1c249604035801200d2003c0070182079a039c38d1041001e0f3892d116624b4363800713ba17244e580e500aa16243eb8413026e15e47e280cf01a604544f389e913c611943438e09073e0e8c61f901b00e63e9c189895d1aae177c4ad4137925a1b1c00389dd0b92272c07280550b121f5c4ed89e700de006483184671339039600a89ca81b327a44f189dd13ce278482e89da81a71bd497240cf8af249842ec815d1eea3e4c9bc83df01b103060548164814709bc0f581d4804f009c00280d280e7378c7398df6804f009c5e1802701a601cc06080a9179901ce06086a10b0a034c01380731796028c2c38bbf0e46194c2858d7d041e35445d640c1804e04da039c0cf004f15f40138be901ca034c0a780a90b0e009c051856700e646fc50480c080e71614069802700e603942fa847d066a053c5f7813d2532))) (q (q (ReplayFast.packedGroup 6 0x36c150828b018209ac2ac92a7098213e45c080d3009a0e34133404d83ce1eec5bd90111705009e01d804d004e242c0314027803e009c1738180804f007c196806903ca0134081803b159e05bc02f80e9041a0ba481781c3038a009c077808c804f040c482801b01d2009c2b090f504f9009e1c6801f13760004196855d07fe0184060802717022a1470b91df03923c841ba40618002017c0304069809a018e04c808680c313ec0c2404d803e0cb402f8c1705420a2c01fc0c1139500ee009803b054e007c02f80e9007e305c345886f009a059c0c7901b071d0136074803f01ba017c60b868b09ca000401d804d0abe01b4149804108ba0ffc1028e9f00c90136074803f01ba017c60b868b09ca13e4026803a807f03a401f800700c500fe083801f065a00ec0f2816f01d200fc03082930ac210ac0b3806d00820e344dd80a91df62df2013c5d7004d018601f80610076157c026406380b20102013c0270c31013600f805f01d2043c876818f04dd00fe0838001003e0cb402f803b054e07940b780e9030a13ec02c8d93008216cc482810f08a643ec25e8d7f01be1d8c04f89ba8077007c07480131a3a0b9c709401f8002017c074801f0076375c06e810501fe1a2c0d2803f02f63f2c6ee8201010e1f3c6918cf308ba016428d8040807f00ec6eb80e9003e0374082805f01fe1a2c13f81a50002209c72b87f5000e0ba410081ca807700fc00f8009000203a401d804d0aaa155c2788063104e1fd4698813503ca00540098b8117120a4c215814e80c701342a18c1709e2155c01f801f0012000402f80e902fa0a2c16f801500262e041498d1d08560794105814f1711013600f80e9009a156c2898013052501360348827003e0134035803b007e000427d85610f9e08046f980631f9501a600f804d00d600ec01f80010a2a34c403b84fb02fe3e6c0af404d807600fc07480410a2a01341d6403b803e0004074855d0abe059c036804100260ffc149803b08ba021c6918152807f007c074806909de00fc1d09296807f00fc034c01f002a017c07480dd01020186030913c807f007c00a805f001203a426084f909c615843e781e504162e24034803f008101a600f801500121f3c1058b8909f2017c00081e509823b9c01d803f80b2305c1358092807703a401f801f04023f2c08282d300c9007e000805f01d201a401d803f008205f40c2801f0a2a15641d084fa803f03a401d804100be01a401f817d030a14540bd8029075a13bc482928b003e02d40628087182e3594055401f81d200ec014803f00be01a40be80a10002007c03982df0f0a3474105812505a60524880858d01b10286074803b0082017c034803f02fa00041c6816f0052002400e801b00e60b7c68e81e50416075a01dc0690052000402f80e90142102c01d87f501fa020428a81cb040e0404056801b01650406050806900be03f40408515081600a41d640fd8142102c034805f01d201d417082e5003201ca056c0a100761fd420580690052000402f80e90362081c0568019016701cc1708074815b028402f806900761fd401480010362081c0c284ef120a07940048b89003e02d40e390fa814300240e180750ab2157c050809b8032272a049c1eb01be33dc3c181d5012501a601480e9013602cc2ad855f1e9201a495384f9075901a607480b30abe3d242ad800900be02d4056808702d60794976921f02620064698806904d604440ea89cc8167026c07480a1015a05ac41380e50ac2146c28a90fb02da0372056c0b30402021a050c029000203a414992a70a2611741058153010e099468e409b805203a427880dd0a9a44f4180402981d215e40bf809b01de01342ab84f11bae037414281030052021c1008fcb05d2092408f404d81d2028480d856121f602d402640a187520104207906081370e6c02f857902fe000412e81850212156413584c1001203a47a4838d01421fc4026820b0032026a050c05f0af205fc000825d05160b841a6816f01d2061408485591e920e34163878505be09ac26080090856116c04d80190142440468e81e5015a04e498a8cab01f902b608881d481372e045c491df03ce2e0c5bd8b8d04321ef2049d08b1721001e2ad851b0525000602f80e900021e3c27a84891bae214406e400180be03a404d84470882113400380150026050401f810101ee04140008dd7054206140878ea500123f2c22f8201010e02b456d80930e7a037a066c941042a0332000c0e90136111c2208007028201041c6803f002a004c226844b0856130402f80e9021e00245c08cab035200043ce830316f9043e4088438820303a404d84470882001c0a080410026017c60b8f3501ba4afc03282c70d1503ae16e91b2814b375c14f8184800f001c05280d18012272a062c0990202031404340a581361104223844b01d2001c180856101ca05bc016801f1062113402f80eb010e079494f8d3504ae0b7c08780a504c60344417811d21a618a40208fb70b8904764dd87030cfe06bc4a781230002385c4a081c11405034622084470ac20394418802d003e03ac04381e5089626ec0b780d0821f44e406e40eb80be026460b82a123660a2a068c0df0ec6027e4a789cf0239001e00c80551062026c2268441088e112c215802d00be03a418092a70ac21304072817d014201cc04f82df1a3a) (ReplayFast.packedGroup 6 0x23e1ed8bb081130b7c171828f2011014611990bf027e0cb2020c02d247900ee01080bc802300444f8402f80122dea006c00d16f500a6013802f001226ec01489e500360224209898503220f1c0d480df03d606e40dd87a90f0636fc10e821704220534823831b04a20ccc299846f0fba1ecc65e884901461ba2017c021139500a601381950042006c01483d516f900a60108a8517022df42b88244804f004c00d40218032006e016899d001a1d7c1968021002a00442c6801b0ae6057475d8f750682362417d8133255e047c880819b05aa1a0c000845f00760104071807d0052109c2608051004e00bc3108815066208e2013c027001900be880818b0f6a00bc5944051930a031c23f87b5167500ee2b992f7007500a63af8021001a0cb400a801b02ba00447ba92af220215cc6c482fb023e066c75d806f130a163416a868308be062c0148331102a18845e3802f878e07a2014c1ad178d000e19580028037003419680290af20b4400d402980360034037922f13b5006e0068015130a006c0148115001a0cb475d86568053006c010809d13b5006e3af9123047100464ce800d0ebe0cb401089e9043e11ac008824103ca48fc09981450286037c11f81d10e7a1b8c135809701ee0b62008c00d0ebe004400a899d005a27a419685730af215dc235821f022a06cc64687371b9a025c0288a9b003605e2008c00d00de1d7c1968021005e04644ce802908d6087c04781b3191a1cdc18e8095049e129c0088741016100a6006806f065a008400a80ab1eea2f2c014806281570034037832d00422f2c80a83a9005a112c67582691b0d0086010800d065a3aec29b408f84822672010c08f12d600340108026811f05cc3af406181f2249a011c183049a008a006c9cb001a267403084f5043608540f6826b0e72038408b842880c3272c006899d006a27ac03089ae80b3002401691ad000a1f2c02c400d93962674001821b02ca07345f180c11806018400281d103da06a40fb89af179209ac39c800d03ca023c52a404ba6620a5c225804b013a4cf47664063a02a112c7ff87ef05250166016841301560162001cd990982000c00089df0c720d0c0c4896a8007431400180b500aa26bc4dd875500c6073c059800f017203c41094063800602d402a89bb135e1d5411380b31762003c0314003816a01544d78755005a2efc5e78113235a000a05ac015016902e60d38b80816b02d44d780b9001e00b405f8b8100c62dfa05fc00f005a037c05f87fd179d02fe00782130056277a05cc165168502d63aa8b4d0eaa089c4d780b396fa2eb457080a900c22f32056d22b021902ae0028b64814b003c09b40a1a38207f204fd0950441026645f8eb30b8d024e00781ab0eb205d41ce8235024619040fe408d9aca3dea043cf8909020bba040c40d0c6501ee02e856108823b6c23b8df1097d001e003857302ba160c07d8155036e3a3a03bc55f0d35001e2b980071f5e05547bb4075800225a2039c31f1932076a024c3bd0185001e0ad8583000d009614b8cfb0fa6112c99884e71d9a3b6c61f8049070d0036012800c806f33e401b407185ce04a2035c2dd023501a60048b8080c700ac0b9406184ee085202fcaf7005a2bd202cc36f005a2d12026c0c9022900ee2c1815d102a12e42df4027802a261200fc46703dd006e23580be800f3ebc2df400180be009c97680e5000e000400d808700c6305c1558075003e0b7c3cb401f8036009c97680e900c6039402f8007182e0aac03a80130d15006e0008007004e039441392ed00be006c28a85610a86305c7f8829d05c2007c3cb8074803f001c02f801b004e039400088270a2a15842a18c17003e3fc414f820d09de43ec22d83ac8003009c00f805f0f9e000401d90fb08a64a7c1a6403b8076305c01380590f9d00ee0008007004e1f3c02f829d05c20d32000c007004e1f3c00d801f00be000420390fb1fe20a7c229820c8037001c02f80a4800312f425d87cf00f6000400f832d00be03a49458013047a009c72b81e50ab6001c072882725da13047738521074a0dfc203805b04d60a7c14e838f059601c45cd867f07ca037c3b1801b019a26ec96f812080370cb413a4007804e039441380070a2a13e41d6801b000e13c401380e5003e017c009901b080e063c13f838e8037009c0728827000e14542788561003e017c00d901b21f6094c05a818e8037009c413800709f203941384007804e039441392ed003e017c07480dd00c600ec00b801b254a01d40038557253e472c16d83ac807703a406e80631bae0a1413f8027018200ec0268061003e0cb45428027104e0e940698063071a0394976805f2036116c18583050a9e153494f820d033e097c13180691d2a4b6c2e1406984e62e02031c02701ca209c97687f1010e1f3c28d8561020e040c03a82e70171013607480dd004e00ec0268061a1f60166130816c809b375c13f80e901ba009c0728827003e017c28d804d041a114c2b083ad0a9a44f2026c02705ce0d3201dc0e901ba009c02c92ec804f007c075805f01d200ec01380db05420a2c3c3801f00be03a4013804d031e043a026c02701d200ec02f8001003e0cb406d826b05420a2c0608063071a2e04069804d09824a9c2aa80610759018e01d801f01d2009c06d82a104cd018601d8001003e0cb402f80e9004e)) (q (ReplayFast.packedGroup 6 0x4410489ae800b0044005800f0329000e0058011000600040024003822a0004001800700ae00c2006c0031309002e4dd80090021000e016800b002200240018a3f169e02540b1400380160044002800d0426000a002c0050a390036005800d014e000c0128085008d00360088005001a005400880a90016147400c801b14922f245e686071781006e001800b012a0f6c5264019800600340058085007900563aa8003044e009c005809e800700b4008818d005a002c525800301262f5a001c02d0016292c1ce80030022016400a804102562f3a00ac02d0016008a006c04f000d002e00680130016004600189ca8017001400a8007044e002c00180110ab248ac1f48019084e10a42a380e7003603b4486936b2425006e000800b0006001c022804300fa016c1258b9b0bae022200cc00707d248ac000800b000614f42a084e9084a039c044890d049603b465440119e8e00040088007044e002c001802d08061304280806b2522043465b8fa90032109422f84991ac20d1404182e903f6039c4d783b307a6000c5c080cb005601ca00cc00b0806000c0088007044e3d1c000850100d632dc7d4810d002a110472f806d01ea010c06880ec802b0044003800b00063d2c1d6855907ae01b420484030002014c280819d0bae32dc7d486150ace484c1e989ca8023002c001800720923f0c1f1871d1272139c27a8d3f002611040068345251a092c01c8053033a06649348cb6801b004c00d89d88017001c033800b1d7600440058007218a004c0048585005a00047a3800d006e33b47bc81fb015a1bbc748835500f603d417440118016001c862801300120004006806b006d002e00580070b0a1d540098005001a0044951805c8023005400882d6802b11dc21e84248023001c1eb806d02ce0ea402180ed03320714032805326aa186c06a9036801b000c006400b8002000c003802d0026004400a800b06cd00560098011002a26ba008c01b1282096400d8010802b000c003802d002a002c5be40158006001c016800b017100460478bac800700540088021000e019c00c80030b12015401a92af1eea01741148237005e00a40168f7d1e8e3e54693937505d20d1c08f812d032e14042b48429084e19e403e816921ad00d602a8011000e00640108003006a05740ad81590dfa0ba47be8f94806b004400c801b000e0084001802900aa162475d8f4700ce00b4043802f007e137c0a4819b032e1cc42b4857300f2496c148813b0a0200d4213806f012100be0008021802a1d7c01080110032006c01480810139008675d8054802300a401d8029065a431400380110ae6459c0ae801500e2008400c8f751f2600bc00d8f0122021cc40008063011a0b3c01a806f022a00fe31d8a8c806b006c5798b3113a226146088901181900860148015006a00fc0108171009900fe75d832c806b00a40108080802300a419680070b1200d467e8579005a1e3c00c801b0022496c01f8c0700de0e4c0da403f805200d43c780150032022c008403580320054014832d218a006c01a802d007e307460d8c19182a1a1c36881ab0f220c1c321403f80520cb400d808b177600fc00d89f2807f006c0d4899f0f52006c0169055009627ba01ac029098200d400a801900221d7c66b8984806b00d4196841f0efa117c27a84e7004200b41aa8029002a496c00c810b037e0a4400385f5005a104c249805f130a018405b4035884a136c27380070b1200d42208254806b001c2ec83870e0210242fe402f800e065c0cd832d02623e4c3988d5a8053001c2c48051003200a4111802f065a051c7be8007005a347c0fd921300fe020c2b480d70882061c214402f865a00a4111822b003207ec0f082a3017500a600a8192800f0124003802903c6077c051803f000e00a46a8803500ee025c5c6802f1711025e00480971286026204bcbe7005e2f8a01ac007005235444e58097006a27aa04bc9e7005f001c01481df03ca078c13580f31d661f62014c049012e1d7a003c75f009200a44ec802f000e1d7c042c09512d5001e003802f80ee276a003c75f005e26ec00780ab014a08bc1618007041e02bc0dc81a903160544056808500da0f4403240af805e26ec00780a5000e083c4c2875f037206a406f819102a20ca2055c02f00ee001c3af89bb0152083c02481bd0296276c0078239066206cc40581ed105227ac4f489e50f2a1b9418c866b114e074a003c0071395029603b802f1286277c04cc9db0ebe02644f24077a5460122017c0490ae6484c02480070ebe00a4017400780ee0cb402480ab000e3aec114815d0ae608dc08f80a4815701246b3832c814b01243af8029013f2eb4040c095148d01de1118051013e0cb2003c32d02ba15cc2c18007019e04bc12b80fb010201dc319408181f602042e1409f8092160c016857302ba1fec07d81a1000e3ddc71c840d013d028e19681f307f9027e0578352809301243af404b80960042045c2431309012604589bb1d7601244ed409d80a2006400d8bac8117012403ac08b00d3276c00289ca8093278c02480a51375012604a813d0092002419a8a85035a2e1a024c009002a004c00d8b7b002a004c00483351336274c02480690f1e08ec4eb8075006d01261c98048812b02542158234812f00a44ec409584421efc04f8427098208944d784f513bd) (q (ReplayFast.packedGroup 2 0x342bc89ba801b001c068800b13ba00cc14c400b800226ec00e80d0800f26ec000c119065a01a4002822d0eb200044b58203048e08d44f189e7085615bc1ce81750142149a000c075000a046419689cb000202a44d789eb0352003c8bb81ed198e2614009801713ba1cb44ce400593c2000e0028003001a) (ReplayFast.packedGroup 1 0x70012272c14c8005000e000c00589dd000208c46b389e28007001c004800b13ba001400089e7086a007c04d899c8003000c4f089db0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31014 : (runProg 6 (evenMask 217) (s31014,get4 s31014 0) p31014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h57 h67 h68 h74 h85 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z5981 u4 4) u21 21) u68 68) u85 85)
  have u80 := (R (R (R (R Z5982 u4 4) u21 21) u68 68) u85 85)
  have u64 := (R (R (R (R Z5983 u4 4) u21 21) u68 68) u85 85)
  have u128 := (R (R (R (R Z5984 u4 4) u21 21) u68 68) u85 85)
  have u54 := (R (R (R (R (R Z6824 u4 4) u21 21) u68 68) u85 85) u118 118)
  have good : Claims4 f s31014 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u74 Z1347 74),(R (R Z6844 u4 4) u68 68),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2061 112),(R (R Z7685 u21 21) u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z2803⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4279,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1504,Z7086,Z1504,Z1504⟩,Z2227,(R Z3049 u121 121)⟩,⟨⟨Z762,Z4865,Z762,Z762⟩,⟨(R Z1736 u50 50),Z7360,(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2345,(R Z3260 u128 128)⟩,⟨⟨(R (R Z1143 u85 85) u118 118),(R (R Z6734 u4 4) u68 68),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1911,(R (R Z7570 u21 21) u85 85),Z1911,Z1911⟩,(R u113 Z2604 113),Z3560⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3848,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,(R (R Z6866 u4 4) u68 68),Z1380,Z1380⟩,⟨(R (R Z2130 u97 97) u121 121),Z7729,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z2840⟩,⟨⟨(R u67 Z547 67),Z4387,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1547 96),Z7119,(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u48 Z2253 48),Z3105⟩,⟨⟨(R Z907 u50 50),Z5247,(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1796,(R (R Z7425 u21 21) u85 85),Z1796,Z1796⟩,(R u112 Z2388 112),Z3337⟩,⟨⟨(R Z1196 u85 85),(R (R Z6769 u4 4) u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1954,Z7608,Z1954,Z1954⟩,Z2660,Z3642⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3875,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1409,Z6951,Z1409,Z1409⟩,⟨(R u74 Z2166 74),Z7767,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z2965⟩,⟨⟨Z628,Z4523,Z628,Z628⟩,⟨(R u32 Z1580 32),Z7148,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2295,Z3145⟩,⟨⟨Z967,Z5492,Z967,Z967⟩,⟨(R Z1841 u4 4),Z7485,(R Z1841 u4 4),(R Z1841 u4 4)⟩,(R u112 Z2430 112),Z3433⟩,⟨⟨(R u96 Z1238 96),(R (R Z6798 u4 4) u68 68),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1992,(R (R Z7644 u21 21) u85 85),Z1992,Z1992⟩,Z2677,Z3670⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4159,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u96 Z1451 96),Z7005,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2193,Z7804,Z2193,Z2193⟩,Z2999⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4647,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1645 96),(R (R Z7333 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2329,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z1024,(R (R Z6713 u4 4) u68 68),Z1024,Z1024⟩,⟨Z1875,Z7520,Z1875,Z1875⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3495⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R (R Z6822 u4 4) u21 21) u68 68) u85 85),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨Z2018,(R (R Z7663 u21 21) u85 85),Z2018,Z2018⟩,(R u54 Z2742 54),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3813,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨Z1351,(R (R Z6849 u4 4) u68 68),Z1351,Z1351⟩,⟨(R u112 Z2070 112),Z7689,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z2813 u51 51)⟩,⟨⟨Z512,Z4311,Z512,Z512⟩,⟨(R Z1513 u85 85),Z7104,(R Z1513 u85 85),(R Z1513 u85 85)⟩,Z2231,Z3066⟩,⟨⟨(R Z771 u80 80),Z5100,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1752,Z7371,Z1752,Z1752⟩,(R u48 Z2350 48),Z3318⟩,⟨⟨(R Z1147 u118 118),(R (R Z6738 u4 4) u68 68),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z7575 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u113 Z2614 113),Z3613⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3855,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1395,(R (R Z6872 u4 4) u68 68),Z1395,Z1395⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z7738,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,Z2872⟩,⟨⟨(R u67 Z558 67),Z4403,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨(R u96 Z1557 96),Z7127,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2261 48),Z3121⟩,⟨⟨Z924,Z5260,Z924,Z924⟩,⟨Z1808,(R (R Z7430 u21 21) u85 85),Z1808,Z1808⟩,(R u48 Z2402 48),Z3372⟩,⟨⟨(R Z1200 u85 85),(R (R Z6777 u4 4) u68 68),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1963,Z7616,Z1963,Z1963⟩,Z2665,Z3649⟩⟩,⟨⟨⟨Z308,Z3885,Z308,Z308⟩,⟨(R u32 Z1418 32),(R (R Z6972 u21 21) u85 85),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,Z7774,Z2170,Z2170⟩,(R (R Z2971 u50 50) u57 57)⟩,⟨⟨Z638,Z4551,Z638,Z638⟩,⟨(R u96 Z1601 96),Z7155,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2306,(R Z3154 u121 121)⟩,⟨⟨(R Z984 u81 81),Z5532,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1847,Z7494,Z1847,Z1847⟩,(R u112 Z2434 112),Z3443⟩,⟨⟨(R u96 Z1245 96),(R (R Z6805 u4 4) u68 68),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1998,(R (R Z7649 u21 21) u85 85),Z1998,Z1998⟩,Z2681,Z3699⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u16 16),Z4211,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨(R u96 Z1458 96),Z7014,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,Z7814,Z2205,Z2205⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R u74 Z702 74),Z4695,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7337 u21 21) u85 85),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,Z2333,(R Z3234 u64 64)⟩,⟨⟨(R Z1038 u68 68),(R (R Z6718 u4 4) u68 68),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1885,Z7531,Z1885,Z1885⟩,(R u113 Z2507 113),Z3501⟩,⟨⟨Z1311,(R (R (R (R Z6827 u4 4) u21 21) u68 68) u85 85),Z1311,Z1311⟩,⟨Z2023,(R (R Z7667 u21 21) u85 85),Z2023,Z2023⟩,(R u54 Z2750 54),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3824,(R (R Z61 u4 4) u10 10),(R (R Z61 u4 4) u10 10)⟩,⟨Z1362,(R (R Z6856 u4 4) u68 68),Z1362,Z1362⟩,⟨(R u112 Z2076 112),Z7696,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2820⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4339,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1517 u85 85),(R (R Z7109 u21 21) u85 85),(R Z1517 u85 85),(R Z1517 u85 85)⟩,Z2235,Z3086⟩,⟨⟨(R Z775 u80 80),Z5212,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1761 u66 66) u97 97),Z7386,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,(R u48 Z2362 48),Z3322⟩,⟨⟨Z1167,(R (R Z6745 u4 4) u68 68),Z1167,Z1167⟩,⟨(R u54 Z1927 54),Z7587,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2645,Z3618⟩⟩,⟨⟨⟨Z259,Z3861,Z259,Z259⟩,⟨Z1400,(R (R Z6889 u21 21) u85 85),Z1400,Z1400⟩,⟨Z2141,Z7744,Z2141,Z2141⟩,(R (R Z2888 u118 118) u128 128)⟩,⟨⟨(R (R (R Z591 u4 4) u10 10) u16 16),Z4419,(R (R (R Z591 u4 4) u10 10) u16 16),(R (R (R Z591 u4 4) u10 10) u16 16)⟩,⟨(R u96 Z1561 96),Z7133,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2275 112),(R Z3128 u57 57)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5310,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1818,Z7434,Z1818,Z1818⟩,(R u48 Z2406 48),Z3388⟩,⟨⟨(R u32 Z1210 32),(R (R Z6782 u4 4) u68 68),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1976 u118 118),(R (R Z7635 u21 21) u85 85),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2669,Z3656⟩⟩,⟨⟨⟨Z315,Z3995,Z315,Z315⟩,⟨(R u32 Z1430 32),(R (R Z6976 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2177 74),Z7781,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z2988⟩,⟨⟨(R Z644 u9 9),Z4579,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1605 96),Z7161,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2313,(R u54 Z3163 54)⟩,⟨⟨Z996,Z5603,Z996,Z996⟩,⟨Z1858,(R (R Z7504 u21 21) u85 85),Z1858,Z1858⟩,Z2453,Z3451⟩,⟨⟨Z1255,(R (R Z6811 u4 4) u68 68),Z1255,Z1255⟩,⟨Z2007,(R (R Z7653 u21 21) u85 85),Z2007,Z2007⟩,(R u49 Z2692 49),Z3706⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u80 80),Z4231,(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1476,Z7055,Z1476,Z1476⟩,⟨Z2214,Z7827,Z2214,Z2214⟩,Z3031⟩,⟨⟨(R u74 Z714 74),Z4715,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7342 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2337,Z3249⟩,⟨⟨(R u54 Z1108 54),(R (R Z6722 u4 4) u68 68),(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1892,Z7540,Z1892,Z1892⟩,(R u113 Z2551 113),Z3509⟩,⟨⟨(R Z1333 u10 10),(R (R Z6831 u4 4) u68 68),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2030,(R (R Z7672 u21 21) u85 85),Z2030,Z2030⟩,(R u54 (R Z2757 u50 50) 54),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3831,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1372,(R (R Z6861 u4 4) u68 68),Z1372,Z1372⟩,⟨(R (R Z2107 u9 9) u57 57),Z7702,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z2836⟩,⟨⟨(R u67 Z543 67),Z4367,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u32 Z1521 32),(R (R Z7114 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2240,(R Z3099 u128 128)⟩,⟨⟨Z883,Z5225,Z883,Z883⟩,⟨Z1770,Z7412,Z1770,Z1770⟩,(R u112 Z2378 112),Z3327⟩,⟨⟨Z1184,(R (R Z6765 u4 4) u68 68),Z1184,Z1184⟩,⟨(R u54 Z1934 54),Z7601,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R Z2649 u50 50) u51 51),Z3633⟩⟩,⟨⟨⟨Z288,Z3869,Z288,Z288⟩,⟨Z1405,Z6924,Z1405,Z1405⟩,⟨(R Z2158 u10 10),Z7750,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z2946⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z4483,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u32 Z1575 32),Z7139,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2285 112),Z3134⟩,⟨⟨Z941,Z5440,Z941,Z941⟩,⟨Z1826,Z7446,Z1826,Z1826⟩,(R u48 Z2410 48),Z3427⟩,⟨⟨(R u96 Z1229 96),(R (R Z6793 u4 4) u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1984,(R (R Z7640 u21 21) u85 85),Z1984,Z1984⟩,Z2673,Z3663⟩⟩,⟨⟨⟨(R u67 Z331 67),Z4035,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨(R u96 Z1444 96),(R (R Z6981 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2181 74),Z7795,(R u74 Z2181 74),(R u74 Z2181 74)⟩,(R Z2994 u121 121)⟩,⟨⟨Z660,Z4631,Z660,Z660⟩,⟨Z1624,(R (R Z7308 u21 21) u85 85),Z1624,Z1624⟩,Z2319,(R (R Z3205 u118 118) u128 128)⟩,⟨⟨Z1016,Z5715,Z1016,Z1016⟩,⟨(R Z1869 u68 68),(R (R Z7509 u21 21) u85 85),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R u112 Z2474 112),Z3488⟩,⟨⟨Z1281,(R (R (R (R Z6818 u4 4) u21 21) u68 68) u85 85),Z1281,Z1281⟩,⟨Z2014,(R (R Z7658 u21 21) u85 85),Z2014,Z2014⟩,(R u113 Z2719 113),Z3719⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4251,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1490 u21 21),Z7067,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2219,Z7832,Z2219,Z2219⟩,Z3044⟩,⟨⟨Z735,Z4731,Z735,Z735⟩,⟨Z1727,Z7354,Z1727,Z1727⟩,Z2341,Z3253⟩,⟨⟨(R Z1116 u21 21),(R (R Z6729 u4 4) u68 68),(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1897,Z7563,Z1897,Z1897⟩,(R u113 Z2558 113),Z3536⟩,⟨⟨(R u74 Z1339 74),(R (R Z6838 u4 4) u68 68),(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2041 48),(R (R Z7677 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z2795,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3794,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1348,(R (R Z6846 u4 4) u68 68),Z1348,Z1348⟩,⟨(R u112 Z2064 112),(R (R Z7686 u21 21) u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z2807⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4299,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1505,Z7094,Z1505,Z1505⟩,Z2228,(R Z3051 u121 121)⟩,⟨⟨Z763,Z4901,Z763,Z763⟩,⟨(R Z1737 u50 50),Z7361,(R Z1737 u50 50),(R Z1737 u50 50)⟩,Z2346,(R Z3261 u128 128)⟩,⟨⟨(R (R Z1144 u85 85) u118 118),(R (R Z6735 u4 4) u68 68),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z1918 u97 97),(R (R Z7571 u21 21) u85 85),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u113 Z2605 113),Z3561⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3849,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1388,(R (R Z6867 u4 4) u68 68),Z1388,Z1388⟩,⟨(R (R Z2131 u73 73) u97 97),Z7733,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,(R u54 Z2841 54)⟩,⟨⟨(R u67 Z555 67),Z4391,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨(R u96 Z1548 96),Z7120,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u48 Z2255 48),Z3108⟩,⟨⟨(R Z908 u50 50),Z5248,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R u67 Z1798 67),(R (R Z7426 u21 21) u85 85),(R u67 Z1798 67),(R u67 Z1798 67)⟩,(R u112 Z2389 112),Z3338⟩,⟨⟨(R Z1197 u85 85),(R (R Z6770 u4 4) u68 68),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1955,Z7611,Z1955,Z1955⟩,Z2662,Z3644⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3880,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1410,Z6960,Z1410,Z1410⟩,⟨Z2167,Z7769,Z2167,Z2167⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨Z632,Z4531,Z632,Z632⟩,⟨(R u32 Z1582 32),Z7151,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2301,Z3147⟩,⟨⟨(R u67 Z968 67),Z5506,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1843 u4 4),(R (R Z7489 u21 21) u85 85),(R Z1843 u4 4),(R Z1843 u4 4)⟩,(R u112 Z2431 112),Z3434⟩,⟨⟨(R u96 Z1241 96),(R (R Z6799 u4 4) u68 68),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1993,(R (R Z7645 u21 21) u85 85),Z1993,Z1993⟩,Z2678,Z3683⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4187,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u96 Z1452 96),Z7009,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,Z7805,Z2202,Z2202⟩,Z3005⟩,⟨⟨Z671,Z4663,Z671,Z671⟩,⟨(R u96 Z1648 96),(R (R Z7334 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2330,Z3211⟩,⟨⟨Z1028,(R (R Z6715 u4 4) u68 68),Z1028,Z1028⟩,⟨Z1879,Z7521,Z1879,Z1879⟩,(R u49 Z2500 49),Z3496⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R (R Z6823 u4 4) u21 21) u68 68) u85 85),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨Z2019,(R (R Z7664 u21 21) u85 85),Z2019,Z2019⟩,(R u54 Z2743 54),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u74 Z1353 74),(R (R Z6850 u4 4) u68 68),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2071 112),Z7693,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z2815⟩,⟨⟨Z519,Z4315,Z519,Z519⟩,⟨(R Z1514 u85 85),Z7105,(R Z1514 u85 85),(R Z1514 u85 85)⟩,Z2232,(R Z3075 u64 64)⟩,⟨⟨(R Z772 u80 80),Z5116,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1755,Z7375,Z1755,Z1755⟩,(R u48 Z2351 48),Z3319⟩,⟨⟨Z1148,(R (R Z6740 u4 4) u68 68),Z1148,Z1148⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z7576 u21 21) u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u113 Z2615 113),Z3614⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3856,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1397,(R (R Z6873 u4 4) u68 68),Z1397,Z1397⟩,⟨Z2136,Z7740,Z2136,Z2136⟩,Z2873⟩,⟨⟨(R Z561 u73 73),Z4407,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1558 96),Z7128,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2269 112),Z3125⟩,⟨⟨Z927,Z5266,Z927,Z927⟩,⟨(R u67 Z1809 67),(R (R Z7431 u21 21) u85 85),(R u67 Z1809 67),(R u67 Z1809 67)⟩,(R u48 Z2403 48),Z3375⟩,⟨⟨(R u32 Z1203 32),(R (R Z6778 u4 4) u68 68),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1968,Z7627,Z1968,Z1968⟩,Z2666,Z3651⟩⟩,⟨⟨⟨Z309,Z3886,Z309,Z309⟩,⟨(R u32 Z1419 32),(R (R Z6973 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2171 74),Z7775,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z2983⟩,⟨⟨(R Z639 u9 9),Z4559,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1602 96),Z7156,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2308,(R Z3156 u121 121)⟩,⟨⟨Z989,Z5536,Z989,Z989⟩,⟨Z1850,(R (R Z7501 u21 21) u85 85),Z1850,Z1850⟩,(R u112 Z2435 112),Z3445⟩,⟨⟨(R u96 Z1247 96),(R (R (R (R Z6806 u4 4) u21 21) u68 68) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1999,(R (R Z7650 u21 21) u85 85),Z1999,Z1999⟩,(R u54 (R u49 Z2682 49) 54),Z3701⟩⟩,⟨⟨⟨Z382,Z4215,Z382,Z382⟩,⟨Z1466,Z7015,Z1466,Z1466⟩,⟨Z2209,Z7819,Z2209,Z2209⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨(R u74 Z703 74),Z4707,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7339 u21 21) u85 85),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2334,(R Z3235 u64 64)⟩,⟨⟨(R Z1039 u68 68),(R (R (R (R Z6719 u4 4) u21 21) u68 68) u85 85),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1886,Z7532,Z1886,Z1886⟩,(R u113 Z2511 113),Z3503⟩,⟨⟨Z1312,(R (R (R (R Z6828 u4 4) u21 21) u68 68) u85 85),Z1312,Z1312⟩,⟨Z2024,(R (R Z7669 u21 21) u85 85),Z2024,Z2024⟩,(R u54 Z2754 54),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3825,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1363,(R (R Z6857 u4 4) u68 68),Z1363,Z1363⟩,⟨Z2083,Z7697,Z2083,Z2083⟩,Z2821⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4355,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1518 u85 85),(R (R Z7110 u21 21) u85 85),(R Z1518 u85 85),(R Z1518 u85 85)⟩,Z2236,Z3087⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5219,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7393,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,(R u112 Z2375 112),Z3323⟩,⟨⟨(R Z1170 u21 21),(R (R Z6746 u4 4) u68 68),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u54 Z1930 54),Z7589,(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2646,Z3619⟩⟩,⟨⟨⟨Z263,Z3863,Z263,Z263⟩,⟨Z1401,Z6893,Z1401,Z1401⟩,⟨Z2142,Z7745,Z2142,Z2142⟩,(R (R Z2890 u118 118) u128 128)⟩,⟨⟨(R u74 Z594 74),Z4423,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1572,Z7134,Z1572,Z1572⟩,(R u112 Z2279 112),(R Z3130 u57 57)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5338,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1820,Z7435,Z1820,Z1820⟩,(R u48 Z2407 48),Z3394⟩,⟨⟨(R u32 Z1212 32),(R (R Z6783 u4 4) u68 68),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1977,(R (R Z7636 u21 21) u85 85),Z1977,Z1977⟩,Z2670,Z3658⟩⟩,⟨⟨⟨Z320,Z4019,Z320,Z320⟩,⟨(R u32 Z1431 32),(R (R Z6978 u21 21) u85 85),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2178 74),Z7783,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z2991⟩,⟨⟨Z647,Z4587,Z647,Z647⟩,⟨(R u96 Z1606 96),(R (R Z7295 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2314,(R u54 Z3166 54)⟩,⟨⟨Z998,Z5662,Z998,Z998⟩,⟨(R Z1866 u68 68),(R (R Z7505 u21 21) u85 85),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3452⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R Z6814 u4 4) u68 68),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2009,(R (R Z7654 u21 21) u85 85),Z2009,Z2009⟩,(R u49 Z2693 49),Z3708⟩⟩,⟨⟨⟨(R Z403 u80 80),Z4239,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1478,(R (R Z7056 u21 21) u85 85),Z1478,Z1478⟩,⟨Z2215,Z7828,Z2215,Z2215⟩,Z3034⟩,⟨⟨(R u74 Z715 74),Z4719,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1712,Z7343,Z1712,Z1712⟩,Z2338,Z3250⟩,⟨⟨(R u54 Z1111 54),(R (R Z6723 u4 4) u68 68),(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1893,Z7543,Z1893,Z1893⟩,(R u113 Z2552 113),Z3510⟩,⟨⟨Z1335,(R (R Z6833 u4 4) u68 68),Z1335,Z1335⟩,⟨(R u48 Z2035 48),(R (R Z7674 u21 21) u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u54 (R Z2759 u50 50) 54),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3842,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1374,(R (R Z6862 u4 4) u68 68),Z1374,Z1374⟩,⟨(R (R Z2108 u9 9) u57 57),Z7703,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z2837⟩,⟨⟨Z544,Z4375,Z544,Z544⟩,⟨(R u32 Z1533 32),(R (R Z7115 u21 21) u85 85),(R u32 Z1533 32),(R u32 Z1533 32)⟩,Z2242,(R Z3101 u128 128)⟩,⟨⟨Z897,Z5231,Z897,Z897⟩,⟨(R (R Z1788 u3 3) u51 51),Z7421,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u112 Z2385 112),Z3328⟩,⟨⟨Z1192,(R (R Z6766 u4 4) u68 68),Z1192,Z1192⟩,⟨(R u54 Z1936 54),Z7602,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R (R Z2650 u50 50) u51 51),Z3637⟩⟩,⟨⟨⟨Z289,Z3870,Z289,Z289⟩,⟨Z1406,Z6925,Z1406,Z1406⟩,⟨(R Z2162 u10 10),Z7751,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z2958⟩,⟨⟨Z618,Z4487,Z618,Z618⟩,⟨(R u32 Z1576 32),Z7142,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2286 112),Z3139⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5441,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1830,Z7449,Z1830,Z1830⟩,(R u48 Z2411 48),Z3428⟩,⟨⟨(R u96 Z1232 96),(R (R (R (R Z6794 u4 4) u21 21) u68 68) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1988,(R (R Z7641 u21 21) u85 85),Z1988,Z1988⟩,Z2674,Z3665⟩⟩,⟨⟨⟨(R u67 Z332 67),Z4047,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u96 Z1445 96),Z6992,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2182 74),Z7797,(R u74 Z2182 74),(R u74 Z2182 74)⟩,(R Z2995 u121 121)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4635,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7320 u21 21) u85 85),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,Z2326,(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z1017,Z5857,Z1017,Z1017⟩,⟨(R Z1870 u68 68),(R (R Z7510 u21 21) u85 85),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R u112 Z2477 112),Z3489⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R (R (R (R Z6819 u4 4) u21 21) u68 68) u85 85),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2015,(R (R Z7659 u21 21) u85 85),Z2015,Z2015⟩,(R u113 Z2724 113),Z3722⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4255,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1498,(R (R Z7070 u21 21) u85 85),Z1498,Z1498⟩,⟨Z2223,Z7839,Z2223,Z2223⟩,(R Z3046 u121 121)⟩,⟨⟨(R Z748 u16 16),Z4749,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1730,Z7355,Z1730,Z1730⟩,Z2342,Z3254⟩,⟨⟨Z1133,(R (R Z6730 u4 4) u68 68),Z1133,Z1133⟩,⟨Z1899,(R (R Z7567 u21 21) u85 85),Z1899,Z1899⟩,(R Z2574 u118 118),Z3555⟩,⟨⟨(R u74 Z1341 74),(R (R Z6839 u4 4) u68 68),(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2047 48),(R (R Z7682 u21 21) u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z2797,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u74 Z1349 74),(R (R Z6847 u4 4) u68 68),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2065 112),(R (R Z7687 u21 21) u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z2808 u51 51)⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4301,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1508,(R (R Z7095 u21 21) u85 85),Z1508,Z1508⟩,Z2229,Z3052⟩,⟨⟨Z764,Z5060,Z764,Z764⟩,⟨Z1749,Z7363,Z1749,Z1749⟩,Z2347,(R Z3262 u128 128)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R (R (R Z6736 u4 4) u21 21) u68 68) u85 85),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7572 u21 21) u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u113 Z2612 113),Z3564⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3852,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1389,(R (R Z6870 u4 4) u68 68),Z1389,Z1389⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z7734,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,(R u54 Z2852 54)⟩,⟨⟨(R u67 Z556 67),Z4395,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨(R u96 Z1549 96),Z7122,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2259 48),Z3114⟩,⟨⟨Z920,Z5249,Z920,Z920⟩,⟨Z1799,(R (R Z7427 u21 21) u85 85),Z1799,Z1799⟩,(R u112 Z2390 112),Z3339⟩,⟨⟨(R Z1198 u85 85),(R (R Z6771 u4 4) u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1957,Z7614,Z1957,Z1957⟩,Z2663,Z3645⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3881,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1411,Z6963,Z1411,Z1411⟩,⟨Z2168,Z7770,Z2168,Z2168⟩,(R (R Z2968 u50 50) u57 57)⟩,⟨⟨Z633,Z4535,Z633,Z633⟩,⟨(R u96 Z1599 96),Z7152,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2302,(R Z3152 u121 121)⟩,⟨⟨(R u67 Z970 67),Z5521,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1845,Z7492,Z1845,Z1845⟩,(R u112 Z2432 112),Z3437⟩,⟨⟨(R u96 Z1242 96),(R (R Z6802 u4 4) u68 68),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1995,(R (R Z7646 u21 21) u85 85),Z1995,Z1995⟩,Z2679,Z3684⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4199,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1456 96),Z7010,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,Z7806,Z2203,Z2203⟩,Z3009⟩,⟨⟨(R Z695 u16 16),Z4671,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u96 Z1649 96),(R (R Z7335 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2331,Z3222⟩,⟨⟨Z1030,(R (R Z6716 u4 4) u68 68),Z1030,Z1030⟩,⟨Z1880,Z7522,Z1880,Z1880⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3498⟩,⟨⟨Z1307,(R (R (R (R Z6825 u4 4) u21 21) u68 68) u85 85),Z1307,Z1307⟩,⟨Z2020,(R (R Z7665 u21 21) u85 85),Z2020,Z2020⟩,(R u54 Z2744 54),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1355,(R (R Z6852 u4 4) u68 68),Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z7694,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z2816⟩,⟨⟨Z522,Z4323,Z522,Z522⟩,⟨Z1515,(R (R Z7107 u21 21) u85 85),Z1515,Z1515⟩,Z2233,(R Z3077 u64 64)⟩,⟨⟨(R Z773 u80 80),Z5122,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1759 u97 97),Z7379,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u48 Z2359 48),Z3320⟩,⟨⟨Z1154,(R (R Z6742 u4 4) u68 68),Z1154,Z1154⟩,⟨Z1924,(R (R Z7577 u21 21) u85 85),Z1924,Z1924⟩,(R u113 Z2616 113),Z3615⟩⟩,⟨⟨⟨(R Z218 u21 21),Z3857,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨Z1398,(R (R Z6882 u4 4) u68 68),Z1398,Z1398⟩,⟨Z2138,Z7741,Z2138,Z2138⟩,Z2876⟩,⟨⟨Z565,Z4411,Z565,Z565⟩,⟨(R u96 Z1559 96),Z7130,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2273 112),(R Z3126 u57 57)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5274,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u67 Z1811 67),(R (R Z7432 u21 21) u85 85),(R u67 Z1811 67),(R u67 Z1811 67)⟩,(R u48 Z2404 48),Z3384⟩,⟨⟨(R u32 Z1206 32),(R (R Z6780 u4 4) u68 68),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1971 u118 118),(R (R Z7633 u21 21) u85 85),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2667,Z3653⟩⟩,⟨⟨⟨Z310,Z3983,Z310,Z310⟩,⟨(R u32 Z1424 32),(R (R Z6974 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2172 74),Z7776,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z2986⟩,⟨⟨(R Z640 u9 9),Z4575,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1603 96),Z7157,(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2310,(R Z3157 u121 121)⟩,⟨⟨Z990,Z5541,Z990,Z990⟩,⟨Z1852,(R (R Z7502 u21 21) u85 85),Z1852,Z1852⟩,(R u112 Z2436 112),Z3446⟩,⟨⟨Z1250,(R (R Z6807 u4 4) u68 68),Z1250,Z1250⟩,⟨Z2004,(R (R Z7651 u21 21) u85 85),Z2004,Z2004⟩,(R u54 (R u49 Z2686 49) 54),Z3703⟩⟩,⟨⟨⟨Z383,Z4223,Z383,Z383⟩,⟨Z1472,Z7016,Z1472,Z1472⟩,⟨Z2211,Z7821,Z2211,Z2211⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R u74 Z704 74),Z4709,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7340 u21 21) u85 85),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2335,(R Z3236 u64 64)⟩,⟨⟨(R Z1040 u68 68),(R (R Z6720 u4 4) u68 68),(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1887,Z7538,Z1887,Z1887⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z3505⟩,⟨⟨Z1314,(R (R Z6829 u4 4) u68 68),Z1314,Z1314⟩,⟨Z2025,(R (R Z7670 u21 21) u85 85),Z2025,Z2025⟩,(R u54 (R Z2755 u50 50) 54),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3826,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1368,(R (R Z6859 u4 4) u68 68),Z1368,Z1368⟩,⟨Z2084,Z7699,Z2084,Z2084⟩,Z2834⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4359,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1519,(R (R Z7111 u21 21) u85 85),Z1519,Z1519⟩,Z2237,Z3092⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5223,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z7399 u21 21) u85 85),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,(R u112 Z2376 112),Z3325⟩,⟨⟨(R Z1172 u21 21),(R (R Z6747 u4 4) u68 68),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1931,Z7595,Z1931,Z1931⟩,Z2647,Z3620⟩⟩,⟨⟨⟨Z272,Z3866,Z272,Z272⟩,⟨Z1402,Z6894,Z1402,Z1402⟩,⟨Z2144,Z7746,Z2144,Z2144⟩,(R Z2891 u128 128)⟩,⟨⟨(R u74 Z595 74),Z4459,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u32 Z1573 32),Z7135,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2280 112),(R Z3131 u57 57)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5368,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1821,Z7440,Z1821,Z1821⟩,(R u48 Z2408 48),Z3399⟩,⟨⟨(R u32 Z1219 32),(R (R Z6785 u4 4) u68 68),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1978,(R (R Z7637 u21 21) u85 85),Z1978,Z1978⟩,Z2671,Z3660⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4023,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u32 Z1432 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,Z7791,Z2179,Z2179⟩,Z2992⟩,⟨⟨Z648,Z4623,Z648,Z648⟩,⟨(R u96 Z1607 96),Z7298,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2315,Z3190⟩,⟨⟨(R Z1014 u4 4),Z5709,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z1867 u68 68),(R (R Z7506 u21 21) u85 85),(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R u112 Z2472 112),Z3460⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R (R Z6815 u4 4) u68 68),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2010,(R (R Z7656 u21 21) u85 85),Z2010,Z2010⟩,(R u49 Z2698 49),Z3712⟩⟩,⟨⟨⟨(R (R Z404 u68 68) u80 80),Z4243,(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1479,Z7062,Z1479,Z1479⟩,⟨Z2217,Z7829,Z2217,Z2217⟩,Z3035⟩,⟨⟨(R Z721 u80 80),Z4723,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1723,Z7344,Z1723,Z1723⟩,Z2339,Z3251⟩,⟨⟨(R u54 Z1114 54),(R (R Z6724 u4 4) u68 68),(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1894,Z7544,Z1894,Z1894⟩,(R u113 Z2556 113),Z3514⟩,⟨⟨(R u74 Z1336 74),(R (R Z6835 u4 4) u68 68),(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2038 48),(R (R Z7675 u21 21) u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z2787,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3845,(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1375,(R (R Z6863 u4 4) u68 68),Z1375,Z1375⟩,⟨(R (R Z2109 u9 9) u57 57),Z7704,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z2838⟩,⟨⟨Z545,Z4379,Z545,Z545⟩,⟨(R u32 Z1535 32),(R (R Z7116 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2243 48),(R Z3103 u128 128)⟩,⟨⟨(R Z905 u50 50),Z5236,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7423 u21 21) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u112 Z2386 112),Z3330⟩,⟨⟨Z1194,(R (R (R (R Z6767 u4 4) u21 21) u68 68) u85 85),Z1194,Z1194⟩,⟨(R u54 Z1943 54),Z7605,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R (R Z2651 u50 50) u51 51),Z3639⟩⟩,⟨⟨⟨Z293,Z3871,Z293,Z293⟩,⟨Z1407,(R (R Z6934 u21 21) u85 85),Z1407,Z1407⟩,⟨Z2164,Z7752,Z2164,Z2164⟩,Z2959⟩,⟨⟨Z621,Z4503,Z621,Z621⟩,⟨(R u32 Z1577 32),Z7145,(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2287 112),Z3140⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5456,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1839,Z7450,Z1839,Z1839⟩,(R u112 Z2428 112),Z3430⟩,⟨⟨(R u96 Z1235 96),(R (R Z6795 u4 4) u68 68),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1989,(R (R Z7642 u21 21) u85 85),Z1989,Z1989⟩,Z2675,Z3666⟩⟩,⟨⟨⟨(R u67 Z333 67),Z4067,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨(R u96 Z1446 96),Z6993,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2183,Z7800,Z2183,Z2183⟩,(R Z2996 u121 121)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4639,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1643 96),Z7325,(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2327,(R Z3207 u128 128)⟩,⟨⟨Z1019,Z5860,Z1019,Z1019⟩,⟨Z1871,(R (R Z7511 u21 21) u85 85),Z1871,Z1871⟩,(R u112 Z2478 112),Z3491⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R (R (R (R Z6820 u4 4) u21 21) u68 68) u85 85),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2016,(R (R Z7660 u21 21) u85 85),Z2016,Z2016⟩,(R (R Z2731 u85 85) u118 118),Z3724⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4259,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1499,Z7082,Z1499,Z1499⟩,⟨Z2224,Z7842,Z2224,Z2224⟩,(R Z3047 u121 121)⟩,⟨⟨(R Z749 u16 16),Z4773,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1733 u50 50),Z7358,(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2343,Z3255⟩,⟨⟨Z1138,(R (R Z6732 u4 4) u68 68),Z1138,Z1138⟩,⟨Z1900,(R (R Z7568 u21 21) u85 85),Z1900,Z1900⟩,(R u113 Z2602 113),Z3557⟩,⟨⟨Z1342,(R (R Z6841 u4 4) u68 68),Z1342,Z1342⟩,⟨(R u48 Z2050 48),(R (R Z7683 u21 21) u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z2801,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3810,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u74 Z1350 74),(R (R Z6848 u4 4) u68 68),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2067 112),Z7688,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z2810 u51 51)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4303,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1511,Z7099,Z1511,Z1511⟩,Z2230,Z3054⟩,⟨⟨Z765,Z5086,Z765,Z765⟩,⟨Z1750,Z7370,Z1750,Z1750⟩,(R u48 Z2349 48),Z3317⟩,⟨⟨(R (R Z1146 u85 85) u118 118),(R (R Z6737 u4 4) u68 68),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z7574 u21 21) u85 85),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u113 Z2613 113),Z3589⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3854,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1390,(R (R Z6871 u4 4) u68 68),Z1390,Z1390⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z7737,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,(R Z2865 u64 64)⟩,⟨⟨Z557,Z4399,Z557,Z557⟩,⟨(R u96 Z1556 96),Z7124,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2260 48),Z3115⟩,⟨⟨Z922,Z5258,Z922,Z922⟩,⟨(R u67 Z1800 67),(R (R Z7428 u21 21) u85 85),(R u67 Z1800 67),(R u67 Z1800 67)⟩,Z2401,Z3361⟩,⟨⟨Z1199,(R (R Z6775 u4 4) u68 68),Z1199,Z1199⟩,⟨Z1959,Z7615,Z1959,Z1959⟩,Z2664,Z3647⟩⟩,⟨⟨⟨Z300,Z3883,Z300,Z300⟩,⟨Z1412,(R (R Z6971 u21 21) u85 85),Z1412,Z1412⟩,⟨(R u74 Z2169 74),Z7773,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z634,Z4547,Z634,Z634⟩,⟨(R u96 Z1600 96),Z7154,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2304,(R Z3153 u121 121)⟩,⟨⟨(R u67 Z979 67),Z5531,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1846,Z7493,Z1846,Z1846⟩,(R u112 Z2433 112),Z3439⟩,⟨⟨(R u96 Z1244 96),(R (R Z6804 u4 4) u68 68),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1996,(R (R Z7648 u21 21) u85 85),Z1996,Z1996⟩,Z2680,Z3697⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u16 16),Z4203,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨(R u96 Z1457 96),Z7013,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,Z7812,Z2204,Z2204⟩,Z3018⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z4691,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u96 Z1652 96),(R (R Z7336 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2332,Z3223⟩,⟨⟨(R Z1036 u68 68),(R (R Z6717 u4 4) u68 68),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1881,Z7523,Z1881,Z1881⟩,(R u113 Z2506 113),Z3500⟩,⟨⟨Z1309,(R (R (R (R Z6826 u4 4) u21 21) u68 68) u85 85),Z1309,Z1309⟩,⟨Z2021,(R (R Z7666 u21 21) u85 85),Z2021,Z2021⟩,(R u54 Z2748 54),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1360,(R (R Z6854 u4 4) u68 68),Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z7695,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z2817⟩,⟨⟨Z531,Z4331,Z531,Z531⟩,⟨(R Z1516 u85 85),(R (R Z7108 u21 21) u85 85),(R Z1516 u85 85),(R Z1516 u85 85)⟩,Z2234,Z3080⟩,⟨⟨(R Z774 u80 80),Z5211,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1760 u66 66) u97 97),Z7381,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R u48 Z2360 48),Z3321⟩,⟨⟨Z1165,(R (R Z6744 u4 4) u68 68),Z1165,Z1165⟩,⟨Z1925,Z7578,Z1925,Z1925⟩,Z2628,Z3616⟩⟩,⟨⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1399,(R (R Z6883 u4 4) u68 68),Z1399,Z1399⟩,⟨Z2139,Z7742,Z2139,Z2139⟩,(R (R Z2887 u118 118) u128 128)⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z4415,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨(R u96 Z1560 96),Z7131,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2274 112),(R Z3127 u57 57)⟩,⟨⟨(R Z931 u81 81),Z5295,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1812 u97 97),(R (R Z7433 u21 21) u85 85),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u48 Z2405 48),Z3385⟩,⟨⟨(R u32 Z1209 32),(R (R (R (R Z6781 u4 4) u21 21) u68 68) u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1974 u118 118),(R (R Z7634 u21 21) u85 85),(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2668,Z3654⟩⟩,⟨⟨⟨Z314,Z3987,Z314,Z314⟩,⟨(R u32 Z1425 32),(R (R Z6975 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2176,Z7780,Z2176,Z2176⟩,Z2987⟩,⟨⟨(R Z643 u9 9),Z4577,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1604 96),Z7159,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2312,Z3158⟩,⟨⟨Z993,Z5548,Z993,Z993⟩,⟨Z1856,(R (R Z7503 u21 21) u85 85),Z1856,Z1856⟩,(R u112 Z2437 112),Z3447⟩,⟨⟨Z1254,(R (R Z6808 u4 4) u68 68),Z1254,Z1254⟩,⟨Z2006,(R (R Z7652 u21 21) u85 85),Z2006,Z2006⟩,(R u54 (R u49 Z2687 49) 54),Z3704⟩⟩,⟨⟨⟨Z395,Z4227,Z395,Z395⟩,⟨Z1473,Z7018,Z1473,Z1473⟩,⟨Z2212,Z7822,Z2212,Z2212⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z706,Z4711,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7341 u21 21) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2336,Z3248⟩,⟨⟨Z1095,(R (R Z6721 u4 4) u68 68),Z1095,Z1095⟩,⟨Z1891,Z7539,Z1891,Z1891⟩,(R u113 Z2550 113),Z3506⟩,⟨⟨Z1316,(R (R Z6830 u4 4) u68 68),Z1316,Z1316⟩,⟨Z2028,(R (R Z7671 u21 21) u85 85),Z2028,Z2028⟩,(R u54 (R Z2756 u50 50) 54),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3830,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1371,(R (R Z6860 u4 4) u68 68),Z1371,Z1371⟩,⟨(R Z2105 u9 9),Z7701,(R Z2105 u9 9),(R Z2105 u9 9)⟩,Z2835⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4363,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1520 32),(R (R Z7112 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2238,Z3093⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5224,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R (R Z7411 u21 21) u85 85),Z1765,Z1765⟩,(R u112 Z2377 112),Z3326⟩,⟨⟨Z1181,(R (R Z6764 u4 4) u68 68),Z1181,Z1181⟩,⟨(R u54 Z1932 54),Z7597,(R u54 Z1932 54),(R u54 Z1932 54)⟩,Z2648,Z3632⟩⟩,⟨⟨⟨Z287,Z3868,Z287,Z287⟩,⟨Z1404,(R (R Z6920 u21 21) u85 85),Z1404,Z1404⟩,⟨Z2157,Z7748,Z2157,Z2157⟩,(R (R Z2892 u118 118) u128 128)⟩,⟨⟨(R u74 Z607 74),Z4471,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1574 32),Z7136,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2281 112),Z3133⟩,⟨⟨Z936,Z5436,Z936,Z936⟩,⟨Z1824,Z7443,Z1824,Z1824⟩,(R u48 Z2409 48),Z3424⟩,⟨⟨(R u32 Z1221 32),(R (R Z6789 u4 4) u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1981,(R (R Z7639 u21 21) u85 85),Z1981,Z1981⟩,Z2672,Z3661⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4027,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1440 96),(R (R Z6980 u21 21) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),Z7793,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R Z2993 u121 121)⟩,⟨⟨Z654,Z4627,Z654,Z654⟩,⟨(R u96 Z1608 96),Z7305,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2316,Z3191⟩,⟨⟨(R Z1015 u4 4),Z5713,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R Z1868 u68 68),(R (R Z7508 u21 21) u85 85),(R Z1868 u68 68),(R Z1868 u68 68)⟩,(R u112 Z2473 112),Z3463⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R Z6816 u4 4) u68 68),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2013,(R (R Z7657 u21 21) u85 85),Z2013,Z2013⟩,(R u113 Z2718 113),Z3716⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u80 80),Z4247,(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1485,Z7066,Z1485,Z1485⟩,⟨Z2218,Z7831,Z2218,Z2218⟩,Z3042⟩,⟨⟨Z724,Z4727,Z724,Z724⟩,⟨Z1725,Z7346,Z1725,Z1725⟩,Z2340,Z3252⟩,⟨⟨(R u54 Z1115 54),(R (R Z6727 u4 4) u68 68),(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1896,Z7548,Z1896,Z1896⟩,(R u113 Z2557 113),Z3533⟩,⟨⟨Z1338,(R (R Z6837 u4 4) u68 68),Z1338,Z1338⟩,⟨(R u48 Z2039 48),(R (R Z7676 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z2789,Z3767⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3847,(R (R u67 Z139 67) u68 68),(R (R u67 Z139 67) u68 68)⟩,⟨Z1376,(R (R Z6865 u4 4) u68 68),Z1376,Z1376⟩,⟨Z2110,Z7708,Z2110,Z2110⟩,Z2839⟩,⟨⟨(R u67 Z546 67),Z4383,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1546 96),(R (R Z7117 u21 21) u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2247 48),(R Z3104 u128 128)⟩,⟨⟨(R Z906 u50 50),Z5242,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7424 u21 21) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u112 Z2387 112),Z3333⟩,⟨⟨(R Z1195 u85 85),(R (R Z6768 u4 4) u68 68),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1951,Z7606,Z1951,Z1951⟩,(R (R Z2652 u50 50) u51 51),Z3641⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3872,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1408,(R (R Z6947 u21 21) u85 85),Z1408,Z1408⟩,⟨Z2165,Z7763,Z2165,Z2165⟩,Z2962⟩,⟨⟨Z622,Z4507,Z622,Z622⟩,⟨(R u32 Z1579 32),Z7146,(R u32 Z1579 32),(R u32 Z1579 32)⟩,Z2292,Z3141⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5491,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1840 u4 4),Z7470,(R Z1840 u4 4),(R Z1840 u4 4)⟩,(R u112 Z2429 112),Z3432⟩,⟨⟨(R u96 Z1236 96),(R (R Z6796 u4 4) u68 68),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1990,(R (R Z7643 u21 21) u85 85),Z1990,Z1990⟩,Z2676,Z3668⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4091,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u96 Z1450 96),Z7002,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z7801,Z2189,Z2189⟩,(R Z2997 u121 121)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4643,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1644 96),(R (R Z7332 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2328,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z1022,Z5862,Z1022,Z1022⟩,⟨Z1874,Z7518,Z1874,Z1874⟩,(R u112 Z2481 112),Z3493⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R (R Z6821 u4 4) u21 21) u68 68) u85 85),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨Z2017,(R (R Z7661 u21 21) u85 85),Z2017,Z2017⟩,(R u54 Z2736 54),Z3733⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4275,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1502,(R (R Z7083 u21 21) u85 85),Z1502,Z1502⟩,Z2226,(R Z3048 u121 121)⟩,⟨⟨Z761,Z4802,Z761,Z761⟩,⟨(R Z1735 u50 50),Z7359,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2344,(R Z3258 u128 128)⟩,⟨⟨(R Z1142 u85 85),(R (R Z6733 u4 4) u68 68),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1905,(R (R Z7569 u21 21) u85 85),Z1905,Z1905⟩,(R u113 Z2603 113),Z3559⟩,⟨⟨(R u74 Z1343 74),(R (R Z6842 u4 4) u68 68),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2058 112),(R (R Z7684 u21 21) u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z2802,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31014 ok31014)
