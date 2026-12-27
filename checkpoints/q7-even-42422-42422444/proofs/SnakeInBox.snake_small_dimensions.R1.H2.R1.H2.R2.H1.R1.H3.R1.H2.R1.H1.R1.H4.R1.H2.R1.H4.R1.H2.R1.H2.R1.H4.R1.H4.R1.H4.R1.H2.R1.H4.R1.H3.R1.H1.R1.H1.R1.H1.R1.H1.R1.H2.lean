import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774708756306296856) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 6862963500321660567580) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455051) (lf 1098956382189010958) (lf 113813212455051) (lf 113813212455051)) (node (lf 1702429936701104186) (lf 134148204101682) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 42333143965709) (lf 981877088682983464) (lf 42333143965709) (lf 42333143965709)) (node (lf 8855234388183685070992) (lf 409633) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12544308438262711230532) (lf 9224254824853300346902) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3547567)) (node (node (lf 5570224147) (lf 1080966176089964602) (lf 5570224147) (lf 5570224147)) (node (lf 12416524441) (lf 134149546344456) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 11006738468) (lf 6241820701) (lf 6241820701)) (lf 3391797)) (node (node (lf 837756402579759242) (lf 7379400274593406222360) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 499761) (lf 137448349712396) (lf 499761) (lf 499761)) (node (lf 132507191861423) (lf 9224443984833743274022) (lf 132507191861423) (lf 132507191861423)) (lf 3375473))) (node (node (node (lf 1006706695) (lf 1144003925751349272) (lf 1006706695) (lf 1006706695)) (node (lf 11879653513) (lf 9150341752166807830558) (lf 11879653513) (lf 11879653513)) (node (lf 13758980237) (lf 1071934784022609934) (lf 13758980237) (lf 13758980237)) (node (lf 2072701) (lf 1098986069003436100) (lf 2072701) (lf 2072701))) (node (node (lf 774704907479523466) (lf 1116987276527599660) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12685058213) (lf 76974940848136) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038939215151174) (lf 7453232287984164061210) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440913)) (node (node (lf 47832447000599) (lf 963882481382768716) (lf 47832447000599) (lf 47832447000599)) (node (lf 137451705688218) (lf 1098953083654602760) (lf 137451705688218) (lf 137451705688218)) (node (lf 761945) (lf 8781532974780047196196) (lf 761945) (lf 761945)) (lf 3211591)) (node (node (lf 17044242358287) (lf 9150296712871999160344) (lf 17044242358287) (lf 17044242358287)) (node (lf 1613893) (lf 1107962482066817036) (lf 1613893) (lf 1613893)) (node (lf 16443662547) (lf 130855037943876) (lf 16443662547) (lf 16443662547)) (lf 3539321))) (node (node (node (lf 40134926016521) (lf 1134996726765027356) (lf 40134926016521) (lf 40134926016521)) (node (lf 34637770711055) (lf 7600878305864728363048) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040714383) (lf 738672809508896790) (lf 16040714383) (lf 16040714383)) (node (lf 115457138711704186634616894) (lf 1107996566927278154) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 81605370723245044590043142) (lf 819754099167117364) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 65425170161687) (lf 6124994647185017716744) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901719) (lf 891797393312727066) (lf 8120901719) (lf 8120901719)) (lf 3293467)) (node (node (lf 117658348617879) (lf 1117009266760155220) (lf 117658348617879) (lf 117658348617879)) (node (lf 12685058221) (lf 675616917167456268) (lf 12685058221) (lf 12685058221)) (node (lf 958501) (lf 1071946878650515492) (lf 958501) (lf 958501)) (lf 3490125)) (node (node (lf 270367) (lf 6862972505321892069400) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 7305604285601620901902) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135041812513849524) (lf 137452510462026) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3408255))) (node (node (node (lf 1006739467) (lf 981874339568369694) (lf 1006739467) (lf 1006739467)) (node (lf 3288703017) (lf 9371927876426256826426) (lf 3288703017) (lf 3288703017)) (node (lf 1080977173958426768) (lf 134150485868566) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3162371)) (node (node (lf 10035244966473436872716) (lf 927848737836482614) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 3825655849) (lf 8781388844198808289288) (lf 3825655849) (lf 3825655849)) (node (lf 138003407855819) (lf 9076707896060143026202) (lf 138003407855819) (lf 138003407855819)) (lf 3309863)) (node (node (lf 50029859659787) (lf 1144050655733727352) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341871) (lf 91268860657676) (lf 8523341871) (lf 8523341871)) (node (lf 68727060930605) (lf 1098969576328544294) (lf 68727060930605) (lf 68727060930605)) (lf 3391835)) (node (node (lf 94569275629730) (lf 8855337958876459368472) (lf 94569275629730) (lf 94569275629730)) (node (lf 13490512069) (lf 8781397854696597929998) (lf 13490512069) (lf 13490512069)) (node (lf 1144050111280234678) (lf 891820483057057842) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 900809545336029200)))) (node (node (node (node (lf 155655) (lf 837759151089598488) (lf 155655) (lf 155655)) (node (lf 10920724719606218129416) (lf 7822338307344378200092) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8634058124478159274122) (lf 8781532962685419290638) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140204713140467) (lf 1108019656671526962) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 80999653353768227677749252) (lf 1144006675268616232) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1378133375302656018) (lf 13556596769) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 16443416773) (lf 1107967979624955926) (lf 16443416773) (lf 16443416773)) (lf 3227913)) (node (node (lf 12147990681) (lf 918844286085726280) (lf 12147990681) (lf 12147990681)) (node (lf 33539064487963) (lf 891787497708077064) (lf 33539064487963) (lf 33539064487963)) (node (lf 6376087639) (lf 137449960325156) (lf 6376087639) (lf 6376087639)) (lf 3359035)) (node (node (lf 1286173) (lf 6198817661073102192664) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 1098955282677383180) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1080995317913600174) (lf 13288128562) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 3482023))) (node (node (node (lf 1543626759) (lf 783715955829489692) (lf 1543626759) (lf 1543626759)) (node (lf 11068316686594672459788) (lf 6863008537417445982238) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232104534087) (lf 9076870019049658892302) (lf 52232104534087) (lf 52232104534087)) (node (lf 114852675792889672121417788) (lf 9224480030123436720196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 918828892453732493) (lf 819750800632234030) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1499191) (lf 630578721870413832) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 9224119719063502241818) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162391)) (node (node (lf 47830836371463) (lf 1135019267223158860) (lf 47830836371463) (lf 47830836371463)) (node (lf 4094124061) (lf 6051171644292049518604) (lf 4094124061) (lf 4094124061)) (node (lf 12987084340327049003040) (lf 891802893421166628) (lf 12987084340327049003040) (lf 12987084340327049003040)) (lf 3342663)) (node (node (lf 86441664369572614550798358) (lf 6641584554839210524696) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 5704851525) (lf 6124994650483552600078) (lf 5704851525) (lf 5704851525)) (node (lf 2007157) (lf 111063962566726) (lf 2007157) (lf 2007157)) (lf 3244411))) (node (node (node (lf 79791760605864921497911300) (lf 878296495940796446) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 9150485872852442087464) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 7231871356900223533078) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204578889919) (lf 1108016358136594540) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 96217938927759) (lf 927840490224205876) (lf 96217938927759) (lf 96217938927759)) (node (lf 101717107859607) (lf 7453160220494521352200) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 1098962979258777626) (lf 8120901705) (lf 8120901705)) (lf 3473693)) (node (node (lf 1253401) (lf 1080981569252753494) (lf 1253401) (lf 1253401)) (node (lf 16980091053) (lf 84671790792716) (lf 16980091053) (lf 16980091053)) (node (lf 16174882985) (lf 9076897052742051069988) (lf 16174882985) (lf 16174882985)) (lf 3195219)) (node (node (lf 1351843) (lf 9371729699350954491928) (lf 1351843) (lf 1351843)) (node (lf 1468220762355195910) (lf 6125057700878335901710) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 69827109511223) (lf 135254024044626) (lf 69827109511223) (lf 69827109511223)) (lf 3539327))) (node (node (node (lf 5033287691) (lf 1144003926154002462) (lf 5033287691) (lf 5033287691)) (node (lf 7583703081) (lf 9395511308) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157712302098) (lf 891795194289471510) (lf 1522266157712302098) (lf 1522266157712302098)) (lf 3227907)) (node (node (lf 97316511015053) (lf 981884785264377910) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639449) (lf 7305658325498614562824) (lf 3825639449) (lf 3825639449)) (node (lf 137453652033738) (lf 747687701452734500) (lf 137453652033738) (lf 137453652033738)) (lf 3506473)) (node (node (lf 85232590831888008332066826) (lf 6420151563962208682000) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325087) (lf 747674511205515276) (lf 12819325087) (lf 12819325087)) (node (lf 13429788193594314162220) (lf 891803992932794406) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3408225)) (node (node (lf 30239724216359) (lf 7600977376260437671960) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490512009) (lf 108861181181966) (lf 13490512009) (lf 13490512009)) (node (lf 13872528070710125068344) (lf 1098986069003108402) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 963859940119330832)))) (node (node (node (node (lf 1597579) (lf 918823944382414872) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 6420223629252828135454) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688525) (lf 8781541969884674048014) (lf 51132458688525) (lf 51132458688525)) (node (lf 139105067163867) (lf 9002902928456405270596) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 86321394720907) (lf 837764099630121004) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538661834789) (lf 15972810785) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106488855) (lf 90170288537626) (lf 48934106488855) (lf 48934106488855)) (lf 3293453)) (node (node (lf 12080873624) (lf 963880282359513160) (lf 12080873624) (lf 12080873624)) (node (lf 94905178124558541550665754) (lf 8781532959386884407304) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6376054863) (lf 90167201644580) (lf 6376054863) (lf 6376054863)) (lf 3375425)) (node (node (lf 10478164998020239958042) (lf 6715326495137909162008) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1548473) (lf 9076680866765797359628) (lf 1548473) (lf 1548473)) (node (lf 13577380161132323242032) (lf 15972810802) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3309943))) (node (node (node (lf 4764917767) (lf 900809546141335580) (lf 4764917767) (lf 4764917767)) (node (lf 846773498580074636) (lf 7600833269868454576168) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197523471) (lf 693636809342795798) (lf 61028197523471) (lf 61028197523471)) (node (lf 139105000128700) (lf 9076707920249398837318) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 43433863553039) (lf 927837191689322542) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508519) (lf 6051171642093026263048) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 111061009776666) (lf 135804116066455) (lf 135804116066455)) (lf 3293463)) (node (node (lf 84023517546408279848181778) (lf 981897979403911246) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 8389107765) (lf 7748272099076415275020) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 7748542328248197529636) (lf 1990851) (lf 1990851)) (lf 3162443)) (node (node (lf 105014032031895) (lf 8855193843688383250456) (lf 105014032031895) (lf 105014032031895)) (node (lf 5167947781) (lf 7305586271203111387150) (lf 5167947781) (lf 5167947781)) (node (lf 68727329169461) (lf 134153707094086) (lf 68727329169461) (lf 68727329169461)) (lf 3375485))) (node (node (node (lf 110511187435657) (lf 837759151492251678) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071953480082833550) (lf 9297969755648862617644) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1974479) (lf 9076545764274534137878) (lf 1974479) (lf 1974479)) (lf 1148555360443678910)) (node (node (lf 783713206245908618) (lf 1080962877555081268) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135801968320663) (lf 9224047651573859532808) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398278171) (lf 9224254827052323602458) (lf 51133398278171) (lf 51133398278171)) (lf 3440927)) (node (node (lf 10268893321) (lf 1080983768276009050) (lf 10268893321) (lf 10268893321)) (node (lf 4228341815) (lf 738667308058443788) (lf 4228341815) (lf 4228341815)) (node (lf 16107765928) (lf 111061815083046) (lf 16107765928) (lf 16107765928)) (lf 3342675)) (node (node (lf 24741763391493) (lf 7600878297068635340824) (lf 24741763391493) (lf 24741763391493)) (node (lf 117661167575234) (lf 738668411462385678) (lf 117661167575234) (lf 117661167575234)) (node (lf 1684415537855774774) (lf 16509747308) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 878287698908119056))) (node (node (node (lf 13624254603) (lf 810740302842593320) (lf 13624254603) (lf 13624254603)) (node (lf 11879702673) (lf 1071934785297694734) (lf 11879702673) (lf 11879702673)) (node (lf 1089988771796639938) (lf 1098960780235522070) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 3293443)) (node (node (lf 11879456911) (lf 1144014371850010678) (lf 11879456911) (lf 11879456911)) (node (lf 8120639513) (lf 9076545756577952743432) (lf 8120639513) (lf 8120639513)) (node (lf 1126020317460381850) (lf 8781397866791225835556) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3506477)) (node (node (lf 102815008792731) (lf 7379400270195359711248) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 107761535320076) (lf 17114325175) (lf 17114325175)) (node (lf 62129856700463) (lf 9224263840848648126502) (lf 62129856700463) (lf 62129856700463)) (lf 3514795)) (node (node (lf 1324087979945549830) (lf 9372062965723380514840) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 13490495625) (lf 134149948997646) (lf 13490495625) (lf 13490495625)) (node (lf 16712114361) (lf 1071965570347876402) (lf 16712114361) (lf 16712114361)) (lf 1134996725959720976)))) (node (node (node (node (lf 4630585349) (lf 981874339165716504) (lf 4630585349) (lf 4630585349)) (node (lf 11879653541) (lf 7379454321087469649950) (lf 11879653541) (lf 11879653541)) (node (lf 59928551661581) (lf 8781559984283183562766) (lf 59928551661581) (lf 59928551661581)) (node (lf 9372081034555501134042) (lf 9224281871739832057924) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 112710479093899) (lf 954857689941966892) (lf 112710479093899) (lf 112710479093899)) (node (lf 11363716799950966136882) (lf 16778215457) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426781003799) (lf 9224110711864247484442) (lf 65426781003799) (lf 65426781003799)) (lf 3260687)) (node (node (lf 116560313417880) (lf 1135017068199903304) (lf 116560313417880) (lf 116560313417880)) (node (lf 104466222637210) (lf 909801898767892488) (lf 104466222637210) (lf 104466222637210)) (node (lf 6375989279) (lf 1125990074983792676) (lf 6375989279) (lf 6375989279)) (lf 3506497)) (node (node (lf 12684861595) (lf 7600770210677578252312) (lf 12684861595) (lf 12684861595)) (node (lf 1614019) (lf 945832894810177548) (lf 1614019) (lf 1614019)) (node (lf 16175194289) (lf 108864805060676) (lf 16175194289) (lf 16175194289)) (lf 3424633))) (node (node (node (lf 22541129293829) (lf 963859940924637212) (lf 22541129293829) (lf 22541129293829)) (node (lf 103365704188044) (lf 9150368779262130241576) (lf 103365704188044) (lf 103365704188044)) (node (lf 16040714443) (lf 90170020102166) (lf 16040714443) (lf 16040714443)) (node (lf 2089087) (lf 1071965570348187718) (lf 2089087) (lf 2089087))) (node (node (lf 43433863667727) (lf 1080959579020197934) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258023) (lf 7305550239107557474312) (lf 65424633258023) (lf 65424633258023)) (node (lf 135254360244374) (lf 134150754304026) (lf 135254360244374) (lf 135254360244374)) (lf 3522841)) (node (node (lf 118208171548823) (lf 1144027565989544014) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 9076437672385918910476) (lf 12685107381) (lf 12685107381)) (node (lf 958573) (lf 9076707901557701165092) (lf 958573) (lf 958573)) (lf 3293515)) (node (node (lf 87421510402190) (lf 7379472332187444281368) (lf 87421510402190) (lf 87421510402190)) (node (lf 112163609419970) (lf 9002686725987477143566) (lf 112163609419970) (lf 112163609419970)) (node (lf 139104664330421) (lf 13556875338) (lf 139104664330421) (lf 139104664330421)) (lf 3473789))) (node (node (node (lf 109962438246537) (lf 918823944785068062) (lf 109962438246537) (lf 109962438246537)) (node (lf 3288719405) (lf 9372026949020989390894) (lf 3288719405) (lf 3288719405)) (node (lf 1679505) (lf 111060741341206) (lf 1679505) (lf 1679505)) (lf 1056895)) (node (node (lf 1187857) (lf 837769597188259894) (lf 1187857) (lf 1187857)) (node (lf 1107986675685179542) (lf 90169080578056) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 67626072694811) (lf 7748542322750639390746) (lf 67626072694811) (lf 67626072694811)) (lf 3162407)) (node (node (lf 50029859676187) (lf 1117024659922944112) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309039) (lf 8781388846397831544844) (lf 4228309039) (lf 4228309039)) (node (lf 16846250187) (lf 137450094542886) (lf 16846250187) (lf 16846250187)) (lf 3359063)) (node (node (lf 3557072901) (lf 7527172385566955733016) (lf 3557072901) (lf 3557072901)) (node (lf 40136939708425) (lf 7231871352502177021966) (lf 40136939708425) (lf 40136939708425)) (node (lf 140204310192311) (lf 137454926381166) (lf 140204310192311) (lf 140204310192311)) (lf 783715955024183312))) (node (node (node (lf 909811796654784651) (lf 918826693899681832) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16174686381) (lf 891797397272313882) (lf 16174686381) (lf 16174686381)) (node (lf 51132995625029) (lf 882787997585014806) (lf 51132995625029) (lf 51132995625029)) (lf 3416479)) (node (node (lf 11879456905) (lf 954865386523361338) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 111059801817096) (lf 16711622839) (lf 16711622839)) (node (lf 8389369947) (lf 107763145932836) (lf 8389369947) (lf 8389369947)) (lf 3277107)) (node (node (lf 120409073885339) (lf 5829873772398985314328) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371806279240076607646) (lf 9396125708) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1648386740299874350) (lf 9224281855247157641254) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3244399)) (node (node (lf 100066833784994) (lf 9150296715071022415900) (lf 100066833784994) (lf 100066833784994)) (node (lf 1486230763086635018) (lf 891790796242960398) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69827377979451) (lf 1098989367538040882) (lf 69827377979451) (lf 69827377979451)) (lf 734173610880778264))))) (node (node (node (node (node (lf 90117) (lf 783715955561054232) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 9297933718055750565916) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 7305793436785970806798) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13946306041455445753914) (lf 135247849947186) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 42334217707533) (lf 1080956280485314600) (lf 42334217707533) (lf 42334217707533)) (node (lf 32439284441139) (lf 1056818) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470319301) (lf 9076689879462610255894) (lf 134704470319301) (lf 134704470319301)) (lf 3383707)) (node (node (lf 3422773267) (lf 1116994973108994106) (lf 3422773267) (lf 3422773267)) (node (lf 16711622825) (lf 135249057988616) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 130852890460196) (lf 8389369933) (lf 8389369933)) (lf 3424565)) (node (node (lf 981871590655615114) (lf 7600761203478323494936) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 499745) (lf 882782497342373900) (lf 499745) (lf 499745)) (node (lf 140203773255855) (lf 9076897053841562697766) (lf 140203773255855) (lf 140203773255855)) (lf 3408241))) (node (node (node (lf 1543577607) (lf 734173611149213724) (lf 1543577607) (lf 1543577607)) (node (lf 6789194545579406164104) (lf 9297915704756752678942) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 112713566560397) (lf 1098956382189486094) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727732084845) (lf 1107993268392394820) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 918820095555379338) (lf 1135001675037114412) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16443220149) (lf 630578717978099720) (lf 16443220149) (lf 16443220149)) (node (lf 103366625961301253300994070) (lf 7748380193164053757978) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3457297)) (node (node (lf 30238650327059) (lf 981896879892283468) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 1107960283043561480) (lf 1548349) (lf 1548349)) (node (lf 1056861) (lf 9076680879959936892964) (lf 1056861) (lf 1056861)) (lf 3227975)) (node (node (lf 52228882915343) (lf 9297870665461944008728) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 9076870017950147264524) (lf 46734412161093) (lf 46734412161093)) (node (lf 16846348531) (lf 134153572876356) (lf 16846348531) (lf 16846348531)) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 1144003926019784732) (lf 40134926082057) (lf 40134926082057)) (node (lf 61026049777679) (lf 7379535391378320605224) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717255) (lf 8781388851895389683734) (lf 131405532717255) (lf 131405532717255)) (node (lf 115457138711704186097745982) (lf 9003083075740035301450) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 81605370723245044522893318) (lf 837768497676632116) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 65424633159703) (lf 82472499068936) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401625) (lf 909811792090644506) (lf 5973401625) (lf 5973401625)) (lf 3375389)) (node (node (lf 963870386419859607) (lf 1135023665269669972) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685058205) (lf 9076473701182937939980) (lf 12685058205) (lf 12685058205)) (node (lf 565285) (lf 1107975676206350372) (lf 565285) (lf 565285)) (lf 3359055)) (node (node (lf 270365) (lf 7379481339386699038744) (lf 270365) (lf 270365)) (node (lf 47834057990151) (lf 7453178238191565750286) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135043461982617780) (lf 14093746258) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 3441023))) (node (node (node (lf 1812045835) (lf 1080953531370700830) (lf 1812045835) (lf 1812045835)) (node (lf 3288702993) (lf 9298113888429124780108) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 135249997512726) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 10035244966473436872712) (lf 954863187500105782) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 3825655833) (lf 9076536749378697986056) (lf 3825655833) (lf 3825655833)) (node (lf 120410684874907) (lf 945840591391571994) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 50031738740763) (lf 1144052854756982908) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341855) (lf 747674507313201164) (lf 8523341855) (lf 8523341855)) (node (lf 62129722466349) (lf 7453367402570055188518) (lf 62129722466349) (lf 62129722466349)) (lf 3490139)) (node (node (lf 98967322140834) (lf 9150485864056349065240) (lf 98967322140834) (lf 98967322140834)) (node (lf 13490512069) (lf 9076545759876487626766) (lf 13490512069) (lf 13490512069)) (node (lf 2039929) (lf 909834881834975282) (lf 2039929) (lf 2039929)) (lf 918823943845543952)))) (node (node (node (node (lf 155659) (lf 878304192119652376) (lf 155659) (lf 155659)) (node (lf 97318121824421) (lf 9298077833243826683932) (lf 97318121824421) (lf 97318121824421)) (node (lf 1679437) (lf 9002893891570336563214) (lf 1679437) (lf 1679437)) (node (lf 140204713140459) (lf 7453376426261984362564) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 81000833945388945089052676) (lf 783720904101576748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1378133375436873746) (lf 14093533217) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 134154714497220) (lf 1125982378402873366) (lf 134154714497220) (lf 134154714497220)) (lf 3293449)) (node (node (lf 14295474329) (lf 918844288233209928) (lf 14295474329) (lf 14295474329)) (node (lf 67624059232307) (lf 1071931485487251464) (lf 67624059232307) (lf 67624059232307)) (node (lf 6376087631) (lf 882795691481907236) (lf 6376087631) (lf 6376087631)) (lf 3391803)) (node (node (lf 51131384569883) (lf 6346391613663047041048) (lf 51131384569883) (lf 51131384569883)) (node (lf 1564861) (lf 1107962482066341900) (lf 1564861) (lf 1564861)) (node (lf 1144046262788145326) (lf 13556596786) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 3506545))) (node (node (node (lf 2617368583) (lf 810737553593761820) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307602444) (lf 9150422816960100646942) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197556295) (lf 9076897040647423164430) (lf 61028197556295) (lf 61028197556295)) (node (lf 114852675792886373586534460) (lf 7748542346939895201862) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1171471) (lf 837765199141748782) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 9002641686692668473352) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 10335174682) (lf 135804116164807) (lf 135804116164807)) (lf 3211543)) (node (node (lf 47832447049751) (lf 1144026466477916236) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107771) (lf 78074720927756) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 9002902910864219226148) (lf 1990891) (lf 1990891)) (lf 3424585)) (node (node (lf 86441664369572614550798350) (lf 6862945483724127797272) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734143692805) (lf 82472901722126) (lf 46734143692805) (lf 46734143692805)) (node (lf 68727597867093) (lf 115462009143366) (lf 68727597867093) (lf 68727597867093)) (lf 3277179))) (node (node (node (lf 79791760605869320014209030) (lf 783715955963707422) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 131404458745999) (lf 7822347321140702724136) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071970524325265550) (lf 7305658333195195957270) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 140204578824383) (lf 1108019656671527020) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 113811198713999) (lf 954862087988478004) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669463) (lf 675614718144200712) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 1107970178647736346) (lf 5973286937) (lf 5973286937)) (lf 3490077)) (node (node (lf 10330573028833030774806) (lf 1117010366271782998) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 16980091037) (lf 693631311784656908) (lf 16980091037) (lf 16980091037)) (node (lf 16711753897) (lf 11140481062) (lf 16711753897) (lf 16711753897)) (lf 3227987)) (node (node (lf 1368227) (lf 7379508360984463310872) (lf 1368227) (lf 1368227)) (node (lf 1468220762757849094) (lf 90169483231246) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 66528440148023) (lf 137453047332946) (lf 66528440148023) (lf 66528440148023)) (lf 734170311808974864))) (node (node (node (lf 5033385995) (lf 774711505823563816) (lf 5033385995) (lf 5033385995)) (node (lf 7583703057) (lf 76974471397388) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846519826) (lf 945838390623223830) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 3252619)) (node (node (lf 9731956877) (lf 1080963977066709046) (lf 9731956877) (lf 9731956877)) (node (lf 8120639541) (lf 747672312182259720) (lf 8120639541) (lf 8120639541)) (node (lf 120410617757850) (lf 7231871364596804927524) (lf 120410617757850) (lf 120410617757850)) (lf 3522857)) (node (node (lf 85232590957988797898440714) (lf 6641512492847125954576) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 17114325179) (lf 9076545758776975998988) (lf 17114325179) (lf 17114325179)) (node (lf 1957999) (lf 8781541983078813581350) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 25841275035655) (lf 7822347312344609701912) (lf 25841275035655) (lf 25841275035655)) (node (lf 13490512009) (lf 111060204470286) (lf 13490512009) (lf 13490512009)) (node (lf 16712130805) (lf 1107993268392067122) (lf 16712130805) (lf 16712130805)) (lf 981874338628845584)))) (node (node (node (node (lf 13020446858) (lf 927831143637172248) (lf 13020446858) (lf 13020446858)) (node (lf 97318121824393) (lf 6641584558137745408030) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710733) (lf 9076689875064563744782) (lf 59928551710733) (lf 59928551710733)) (node (lf 139105067032763) (lf 9076689904751377694788) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 95117487743115) (lf 900814494413422636) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524299827) (lf 16375513121) (lf 64325524299827) (lf 64325524299827)) (node (lf 52232641470535) (lf 7231862351899992031258) (lf 52232641470535) (lf 52232641470535)) (lf 3162383)) (node (node (lf 14228357272) (lf 981894680869027912) (lf 14228357272) (lf 14228357272)) (node (lf 11585104751533025091610) (lf 9224254817156718952456) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8523604055) (lf 1071946878650040356) (lf 8523604055) (lf 8523604055)) (lf 3408193)) (node (node (lf 85837127663781805736280076) (lf 6862900447727854010392) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 9224254819355742208012) (lf 1548465) (lf 1548465)) (node (lf 1657395039200722992) (lf 16375513138) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3342711))) (node (node (node (lf 4765048839) (lf 918823944650850332) (lf 4765048839) (lf 4765048839)) (node (lf 103365905588388) (lf 6641611585233067819048) (lf 103365905588388) (lf 103365905588388)) (node (lf 12322920488879339945998) (lf 7231817313704694988822) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139105000128700) (lf 9224281872839343685702) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 25840603750411) (lf 954858789453594670) (lf 25840603750411) (lf 25840603750411)) (node (lf 65424767508503) (lf 6124958618387998687240) (lf 65424767508503) (lf 65424767508503)) (node (lf 135254360342726) (lf 115459056353306) (lf 135254360342726) (lf 135254360342726)) (lf 3326231)) (node (node (lf 84023517546404981246148614) (lf 1080977171206242382) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094009373) (lf 639588120148426764) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 909817291930681380) (lf 1990819) (lf 1990819)) (lf 3195211)) (node (node (lf 105014032031887) (lf 9150341748868272947224) (lf 105014032031887) (lf 105014032031887)) (node (lf 5704818693) (lf 7453160223793056235534) (lf 5704818693) (lf 5704818693)) (node (lf 139104933028053) (lf 135253218738246) (lf 139104933028053) (lf 139104933028053)) (lf 3391869))) (node (node (node (lf 110512261243017) (lf 878304192522305566) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731410574) (lf 6863008546213539004462) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1695889) (lf 10066739222) (lf 1695889) (lf 1695889)) (lf 140204511772862)) (node (node (lf 927828394321764490) (lf 1116991674574110772) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 855785096552431766) (lf 84671522357256) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51133398212635) (lf 7453376403172240179226) (lf 51133398212635) (lf 51133398212635)) (lf 3473695)) (node (node (lf 101165338640520) (lf 1117012565295038554) (lf 101165338640520) (lf 101165338640520)) (node (lf 4228341807) (lf 7231862344203410636812) (lf 4228341807) (lf 4228341807)) (node (lf 16644636840) (lf 11140956198) (lf 16644636840) (lf 16644636840)) (lf 3391829)) (node (node (lf 29139809902597) (lf 7896026202248525037592) (lf 29139809902597) (lf 29139809902597)) (node (lf 117661570228418) (lf 8781388847497343172622) (lf 117661570228418) (lf 117661570228418)) (node (lf 140204444672215) (lf 16778215532) (lf 140204444672215) (lf 140204444672215)) (lf 734173610343907344))) (node (node (node (lf 10403045515) (lf 819747502097350696) (lf 10403045515) (lf 10403045515)) (node (lf 16174686383) (lf 10066599958) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970819895490) (lf 1107967979624480790) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 3318163)) (node (node (lf 97316510998665) (lf 900822190994817082) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416639157) (lf 9127215112) (lf 12416639157) (lf 12416639157)) (node (lf 1126020317460381850) (lf 9076545771971115532324) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3506479)) (node (node (lf 120407194837147) (lf 7600761199080276983824) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 108861046964236) (lf 12819226783) (lf 12819226783)) (node (lf 69826438094895) (lf 7748542329347709157414) (lf 69826438094895) (lf 69826438094895)) (lf 3539297)) (node (node (lf 1324087980348203014) (lf 6198817663272125448220) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1646729) (lf 135249460641806) (lf 1646729) (lf 1646729)) (node (lf 136905708437688) (lf 1107994367903711282) (lf 136905708437688) (lf 136905708437688)) (lf 1144003925214478352)))) (node (node (node (node (lf 2483134469) (lf 1080953530968047640) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 7527028273677414498334) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285601153092) (lf 9002920913168100835342) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9372081034555501134010) (lf 945863681135755332) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 112711552835723) (lf 963864889196724268) (lf 112711552835723) (lf 112711552835723)) (node (lf 11363716799950966136868) (lf 1071967769371164705) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 52232641372183) (lf 91269800181786) (lf 52232641372183) (lf 52232641372183)) (lf 3293455)) (node (node (lf 1237015) (lf 1144024267454660680) (lf 1237015) (lf 1237015)) (node (lf 137451705696443) (lf 8781559980984648679432) (lf 137451705696443) (lf 137451705696443)) (node (lf 8523603999) (lf 7453367401470543560740) (lf 8523603999) (lf 8523603999)) (lf 3522881)) (node (node (lf 12684861581) (lf 7822131139562495524888) (lf 12684861581) (lf 12684861581)) (node (lf 1630403) (lf 9002956940865608237068) (lf 1630403) (lf 1630403)) (node (lf 1974449) (lf 111063828348996) (lf 1974449) (lf 1974449)) (lf 3449251))) (node (node (node (lf 40133315338245) (lf 981874339434151964) (lf 40133315338245) (lf 40133315338245)) (node (lf 1433647) (lf 7379508369780556333096) (lf 1433647) (lf 1433647)) (node (lf 13893197967) (lf 738672805616582678) (lf 13893197967) (lf 13893197967)) (node (lf 69827243729007) (lf 1107994367904022598) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 81604190059559036492267526) (lf 1116988376039227438) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 65424633258007) (lf 639585921125171208) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108003719927611542) (lf 135250265948186) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195163)) (node (node (lf 118209782161559) (lf 963886879429279828) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 82472767504396) (lf 12685107373) (lf 12685107373)) (node (lf 892997) (lf 9224281854147646013476) (lf 892997) (lf 892997)) (lf 3342667)) (node (node (lf 104464276209814) (lf 7600833261072361553944) (lf 104464276209814) (lf 104464276209814)) (node (lf 116561655931074) (lf 6051225688587089690638) (lf 116561655931074) (lf 116561655931074)) (node (lf 1135043461982863572) (lf 130855440597066) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3506557))) (node (node (node (lf 109962438312073) (lf 927831144039825438) (lf 109962438312073) (lf 109962438312073)) (node (lf 3288719401) (lf 9297996781644673400884) (lf 3288719401) (lf 3288719401)) (node (lf 1974473) (lf 115458787917846) (lf 1974473) (lf 1974473)) (lf 1056893)) (node (node (lf 9346855575561) (lf 900819991971561526) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220062870) (lf 738665109035188232) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 67626072629275) (lf 909811794372542490) (lf 67626072629275) (lf 67626072629275)) (lf 3211559)) (node (node (lf 50031738724379) (lf 1135039058432458864) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 9002749775282748817420) (lf 4228309023) (lf 4228309023)) (node (lf 137454927306954) (lf 882796790993535014) (lf 137454927306954) (lf 137454927306954)) (lf 3424599)) (node (node (lf 99517413531813) (lf 7600959361861928157208) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101460469257547055112) (lf 7305658328797149446158) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1144050661371822294) (lf 135256305746036) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 810737552788455440))) (node (node (node (lf 1155085) (lf 927833893154439208) (lf 1155085) (lf 1155085)) (node (lf 11879653521) (lf 11006148641) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158341) (lf 8781532967083465801750) (lf 64327135158341) (lf 64327135158341)) (lf 3449251)) (node (node (lf 792713258540826760) (lf 963872585778118714) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12416622761) (lf 115457848393736) (lf 12416622761) (lf 12416622761)) (node (lf 6241869853) (lf 108862657576996) (lf 6241869853) (lf 6241869853)) (lf 3309875)) (node (node (lf 102815008776331) (lf 6198808653873847435288) (lf 102815008776331) (lf 102815008776331)) (node (lf 516157) (lf 130851279847436) (lf 516157) (lf 516157)) (node (lf 140203907735787) (lf 8781596026274342125606) (lf 140203907735787) (lf 140203907735787)) (lf 3285391)) (node (node (lf 100067236438178) (lf 9297870667660967264284) (lf 100067236438178) (lf 100067236438178)) (node (lf 1486237360156401674) (lf 909805195020877838) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 68727731871803) (lf 115455969345586) (lf 68727731871803) (lf 68727731871803)) (lf 878288798956634136))))) (node (node (node (node (node (lf 155653) (lf 810737553325326360) (lf 155653) (lf 155653)) (node (lf 31338833174537) (lf 7896017197248293535772) (lf 31338833174537) (lf 31338833174537)) (node (lf 8634004080183119200394) (lf 7453367389375915655182) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1702428837122097210) (lf 137447141638194) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 42334217674757) (lf 1116985077504344104) (lf 42334217674757) (lf 42334217674757)) (node (lf 32439150206995) (lf 13153894433) (lf 32439150206995) (lf 32439150206995)) (node (lf 14295916741) (lf 9076743922658138800150) (lf 14295916741) (lf 14295916741)) (lf 3178761)) (node (node (lf 5570256915) (lf 1135009371618508858) (lf 5570256915) (lf 5570256915)) (node (lf 16711622809) (lf 137448081276936) (lf 16711622809) (lf 16711622809)) (node (lf 6241755165) (lf 134151425392676) (lf 6241755165) (lf 6241755165)) (lf 3408183)) (node (node (lf 981886983818403978) (lf 8043483061248158040088) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1056829) (lf 909804095509250060) (lf 1056829) (lf 1056829)) (node (lf 1144046262788374734) (lf 9224471006431507546150) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3441009))) (node (node (node (lf 2617319431) (lf 756694358065217564) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 6715398556030482104350) (lf 1417261) (lf 1417261)) (node (lf 112713499443340) (lf 1107963581578444814) (lf 112713499443340) (lf 112713499443340)) (node (lf 114852675792889672658419772) (lf 9003083072441500418116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 918828891648401546) (lf 1144008874291871788) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443154597) (lf 7231754255613330292744) (lf 16443154597) (lf 16443154597)) (node (lf 103367511432038939215151126) (lf 8781397861293667696666) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490065)) (node (node (lf 47830836371475) (lf 1080976071694614604) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094124085) (lf 1125974681821478920) (lf 4094124085) (lf 4094124085)) (node (lf 1056857) (lf 7453376408669798318116) (lf 1056857) (lf 1056857)) (lf 3260743)) (node (node (lf 34636696838159) (lf 9371657641756916432920) (lf 34636696838159) (lf 34636696838159)) (node (lf 5167980613) (lf 9076897039547911536652) (lf 5167980613) (lf 5167980613)) (node (lf 16577880275) (lf 135253084520516) (lf 16577880275) (lf 16577880275)) (lf 3195259))) (node (node (node (lf 79790579942186610048679940) (lf 756694358199435294) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11142328850567594819598) (lf 7600896320263237877800) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 113813078204559) (lf 9076536757075279380502) (lf 113813078204559) (lf 113813078204559)) (node (lf 115457138711701987074490430) (lf 9003083080138081812562) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 87420906365067) (lf 900818892459933748) (lf 87420906365067) (lf 87420906365067)) (node (lf 93696104730989123407855638) (lf 675614714251886600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385289) (lf 945840589646479386) (lf 5973385289) (lf 5973385289)) (lf 3391773)) (node (node (lf 117659959230615) (lf 1144030864524427348) (lf 117659959230615) (lf 117659959230615)) (node (lf 16980091061) (lf 6051225687487578062860) (lf 16980091061) (lf 16980091061)) (node (lf 16712081609) (lf 1125990074984267812) (lf 16712081609) (lf 16712081609)) (lf 3440975)) (node (node (lf 270361) (lf 7600842268271616311320) (lf 270361) (lf 270361)) (node (lf 1468220762757857351) (lf 693632415188598798) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2023543) (lf 130855977467986) (lf 2023543) (lf 2023543)) (lf 3473791))) (node (node (node (lf 5033271307) (lf 1116982328389730334) (lf 5033271307) (lf 5033271307)) (node (lf 7583703085) (lf 9127075848) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 137449020801046) (lf 50033618231379) (lf 50033618231379)) (lf 3195139)) (node (node (lf 10035244966473436856328) (lf 963870386754863158) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 8120639543) (lf 91268592222216) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855771) (lf 1098962979259252762) (lf 138003407855771) (lf 138003407855771)) (lf 3408169)) (node (node (lf 50031738707979) (lf 5756068777307456864272) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325111) (lf 7231871351402665394188) (lf 12819325111) (lf 12819325111)) (node (lf 8389501005) (lf 9076680881059448520742) (lf 8389501005) (lf 8389501005)) (lf 3318163)) (node (node (lf 98967590576290) (lf 9298059816646293913624) (lf 98967590576290) (lf 98967590576290)) (node (lf 110514274869385) (lf 9529868302) (lf 110514274869385) (lf 110514274869385)) (node (lf 113643749955258445950812216) (lf 107759387836466) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 927831143100301328)))) (node (node (node (node (lf 1161938600137375748) (lf 900809545872900120) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 101716168335525) (lf 9298113862040845713436) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 9076680867865308987406) (lf 59928551710789) (lf 59928551710789)) (node (lf 140204713140443) (lf 891820485607211076) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 81000834017446539126980612) (lf 810742501865848876) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 884769) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9076870023447705403414) (lf 1761367) (lf 1761367)) (lf 3178765)) (node (node (lf 14295670937) (lf 927851485340483656) (lf 14295670937) (lf 14295670937)) (node (lf 67623924949019) (lf 1107960283043086344) (lf 67623924949019) (lf 67623924949019)) (node (lf 8523604059) (lf 891802890870865956) (lf 8523604059) (lf 8523604059)) (lf 3506491)) (node (node (lf 10478020867438799962124) (lf 6420178589958019465240) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564857) (lf 7748515293456293724172) (lf 1564857) (lf 1564857)) (node (lf 1144045712696787118) (lf 14093533234) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3252619))) (node (node (node (lf 4764852231) (lf 819744752848519196) (lf 4764852231) (lf 4764852231)) (node (lf 97318390243469) (lf 9371783745845017919518) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 6125012669280108625942) (lf 43435743043599) (lf 43435743043599)) (node (lf 139105067245757) (lf 909835983628353606) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 25840603766799) (lf 900815593925050414) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339772796951) (lf 9224002615577585745928) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 107762474844186) (lf 118211661586583) (lf 118211661586583)) (lf 3227927)) (node (node (lf 84022336846697872777953286) (lf 954876381639639118) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4094074925) (lf 7231763265011608305676) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 9076689887159191650340) (lf 1925315) (lf 1925315)) (lf 3457353)) (node (node (lf 86441664369572614550765582) (lf 7379454317788934766616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4899512325) (lf 675618012786769934) (lf 4899512325) (lf 4899512325)) (node (lf 68727597867061) (lf 13288439878) (lf 68727597867061) (lf 68727597867061)) (lf 3309947))) (node (node (node (lf 79791760605869320014209028) (lf 810737553727979550) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 855780697969049742) (lf 9150512894450206359592) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695949) (lf 7748380190965030502422) (lf 1695949) (lf 1695949)) (node (lf 140204310388927) (lf 9224480053213180903534) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 96217938911371) (lf 963869287243235380) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642742935) (lf 8781325793804024987656) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901657) (lf 7453367395972985421850) (lf 8120901657) (lf 8120901657)) (lf 3522845)) (node (node (lf 84628054252200188107210760) (lf 1135024764781297750) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9298010295745849426076) (lf 7231817308207136849932) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16644964552) (lf 107763280150566) (lf 16644964552) (lf 16644964552)) (lf 3277139)) (node (node (lf 1351717) (lf 7600869289869380583448) (lf 1351717) (lf 1351717)) (node (lf 963883583378350274) (lf 738668407570071566) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 69826975031351) (lf 15972810860) (lf 69826975031351) (lf 69826975031351)) (lf 878285499884830736))) (node (node (node (lf 9597722763) (lf 783718705078321192) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 738668412871671822) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 82470620250134) (lf 120410953392339) (lf 120410953392339)) (lf 3260675)) (node (node (lf 97316511015049) (lf 1116992774085738550) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825541145) (lf 8781397851398063046664) (lf 3825541145) (lf 3825541145)) (node (lf 137453652033690) (lf 7305658340891777351716) (lf 137453652033690) (lf 137453652033690)) (lf 3391789)) (node (node (lf 85232590957989897410068490) (lf 7600743184681767469072) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819292335) (lf 9224119711366920847372) (lf 12819292335) (lf 12819292335)) (node (lf 69826572574799) (lf 9002902911963730853926) (lf 69826572574799) (lf 69826572574799)) (lf 3473761)) (node (node (lf 10846928735012546469894) (lf 9150512885654113337368) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1646789) (lf 9530343438) (lf 1646789) (lf 1646789)) (node (lf 136905775554745) (lf 1126007667169984562) (lf 136905775554745) (lf 136905775554745)) (lf 1080953530431176720)))) (node (node (node (node (lf 872488965) (lf 927848735823216664) (lf 872488965) (lf 872488965)) (node (lf 11342766217) (lf 6715371534432717832222) (lf 11342766217) (lf 11342766217)) (node (lf 59929625468997) (lf 7748542316153569624078) (lf 59929625468997) (lf 59929625468997)) (node (lf 140204578791643) (lf 7748542345840383574084) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 112709673787531) (lf 918828892922937388) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 16375619700) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003847) (lf 7453223280784909303834) (lf 65426781003847) (lf 65426781003847)) (lf 3211535)) (node (node (lf 14228553880) (lf 1080973872671359048) (lf 14228553880) (lf 14228553880)) (node (lf 138001394393243) (lf 891787500258377736) (lf 138001394393243) (lf 138001394393243)) (node (lf 6376054815) (lf 1098968476816916516) (lf 6376054815) (lf 6376054815)) (lf 3440961)) (node (node (lf 10478164998020239958028) (lf 7379409281792660979736) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1515697) (lf 9076689873965052117004) (lf 1515697) (lf 1515697)) (node (lf 1657395039200706608) (lf 16509747250) (lf 1657395039200706608) (lf 1657395039200706608)) (lf 3375481))) (node (node (node (lf 1122313) (lf 927831143905607708) (lf 1122313) (lf 1122313)) (node (lf 96768634421388) (lf 7379481348182792060968) (lf 96768634421388) (lf 96768634421388)) (node (lf 12322920488879339913230) (lf 693636813235109910) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980590780) (lf 9002956972751445442630) (lf 16980590780) (lf 16980590780))) (node (node (lf 43432789794827) (lf 963865988708352046) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638307680295) (lf 78074452492296) (lf 34638307680295) (lf 34638307680295)) (node (lf 118211594469526) (lf 10335649818) (lf 118211594469526) (lf 118211594469526)) (lf 3424537)) (node (node (lf 84023517546408279781031942) (lf 1117005968225271886) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8389107757) (lf 8781289767206029213708) (lf 8389107757) (lf 8389107757)) (node (lf 1597603) (lf 8781559996377811468324) (lf 1597603) (lf 1597603)) (lf 3244363)) (node (node (lf 105014031999119) (lf 9297915701458217795608) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111747322053) (lf 675618016679084046) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104933028021) (lf 137452242026566) (lf 139104933028021) (lf 139104933028021)) (lf 3416479))) (node (node (node (lf 92369178460297) (lf 900809546275553310) (lf 92369178460297) (lf 92369178460297)) (node (lf 1071961176664227982) (lf 7896044228741662457902) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1679561) (lf 107762206408726) (lf 1679561) (lf 1679561)) (lf 140204511707326)) (node (node (lf 927837190414786698) (lf 1135006073083625524) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1107989974287311014) (lf 7453178234893030866952) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072694859) (lf 7748524308352129875994) (lf 67626072694859) (lf 67626072694859)) (lf 3490079)) (node (node (lf 1269787) (lf 1135026963804553306) (lf 1269787) (lf 1269787)) (node (lf 4228341791) (lf 7748371178268217606156) (lf 4228341791) (lf 4228341791)) (node (lf 16846282987) (lf 134151559610406) (lf 16846282987) (lf 16846282987)) (lf 3424597)) (node (node (lf 3557105701) (lf 7379535382582227583000) (lf 3557105701) (lf 3557105701)) (node (lf 1646665) (lf 9076536752677232869390) (lf 1646665) (lf 1646665)) (node (lf 140204444672183) (lf 134156391448686) (lf 140204444672183) (lf 140204444672183)) (lf 756694357259911184))) (node (node (node (lf 13624270987) (lf 837761900606865448) (lf 13624270987) (lf 13624270987)) (node (lf 11879686313) (lf 10067386390) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970954113218) (lf 1125982378402398230) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 3326211)) (node (node (lf 9731940489) (lf 918836589504331834) (lf 9731940489) (lf 9731940489)) (node (lf 12416639145) (lf 107761266884616) (lf 12416639145) (lf 12416639145)) (node (lf 6241869909) (lf 9224119724561060380708) (lf 6241869909) (lf 6241869909)) (lf 3195187)) (node (node (lf 102814874558603) (lf 7895918111459421437968) (lf 102814874558603) (lf 102814874558603)) (node (lf 17114325167) (lf 111060070252556) (lf 17114325167) (lf 17114325167)) (node (lf 1648386740367253550) (lf 909818391442309158) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3178861)) (node (node (lf 100617059377319) (lf 6641539521041959993372) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 137448483930126) (lf 1663051) (lf 1663051)) (node (lf 2056315) (lf 111057922768946) (lf 2056315) (lf 2056315)) (lf 734172511369134104)))) (node (node (node (node (lf 4630618117) (lf 1116982327987077144) (lf 4630618117) (lf 4630618117)) (node (lf 12416524453) (lf 7600815249972386922526) (lf 12416524453) (lf 12416524453)) (node (lf 12249124504285601103884) (lf 945833994321805326) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9298289549712696230074) (lf 9224317900536851087428) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 112710479126669) (lf 981879287706239020) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416622757) (lf 6051162634893771505672) (lf 12416622757) (lf 12416622757)) (node (lf 65427317907479) (lf 747682203894595610) (lf 65427317907479) (lf 65427317907479)) (lf 3375377)) (node (node (lf 30238650343447) (lf 927853684363739212) (lf 30238650343447) (lf 30238650343447)) (node (lf 1126004373065261210) (lf 9002920909869565952008) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 778333) (lf 7748515306650433257508) (lf 778333) (lf 778333)) (lf 3547567)) (node (node (lf 103364630364300) (lf 8043492068447412797464) (lf 103364630364300) (lf 103364630364300)) (node (lf 1663171) (lf 1071933684510982156) (lf 1663171) (lf 1663171)) (node (lf 16577896691) (lf 115461874925636) (lf 16577896691) (lf 16577896691)) (lf 3473785))) (node (node (node (lf 22541666230281) (lf 1080953531236483100) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189316623) (lf 7600869298665473605672) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714439) (lf 7231862349700968775702) (lf 16040714439) (lf 16040714439)) (node (lf 69827243728991) (lf 1071967769371443274) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 81605370651179753903570950) (lf 1135002774548742190) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34638307581975) (lf 8781289765007005958152) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401685) (lf 137449289236506) (lf 5973401685) (lf 5973401685)) (lf 3244315)) (node (node (lf 118209782210711) (lf 981901277938794580) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107357) (lf 7231799293808627335180) (lf 12685107357) (lf 12685107357)) (node (lf 892965) (lf 945846088949710884) (lf 892965) (lf 892965)) (lf 3440973)) (node (node (lf 104464276209806) (lf 6641611576436974796824) (lf 104464276209806) (lf 104464276209806)) (node (lf 116561924366530) (lf 84671925010446) (lf 116561924366530) (lf 116561924366530)) (node (lf 1135043461982863540) (lf 134153975529546) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3359103))) (node (node (node (lf 900812294652559497) (lf 954852741804097566) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3288719377) (lf 9371783759039157452854) (lf 3288719377) (lf 3288719377)) (node (lf 1646737) (lf 10067214358) (lf 1646737) (lf 1646737)) (lf 1056889)) (node (node (lf 26939175854089) (lf 918834390481076278) (lf 26939175854089) (lf 26939175854089)) (node (lf 1515577) (lf 7231862342004387381256) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961290) (lf 8781559990880253329434) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227943)) (node (node (lf 50029859659795) (lf 1144046257687216240) (lf 50029859659795) (lf 50029859659795)) (node (lf 8523341879) (lf 9076536751577721241612) (lf 8523341879) (lf 8523341879)) (node (lf 7584194637) (lf 891803990382493734) (lf 7584194637) (lf 7584194637)) (lf 3473751)) (node (node (lf 810742502202319010) (lf 7822320290746845429784) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1477229061188665352) (lf 7453232281387094294542) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1144050661371822262) (lf 137455329034356) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 819744752043212816))) (node (node (node (lf 42334217674763) (lf 954855490918711336) (lf 42334217674763) (lf 42334217674763)) (node (lf 16174686377) (lf 11006910500) (lf 16174686377) (lf 16174686377)) (node (lf 12544200349672429731908) (lf 9002893895968383074326) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3482023)) (node (node (lf 1812127763) (lf 981886984287633466) (lf 1812127763) (lf 1812127763)) (node (lf 12416622745) (lf 9127690248) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 111061680865316) (lf 6241820749) (lf 6241820749)) (lf 3326259)) (node (node (lf 120407194820747) (lf 6420169582758764707864) (lf 120407194820747) (lf 120407194820747)) (node (lf 516145) (lf 134149814779916) (lf 516145) (lf 516145)) (node (lf 140203907735759) (lf 9076743931454231822374) (lf 140203907735759) (lf 140203907735759)) (lf 3309935)) (node (node (lf 1384489) (lf 6420223628153316507676) (lf 1384489) (lf 1384489)) (node (lf 1486237360290619402) (lf 78072573739022) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69827243499579) (lf 1108000964973576242) (lf 69827243499579) (lf 69827243499579)) (lf 756694357796782104))))) (node (node (node (node (node (lf 90119) (lf 819744752580083736) (lf 90119) (lf 90119)) (node (lf 10920724719606218145800) (lf 9297996768450533867548) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8634058123378647646346) (lf 882783599538503694) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1702429936633724986) (lf 1108016358136594482) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 42334217805837) (lf 1134999476013858856) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378131176279400466) (lf 13288128545) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16443416787) (lf 1071939182069121046) (lf 16443416787) (lf 16443416787)) (lf 3211529)) (node (node (lf 5570453523) (lf 1144016570873266234) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 882780298319118344) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 135250937036836) (lf 8389369885) (lf 8389369885)) (lf 3506487)) (node (node (lf 981886983952621706) (lf 9297861658262689251352) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 401441) (lf 76973062111244) (lf 401441) (lf 401441)) (node (lf 1144046262788374702) (lf 13153894450) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3457393))) (node (node (node (lf 4764803079) (lf 774708756574732316) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 6862972508620426952734) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 9003083042754686468110) (lf 1695823) (lf 1695823)) (node (lf 114852675792889672658288700) (lf 9076870048736472842308) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 918828892453707914) (lf 810743601377476654) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1098981675520925860) (lf 7748263089678137262088) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 103367511432038939215052822) (lf 9076545766473557393434) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3522833)) (node (node (lf 30238650327047) (lf 1117004868713644108) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094124077) (lf 9003083039456151584776) (lf 4094124077) (lf 4094124077)) (node (lf 729121) (lf 7748524313849688014884) (lf 729121) (lf 729121)) (lf 3293511)) (node (node (lf 52228882882575) (lf 6420223625954293252120) (lf 52228882882575) (lf 52228882882575)) (node (lf 42336097181701) (lf 6051207674188580175886) (lf 42336097181701) (lf 42336097181701)) (node (lf 16846315731) (lf 137452107808836) (lf 16846315731) (lf 16846315731)) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 774708756708950046) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 131403519221903) (lf 7822320299542938452008) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717199) (lf 91269531746326) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204578889967) (lf 1099009158747635820) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 96216999387275) (lf 918833290969448500) (lf 96216999387275) (lf 96216999387275)) (node (lf 93696104730989123407757334) (lf 7305586267904576503816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 84669643505690) (lf 8120901717) (lf 8120901717)) (lf 3440925)) (node (node (lf 117659959279767) (lf 981902377450422358) (lf 117659959279767) (lf 117659959279767)) (node (lf 12684992669) (lf 6125012663782550487052) (lf 12684992669) (lf 12684992669)) (node (lf 16712081577) (lf 9076870031144286797860) (lf 16712081577) (lf 16712081577)) (lf 3457359)) (node (node (lf 270353) (lf 9150368770466037219352) (lf 270353) (lf 270353)) (node (lf 1468216364308684806) (lf 8781343811501069385742) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 69827109511255) (lf 134154512400466) (lf 69827109511255) (lf 69827109511255)) (lf 3506559))) (node (node (node (lf 1812062219) (lf 1134996726899245086) (lf 1812062219) (lf 1812062219)) (node (lf 3288670225) (lf 675616918576742412) (lf 3288670225) (lf 3288670225)) (node (lf 1522263958689046546) (lf 882787994900512790) (lf 1522263958689046546) (lf 1522263958689046546)) (lf 3219847)) (node (node (lf 79724190736521) (lf 963877534855512118) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639465) (lf 747672308289945608) (lf 3825639465) (lf 3825639465)) (node (lf 138003407790235) (lf 91270471270436) (lf 138003407790235) (lf 138003407790235)) (lf 3424553)) (node (node (lf 85231410240267290920763402) (lf 5829855753602429288464) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325103) (lf 7453232280287582666764) (lf 12819325103) (lf 12819325103)) (node (lf 68726792233005) (lf 7748524314949199642662) (lf 68726792233005) (lf 68726792233005)) (lf 3375457)) (node (node (lf 1368103) (lf 9371846792941266337816) (lf 1368103) (lf 1368103)) (node (lf 1646791) (lf 107761669537806) (lf 1646791) (lf 1646791)) (node (lf 13872528070710259286072) (lf 1071964470836232242) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 954852740864573456)))) (node (node (node (node (lf 1335435) (lf 900827138058944536) (lf 1335435) (lf 1335435)) (node (lf 92919941079177) (lf 6346436652957855711262) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 891790798793261070) (lf 42336231399437) (lf 42336231399437)) (node (lf 140204713140411) (lf 8781541999571487998020) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 81000834017453136398098436) (lf 819749701120606252) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 31339638579237) (lf 1056876) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106587207) (lf 9076897045045469675542) (lf 48934106587207) (lf 48934106587207)) (lf 3244301)) (node (node (lf 14295670941) (lf 954873083104755784) (lf 14295670941) (lf 14295670941)) (node (lf 11585104751533025091634) (lf 882780301003620360) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6376087583) (lf 945846087204618276) (lf 6376087583) (lf 6376087583)) (lf 3350935)) (node (node (lf 10478164982626875817996) (lf 6641539518842936737816) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564849) (lf 882782500026875916) (lf 1564849) (lf 1564849)) (node (lf 1974385) (lf 884786) (lf 1974385) (lf 1974385)) (lf 3277175))) (node (node (node (lf 2617434119) (lf 837759151358033948) (lf 2617434119) (lf 2617434119)) (node (lf 103915460010125) (lf 7379472340983537303592) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 84672461881366) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980590836) (lf 9002920943954426413126) (lf 16980590836) (lf 16980590836))) (node (node (lf 43432789811215) (lf 918829992434565166) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772698647) (lf 5534662808028219293704) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164759) (lf 108861986488346) (lf 135804116164759) (lf 135804116164759)) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 963883580894396494) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074909) (lf 7305550241306580729868) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 9224263839749136498724) (lf 1925283) (lf 1925283)) (lf 3539273)) (node (node (lf 87421577519247) (lf 7600815246673852039192) (lf 87421577519247) (lf 87421577519247)) (node (lf 5704884293) (lf 7231799294908138962958) (lf 5704884293) (lf 5704884293)) (node (lf 66528305913909) (lf 130855172161606) (lf 66528305913909) (lf 66528305913909)) (lf 3342715))) (node (node (node (lf 92919001391241) (lf 819744752982736926) (lf 92919001391241) (lf 92919001391241)) (node (lf 1071961176731410598) (lf 6862999537914772619308) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1695945) (lf 8781397859094644441110) (lf 1695945) (lf 1695945)) (lf 140204511772910)) (node (node (lf 113811198828687) (lf 981883685752750132) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322647) (lf 9076473698983914684424) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 7748515301152875118618) (lf 1794139) (lf 1794139)) (lf 3359007)) (node (node (lf 10330573028833030774792) (lf 1144031964036055126) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564735) (lf 90169349013516) (lf 1564735) (lf 1564735)) (node (lf 16644964520) (lf 108862791794726) (lf 16644964520) (lf 16644964520)) (lf 3293523)) (node (node (lf 29140078370853) (lf 7379517368183718068248) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263121064130) (lf 7231862345302922264590) (lf 113263121064130) (lf 113263121064130)) (node (lf 1684412239320891446) (lf 16375513196) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 734172510832263184))) (node (node (node (lf 10403029131) (lf 878297596123529256) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 9529729038) (lf 11879702697) (lf 11879702697)) (node (lf 981902380739748034) (lf 1071939182068645910) (lf 981902380739748034) (lf 981902380739748034)) (lf 3285391)) (node (node (lf 9731956873) (lf 1135007172595253302) (lf 9731956873) (lf 9731956873)) (node (lf 8120639529) (lf 9002758780282980319240) (lf 8120639529) (lf 8120639529)) (node (lf 137453651968154) (lf 747687705345048612) (lf 137453651968154) (lf 137453651968154)) (lf 3457325)) (node (node (lf 87421711769739) (lf 7822104113566684741648) (lf 87421711769739) (lf 87421711769739)) (node (lf 12819292319) (lf 9395650572) (lf 12819292319) (lf 12819292319)) (node (lf 69826572574767) (lf 9076689888258703278118) (lf 69826572574767) (lf 69826572574767)) (lf 3490145)) (node (node (lf 1324083581899038726) (lf 9371873814539030609944) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 13490495625) (lf 130851414065166) (lf 13490495625) (lf 13490495625)) (node (lf 16712130745) (lf 909835981346619442) (lf 16712130745) (lf 16712130745)) (lf 1116982327450206224)))) (node (node (node (node (lf 2483101701) (lf 963859940656201752) (lf 2483101701) (lf 2483101701)) (node (lf 97318121808009) (lf 6862945487022662680606) (lf 97318121808009) (lf 97318121808009)) (node (lf 51132458639373) (lf 909805197302775822) (lf 51132458639373) (lf 51132458639373)) (node (lf 140204578660539) (lf 909834884116725828) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 95118293049483) (lf 927836092177694764) (lf 95118293049483) (lf 95118293049483)) (node (lf 11363464596172608782372) (lf 16509747233) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 47834326425623) (lf 7748371185964799000602) (lf 47834326425623) (lf 47834326425623)) (lf 3244303)) (node (node (lf 14228553884) (lf 1117002669690388552) (lf 14228553884) (lf 14228553884)) (node (lf 138001528610971) (lf 8781541966586139164680) (lf 138001528610971) (lf 138001528610971)) (node (lf 8523604047) (lf 1107975676205875236) (lf 8523604047) (lf 8523604047)) (lf 3473729)) (node (node (lf 10537361549) (lf 7526983234382605828120) (lf 10537361549) (lf 10537361549)) (node (lf 104466222612656) (lf 9002920912068589207564) (lf 104466222612656) (lf 104466222612656)) (node (lf 1974511) (lf 16778215474) (lf 1974511) (lf 1974511)) (lf 3408249))) (node (node (node (lf 13745036271621) (lf 954852741669879836) (lf 13745036271621) (lf 13745036271621)) (node (lf 103365905588364) (lf 7600842277067709333544) (lf 103365905588364) (lf 103365905588364)) (node (lf 13893198023) (lf 9076491721079005593622) (lf 13893198023) (lf 13893198023)) (node (lf 16980541628) (lf 9224317901636362715206) (lf 16980541628) (lf 16980541628))) (node (node (lf 43433863536651) (lf 981880387217866798) (lf 43433863536651) (lf 43433863536651)) (node (lf 30239992635415) (lf 7231763262812585050120) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254360342678) (lf 130852219371546) (lf 135254360342678) (lf 135254360342678)) (lf 3490073)) (node (node (lf 100615985504407) (lf 1135020366734786638) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 9002650696090946486284) (lf 8389107741) (lf 8389107741)) (node (lf 133056612024482) (lf 9002920925262728740900) (lf 133056612024482) (lf 133056612024482)) (lf 3260747)) (node (node (lf 855771350710796430) (lf 6420241640352802766872) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 954875284611965122) (lf 8781325797102559870990) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 136905641074869) (lf 115462277578826) (lf 136905641074869) (lf 136905641074869)) (lf 3441021))) (node (node (node (lf 109961364504713) (lf 900827138461597726) (lf 109961364504713) (lf 109961364504713)) (node (lf 1450033) (lf 8043618181331607306286) (lf 1450033) (lf 1450033)) (node (lf 1974477) (lf 108861718052886) (lf 1974477) (lf 1974477)) (lf 140204243271870)) (node (node (lf 927837191354310794) (lf 1144013272338382900) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1107989974287310998) (lf 6125057697579801018376) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 50033349713947) (lf 9224263834251578359834) (lf 50033349713947) (lf 50033349713947)) (lf 3522847)) (node (node (lf 32437673631771) (lf 1144034163059310682) (lf 32437673631771) (lf 32437673631771)) (node (lf 8523341883) (lf 738667311950757900) (lf 8523341883) (lf 8523341883)) (node (lf 16040943819) (lf 135251071254566) (lf 16040943819) (lf 16040943819)) (lf 3490133)) (node (node (lf 2751766533) (lf 7600896311467144855576) (lf 2751766533) (lf 2751766533)) (node (lf 48933166964805) (lf 9224110705267177717774) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905775308983) (lf 135255903092846) (lf 136905775308983) (lf 136905775308983)) (lf 774708755769425936))) (node (node (node (lf 13624369291) (lf 900812295390167080) (lf 13624369291) (lf 13624369291)) (node (lf 11879686289) (lf 10335035418) (lf 11879686289) (lf 11879686289)) (node (lf 1744981) (lf 7305793441184017317910) (lf 1744981) (lf 1744981)) (lf 3350935)) (node (node (lf 11879456909) (lf 927843788759089210) (lf 11879456909) (lf 11879456909)) (node (lf 12416639129) (lf 108860778528776) (lf 12416639129) (lf 12416639129)) (node (lf 6241869901) (lf 11006263332) (lf 6241869901) (lf 6241869901)) (lf 3227955)) (node (node (lf 120407060603019) (lf 8043618164838932889616) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325151) (lf 115458116829196) (lf 17114325151) (lf 17114325151)) (node (lf 1648379043718479918) (lf 8781559997477323096102) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3211631)) (node (node (lf 95668787273890) (lf 6862900449926877265948) (lf 95668787273890) (lf 95668787273890)) (node (lf 50033081294923) (lf 882783596854001678) (lf 50033081294923) (lf 50033081294923)) (node (lf 69827377979483) (lf 1071967769371164722) (lf 69827377979483) (lf 69827377979483)) (lf 878287699444989976)))) (node (node (node (node (lf 4630814725) (lf 1134996726496591896) (lf 4630814725) (lf 4630814725)) (node (lf 11342749833) (lf 7822176178857304195102) (lf 11342749833) (lf 11342749833)) (node (lf 13758980293) (lf 9002956941965119864846) (lf 13758980293) (lf 13758980293)) (node (lf 9372076526007534436538) (lf 1071964470836559940) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 112711552966797) (lf 1080958479508570156) (lf 112711552966797) (lf 112711552966797)) (node (lf 16443187381) (lf 6124949611188743929864) (lf 16443187381) (lf 16443187381)) (node (lf 65426780905495) (lf 7231871359099246788634) (lf 65426780905495) (lf 65426780905495)) (lf 3408145)) (node (node (lf 47830836387863) (lf 954875282128011340) (lf 47830836387863) (lf 47830836387863)) (node (lf 137451571470490) (lf 1071931485487726600) (lf 137451571470490) (lf 137451571470490)) (node (lf 778273) (lf 882795694166409252) (lf 778273) (lf 778273)) (lf 3162439)) (node (node (lf 1302559) (lf 8855148807692109463576) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 1098955282677858316) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 13154222148) (lf 16846332147) (lf 16846332147)) (lf 3506553))) (node (node (node (lf 40133852274697) (lf 1116982328255512604) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026184060967) (lf 7379517376979811090472) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893165199) (lf 7305649325995941199894) (lf 13893165199) (lf 13893165199)) (node (lf 115457138711704186634747966) (lf 1098989367538319434) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 81605370723237347941498886) (lf 1144009973803499566) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65425170161703) (lf 9002650693891923230728) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401673) (lf 882790193923768346) (lf 5973401673) (lf 5973401673)) (lf 3277083)) (node (node (lf 100066162573463) (lf 1080980469741125716) (lf 100066162573463) (lf 100066162573463)) (node (lf 16980091067) (lf 7453160222693544607756) (lf 16980091067) (lf 16980091067)) (node (lf 958533) (lf 9224317882944665042980) (lf 958533) (lf 958533)) (lf 3457357)) (node (node (lf 104464276177038) (lf 6715398552731947221016) (lf 104464276177038) (lf 104464276177038)) (node (lf 1630279) (lf 7231817309306648477710) (lf 1630279) (lf 1630279)) (node (lf 1117027414004367540) (lf 135253487173706) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3383707))) (node (node (node (lf 1138699) (lf 963859941058854942) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 7527172402059630149686) (lf 7583703087) (lf 7583703087)) (node (lf 1974417) (lf 130851950936086) (lf 1974417) (lf 1974417)) (lf 1056881)) (node (node (lf 82208726765350394861289480) (lf 927841589735833654) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825655861) (lf 738665112927502344) (lf 3825655861) (lf 3825655861)) (node (lf 104576584825608357357895706) (lf 9002920919765170602010) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260711)) (node (node (lf 32437673615371) (lf 1135043456478969976) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228243487) (lf 9224110704167666089996) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930637) (lf 909818389160411174) (lf 68727060930637) (lf 68727060930637)) (lf 3359067)) (node (node (lf 810742502202319010) (lf 8043681219631762702360) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1477229061188648968) (lf 747675610717143054) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1117028513516011702) (lf 137455463252086) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 837759150552727568))) (node (node (node (lf 24740957921293) (lf 963862690173468712) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686353) (lf 11140382753) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230546) (lf 9076680872263355498518) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 3514795)) (node (node (lf 3422740499) (lf 981891933633462330) (lf 3422740499) (lf 3422740499)) (node (lf 16711622837) (lf 130851011411976) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 115459727441956) (lf 8389369941) (lf 8389369941)) (lf 3375413)) (node (node (lf 120409073901723) (lf 6862891440528599253016) (lf 120409073901723) (lf 120409073901723)) (node (lf 516129) (lf 135249326424076) (lf 516129) (lf 516129)) (node (lf 140203907735727) (lf 9224317884044176670758) (lf 140203907735727) (lf 140203907735727)) (lf 3342703)) (node (node (lf 26940786663461) (lf 7379454319987958022172) (lf 26940786663461) (lf 26940786663461)) (node (lf 120410416455883) (lf 1071934784022134798) (lf 120410416455883) (lf 120410416455883)) (node (lf 1702429936701104218) (lf 130849266565170) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 878294296514854936))))))
set_option maxRecDepth 524288 in
private def p33861 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3be45a98489054d3be61088ef88ddf0ccc1da89970a0a0654364867d0dde08ac2b38efb8c6e268a77cc98b16ca0ed42a48997133e158c5b44ee3806e00d408d8ee5034200e400b801500321d7c76e898903123be40ed8b53022612247714ef9806a3b7477bc18902213bd60ed83bb16a53bb60d08eec9de7152c4d04ef1934616b44d04eed83123b744c48eed02213bbe1088b649ddb2d841508b4e96c32d841cb820b169d3bae13a834103b608c2754c32f1d513ba60ed82328d8f065414d86c70f361c0a773c5a30a6d3b960aa8ed29dc7076c770c341054d1d7e0c481a102aa046c01b803901ba071c0558015002e1d7c1c68391036e0c647678ed51dbf262476cc2fb02213b5619482dd05fa0c0417b8a13142a3aa614183511d520a5a3afc75f0312068408d803b006e00e406c80ab0032005c01a8ed901523b541c58edd02260444153848919f13b7608d81529dab05540db8ed49db305540558ed91db70e2c1c782329db306dc0a9811113120d0476bc275046526d61a08275072d1d7e0c4803b006e00d43af89b503120364054811b03420554769811b1dab054c22a89949da702ac0dc49c193ae02c44e04ed1863206dc0a989929d9f285c18089929d9b1b2c1c4867f0e311d7e0c4875f136b072414e81110602078a3afc189006a02ac01c8037023605540d0822f0ebe0ca40e380151d860a940ed8637136a196c28381950d9619fc3dd86290a72189a4dac15313693b2e6c78ec98a72364a763c5391aa537e66fa85391bf126ae29c8dbc8ebf1d7c4d5838d053a06dc0888301142d1d7e18c875f071a3b0c0ed815313113b161b2831893573b0c0ed8153135508360e4829d041a078a761c15302213b060a9898c8cd70e643354e8d9d1a1aaa75fc30102a53ae669b8eb38a7234ca3afc369036d1a5634a87a70e65062e1cc85368233062c01c803703420054759875f0032005c01a811b03123ae408c4ebd8e6a1d2a75cc0151d713aee3b287ac9d7314e45c34eb781863ad634b87229d67001400084a09d6339643994eaf9d1e11aa755c0c31cdb1b7434bc78d0d2d1ea639086670e660fe23d2c39b095611d23bac7bf0e111d7e002800105863aca3acc5550a6d1bb62f585de8db7191c2f046af8732004a1e6c39b079919be32385550b09191632c85170c89198e32c86448c031ed436245698cbe164c15ec3890f0e1e2438b42298a72376a0c5c1a1006e00e406e8005000208a40c58243048202c415e84a1856e3aca15ec189007600dc01c81c701b200640028001057a0ca419b84a10bfe133c26b8eb3003203646c784a1007600dc0018001058618041e3866f0146102c1fc87310cc61dd42b4466f8022361c6ca8d8d0b4a19ae24284728c03001400180010e421c94333866f0e661abc1fc812f0816123405180111b2a36342d284748bff0014001816d0d7e19bc39b83fc894312840518d870846362a250c0711b150af6541800500023acc00a82c31d621c4438986830cf21c243ac87bd0d8a065428e852109f614042838645000a000c00082bd078e1284187816d0d761af4333866b0d561d2c755812e894300140008601094204bc35586670f4a17fa300c00508d217fc291c74b09bb1e343d442bd800a000c39086670d761e940b685ff061d062e0d08229031200dc01c8005000607b415b8a830a460ca419b818b1cda05b46c78039006e07b415b82bd058600040f780d9006e071c00c80050006000436c86db0dba1b7c33186670cd619bc3ba87a50d2e1abc061812f091a109c54184dd0dda028c20585698ad2163c29c8d871b2a36246c985eb1d0513762888431092e10b424885290ece1a0c3af87bd09ba19143004e6d8072000473686ba8ddb00441e98d888a4700e401b81a103da0af415b8229031203740e3801500023ac438887130e2e1a0c33c867d0e121b143c3819509f6141428381ef01ba036400c80050006000436c86db0dba198c333866b0eea1aec39987a50d2e05b4061830f0a463abc1fd8df48a4715a42ff856d0b2508a601b803901ba071c00a8017000a000419982290dda1bbc33c867d0e261b240ca85231d623ace09686af0cde1b7c0f84eb1855e0af41c44b898f7e1d623a1c7810bdb1efc3a1411997162e245a88b830b3a122415285bf023217b40a94eaf80e2028c2118de49d5b0a940f24eab88d21282754c7010e0619e433d87130d8e0e24291819483db001400081ed025a3a9e36f8ea58ef61aba751ce97078d1c9e3b287269d43054425c4673801a19c633986709cbf397c1e346778cee1b8a74fc6e307963a7633b87289d371e9c34a4e779cee07ca74cc4ad028d3a5e39387650dc13a562358e939d1e0f2a748c49507963954747c7211d1b1e9c3a447358f1a1cd2745c2b905153a261ce842307793a1e1448e7d08d11d3e3b2874e9d0b1dec3a64e8387c61532740c03303e139fe235828b1cfb1d3c3b286fa9cf700ac12181f29cf31e9c37a4e778db6199c37a828a9ceb0a341444e73852a0a22346c7a30d191be63bd86f89ce30fec737c00d0e6a1e343344e6d9cb207ba735c7650e7139a620683fa9ccf01ac1fe4e658856398e1fe8e618796397e72d87329cbb01b40094e5b8f4e1c82296c52d0a5612b423a4e598f4e1b6a72bc42b07953956082846a9ca700cc0f94e5183960932727c2690b25) (ReplayFast.packedGroup 6 0xdc00c8015002e044408d80d9022627045a282a1072e2d2c137820b168e0b4c15b8991015a26fa4e0c9b5138202a24e3c0af138927061da8c93054208641cb49bd823600d40a947ff88de11c42d384ee8ea7324c1cc83bb19251c061cc83ba8a63046c05587010a611c2676a83888a631d4c08d8037007202ac38485310ffa1ffc0dc897d82de004a298c7091dda0ddc1b98369069e1d4c08d803b006e03740558531037205cc22789e713aa270c4ef85fd0a1a196422889e10ade190c3de86830f02164a298c0370ea63bb41b98017038e03741b489c106de26f41bb89c90cb20a5c4be803b16a200d41c78709023602ac00c8015037205bc4e489bd1e02152c4e3853108aa172477f4f018392072c11145318a62177277fc10f032e2e4477dc39907791c2677683730ea600ec01b80390e1226b44d380b11a7f113c4d747099dda0ddc1b7836907160d3c3a98119007600dc06e81c7002a34fc156844f06ee0dcc1b78369069e3bea156c98113ce27544e786590652063436186c50d0619e4384871307120b9415689e3062217d42fc89e50b6a18ca77dc1c7137a2d444e489c109e21964194818d0d8a19e4389838905ca152c4e3c9ed0162271a50dca1b13cd3be61cd80129ddb046c05581be8a6314c40094ecd80de02824ddc5a30bb526de4db80b1137527c632c865d13e139e634087729a7f1d4c0884b5b8422093250dc6590f31262e0fa82d28f33273c4e5829713a91d4e08d80ab006a3b74380c38d037d1bc60fc824c8d5739e435546bb8bce199e33d879888fb14a436287b50ed10e16766818c83f7088c0eec1cb03f504660e380dd007200dc0d08119070a02ac08d8155071a06dc0ee89890606268400080050006005c17d898f05ea264432e829702ce1aec33386ab025e13041c882dd08fa0b042d485ad1df50a5e1a8829688fb071c06e8039006e068408c83850156046c0aa838d036e07744c482fb131e25e41c8832d1dfe262a0eec39105ba055400c8017000a000c00082fd06020bdc18289f3142a284c510810b143e16bc26382c1065a0c9450781671dee1aec50d866709fa1aac0ee812e8583197414d87010cf21c4c3cb8389058217921c2c7530de20e2c0d08037006a005c00a801901ba00e401d815502323b7469f8979132a2624087899b1df2262c5ad899708fa0e140ce447d84563bb21c2c0d916b600d400b8015003200dc0e3803902aa068408c8edd1a7e25e44c486f107161d4c77c80a500e2043c4cd899709fa262c002800300020e1419383351326059c4d1836b0d76269433386ab025e144c23e899d0c2613ba5adc1a1006e00d40aa81191dba34fc4bc86f107161fe43fd8b5a9df3043c0d087f90ff605540ed8ef7077a3be45a94ef7813e06723a9c035002e071c06e80370076068476e8d3f132a046c378898f1da23bda23ec4bd08ca14a423e87690f6a1d4a3b7c67f0ede14a2768c3671da2264a77fc7f90ff6067477cc09700253b461a7836d06ea26444d287418cb20a5a378c1a1006e00d400b80150032037401c815502323b7469f89790de20d0c4c487f90ff602ac087899b136a262c1cb827d133e1d04115899716b72d6c0ce422b89fa158c1154b5b8132004a3a0c035006e046c01c898912f20d0c4da898b02aa0c9c76846f1834200dc01a8017002a006406e80390076046476e8d3f131e26544c487f912f23be419183470696066c4c589a30de2265c3a083b5133607942d88b5b0a96170a3a0c1e516a51bc62818567045708ac20e86f10ee21d0277cc037034200d401c803b1dba34fc4ca898902360e5c1378ef79d8202c4772c44f13313b7e1c486631dab1c44769c7bf0f793aa63d386aa9a7f055408d8ed296a3270c05889da863b34fc26b8d3a852f0c9416f828307120c7414b4a178f6a1c024e4c9c9016227ba4dec9bf016227424c1c1c90d5d25f64de80b1139913c64be80b11305127614d8389063b1c043da871283bb197424087530cf21da43cb8529093a179208cc1a102aa046c01b803901ba071c0558015002e07742fa811905ba0e341c881b709e2262417d82f5131e2644754831d1d9d13c61c8838d06023b5418e8a168233077408c81a1023600ec01b8039038e00d47728edd131213c45a84b61861a264a5a8c9950bea062400c8015002e2d445b08b531dbe044a5b0c5f50312044c76f8eee96a3005400b8ef716c20ce41508993061a2d42771c469144705b43a586bd8f1a1af2278c035006e046c77281a10076005c00a8019038e00e40ee8edd132a26242788ef70716288c2fa8189022633e476fc38b09123be431983371345288e2fa818902aa076c4c5831f0666264c0898ef90ebd13c601a80371dca00ec4ca8039031203640558019002e044451184f10672264c1868cf689e317d40c4811319f206240aa83b5090a028c038831d09e2264c0ad899c944726544c4818903b602a40aa82a102263b441da875f861a361a0eec1a102aa046c01b80390156006400a80170ebe3b8c1c681b703123b7c1ca839103120bf41808305108a288450981171dfa07745a9848916b616b431b8a229dfb078c1184ef9876a12244cb8505032a1b2433e873f083a18dc4d1855f1ddb15244cf4ee3806a005c00a8019007200dc01d81190ebe046c7728eed0716068476e8989132a3b8c0c481110226)) (q (ReplayFast.packedGroup 6 0xaf615e859487770e6c1f183ba88ff19ec3aa847e8e9b0cdc28386270e9a179235ac79b0d6926e638a83888eaf1ad43cd86a08cff19fc3ab447d88fa064a4dbc2f10bca053c4d9c79f0d6f1dc435b49b180ea004a4d7c13b02a51d4e2d68752935b14a4070867d0ed926a64d087668d471ad43cd876a8cfb19f435149a58f0226863df86ce933f083c0f1499b88ce39f414346ef8dde0a624cac6df0df20a1a4c8c1510289262610f81e2877b0e641de41e38392078a4c0c5bd12f7043c2dd43bd89120ef240ac3f10771203e34086a68d8f070c36347878cfa1e1a396c79d0f121cb23c2c72b0f361e12375c6810dd51ece03880128f4701dc009409b8136004a3ccc26b0b291d4e198862a8e9b1e5c381c7b50f651bbe381879b0f6d1b8e13485948db301a41fc46bb820e39fa342c073030d19e62358531801a1d343bd866c89e301241e9c6d905831e8c34242978dc63a741e4422b895a00ea0d3c073002504660bb819c81bb03741958327140503765008335140d02a6260865d05ca0d642e589a680770e6c1e9403988fa065201bc03b006e00e406e80170a6202a408c822b034e08ac0e380ab05f60bd418182c1138219e40578297101e278c32e84f10f310a5e22789c106060bd417d8815139a27444f6865d052e13c44eb467986060bd417d81c7131e26444d0865d052e3b3c3fd80ab138213c64df817582ea004a160c22b0e260ed416080ad089e270a160c22b0e260ed4227899484570e541c882dd038e02ac17e830105ee0c1411589c10cf202bc35d8a3b147e292432e82971486042c52384c70b5e0b0419684f1145d1aee18282f706020bf4085844f13820e541c882dd149a28f45208a4b0cba131c2d782970582291419684f1146119e64e0830505ee0c0417e839507220b745098a151442197414b810b1d9e287c26385af05820cb450784f1937e065c77e422b845628640568a348457113c11580ad015e28da115ca110162287208cc531007600dc01c803502323b740d3c989015e26bc22789ac834b01bc0524119815214c408c803b006e03740e380ab0032005400b80351dba06944ca80ad015e270c4ed81a7068609bc1cb836706da273c4ea880f021e27742788451089a27844ec822b1372065c77a422b864e08aa278c753077632fc10882b7193d069e13784f1072e13c4137833d0696279432d89810f31069601a80370a6202a476e811b034a19e405781a7038e1bbc1378343072e0dd41b6854b13e2113c4f789d113da1724172810f13d6131c22a89e909fa14a435d876a8cf3071c05586791dca26644c8826f06860e5c1a78375134a152c4d085c9021e266c263897a932f196427a85fd0e8314a43a0864092f7145c32c845508b6265c4cf84fd0ada1ffe29486630e833b4c3b341a5806a005c06e80370a6202a476e81c7015625ec0d280af0dde26a4227826f133227443a0854b13da197414b87ff13ad1d061ba836713de1d044eb49a9889e27324ccc36d1331269e1c486bb0e2925ee01a801701ba00dc2988edd038e02ac4c786ef04de3b444cc89911de602a4298803701ba071c00b897a933309bc4c0c1f5049925ee32e829713261ffe19e83968f7b1ef43df87b08de30cf4341c365072d0e163ff84ea815314c408c803b006e00e406e81c7002a02a416e83850d0626b450c89ff05fa0c140d28a3b13322922341c2dd05f60c0418189cb132a26044db89e2870b02a41ca838d05ba14c408c8037007203740e380ab002a1a0c4de89890ffa25ec05681a5134e26c41c2832f13520bcc37849b18cba197c4d98545136126f616e80ab05fa0bdc18289bd13820e541c686f093830e541c68e50937f0e441c68318937b071c4de80ad034a28cc4fe8999147126f64f98a1314422854508832f0cba0d641c249b7834a2666197865d07091c4e05880af13191a0e05483011db102a608d803b006e00e401a80a90d06054c4d64683815214c408d8037007200d40a98989015e34fa156c59f0a6d094e19c8318815314c408c803b006e03740e380ab002a26f40548995015a06940d380af1386276c4c0811104a60e2c1ba836706da0ab2159c06f002507b639083c88153113c4de80a90a620acc01a8015003200dc08d868300de005c4cc89bd015214c41598035002a006401b811b0d0601bc377836d047600e41f68b8303da3bba341c18106ce19e2159c2b3015226f4298803701b2006400a8017006a1a0c37780ab0e2626661f68b528e2709bc5ad46ef823619e633c844f07691b1615d82c316c51a0e4da8ecc8cf302c40578ec089e30dd41b3836d14350ed64cc80ad1389082e3898388815326f42988119007600dc06e81c7002a005c105834f071602a44ca80ad13860dd41b3836d055a286a0f6c2b703da02bc4e840a9889e26f408982b304160e3c2988119006e03740558019002a005c0548b45169a076c15283b506ea260c278821104a215242ab858489e302ac03c43b58716071c27889b70dde02b44e340a9822603641da8c9303b6115405443b5871e0e2c1da8ee901510ace4de8110841726f42988119007600dc06e81c7015600541058995130202b40d281a7015e270c4ed811104a7094c4da89b884a709bc199818d0d861b1434186790f7a1c4c126825303ea15ac2c189cf13ce196433182b30711082e4de85310232) (ReplayFast.packedGroup 6 0x15427adc36d1eb30bdc16a45cf8bc6173a79ac1071e693d5e19586270e06082a7aac2a91e053d4e34786689ea3121477d4f4f89ca272a7a6c54b0b7d1c3e1b483188e1b1c3c3864f4b89ca1e327a4c2bb01fe0a2a7a3c39f05653d161cf81a69e8719b435f81689e83139430f4f3f854a078a79ec34104da0e5a79dc4350e86164a79cc59f1e6f16e430e4ead83923ab279ac2b9050d3cce14681e29e631e3c36f4f2f8cce17a216dc02d05b53cb601781f09dd3040424c82c31dd13cae24a8e7896c7087c1f58b629e5308440fb47098e12190a793c21f07d61542792c3d50e013c8e256822b089e0f42790c6f90cd93c7e21e8ed09e3b03f433a4f1b87aa0f2278cc3450c6d3c5e17c85f29e273c4c0514f15887a1ed61f383ce85b710b43da42d985b60e3416c47b58f6a0f1a789c34704653c4624187009e1f0f8c1dc4f0d89063bea785c2b915893c26267848d0f193c1e2a8854d1e0b0c0c2f949cd890611c23c6c5a708e903a607480a0862f065c3c68113022e0c5418b89cc9e070a341434eff87fa3bf675e84689def155450a4ef5860e1e32779c34b0c3928de26b8a369ddf14c42334eed8a763482774c02f02693b96161802f03e53b761f887009dab0f943804ed187c60f3a767cc3f08cd3b0622683b8878b10ac1e24ebb9d5204d2751c19703013a7636a83889cff14ec5e742bf8daa1c32158c2bf05621c6a73cc033079139be3a387689cc70f8c1e84e6189121c02728c70b0415393e14a82869a7f0b5464fc2f70281324e1ea8c3f88ee1c025b1c0e700b12d6e0a8805a96a3290c5224b4d805a10b473083f896970ee477d83d508ee0f247478a12968f04cc752866c949b00843394a4b8ce61bec1434a4985ea0b5a523c7870b25290e18a8a42948b167c2aa861f0c3a192c316839694870c5c1cb47978f2e1c0c313408d81b60232520c031079128fe23b828d0b7d28f624a8499187d28ee2468427007528e626b83cf07a2109c2468a3787fa3af43b94a35804619ca519c24903ed27561a48636939f008406d80150cd21a3c04649cd85fa0e5a4dec06f0d5d26de1af89ce936b054408949978ede1f1a4c5c39b03920aca3dac3f90f4f0f5420583b883db07b43324771805a1dc23cdc1c905591e36037819703091e261cd82b28ef7104c1fc477389ae39523b8c42d07951b3e0e186ce8073070c01c474d86ae265a363c65b0e991a8e0e286a2865f0cbc36347138cba26da1dac71307691db632e89bc8ed707144e6441d89fa10723b2c65b13a91d4e32e87528ec70bec4da471d85ea262a2f4c65d0bd1179e32e85e68327070c0c94191838606420c6c1c30319063e0e1818e8c83196432046438cb2190a31fc6590c7d037e0e380de8bcb19742f246258cb61892072c1c701c903860e380e08b2b197c2ca414f838a053a0a5c1c5029505360e2814c8c4f196c31346298cb618a22c8c65f0b211b3638e86cc8e1f1dc43b146d58ee21b5233ac70f0ce91bf638786fc8d671c3c35946c18eca1b02358c7650d611a463b286908d171d9434547478f121d1a39fc7890e7d1d6e3cd875a8e571e6c39547618f6a1d82385c7b50e151afe3bd86be8d1f1e3434746878f4e1a1a294c7730a511da63b685288ecf1dac29447198ed214a238bc7670a510e2638c83888cc31c5c1c4400d8cc2003233ac67500191996332800c94630e6472e41a9838206a20d5c1c10355038e0e380e2835b07040d6462b866218aa4e1c1c713851e6632f879887730e641dc4405873a1012238c39f08e111be1cf846e945f197c72743b787320eda1e8c39b07a10f3e1cd83ce88e70e7c2394475873e11d2204c39d081107de0e581f688070e742014407873a101a0fcc1cb03f107860e481e083bf07240ef41e58392079240ac39910291c561a38ef68dcf081c1c487150f361b9a38dc3890a5239e438d47118e220e22510c3890e3a1c6a50fc1af01a52876224803a93bb06bc342400b80e62772004c49509aa002c003800914370ff450ccebd08d5002e24a84d51432002c74a4a19892a135473142558486353a128c251071e095250ac39905590a5e01982969427041c2334a118b4e14da507c02d1cc51ce63038ebb0e7119b6336800c940f036c05f4a0389b211a2500c4d908d527fe75581f28d371d9434d49fd89b23952334c669001927ce3a387890eb91e3e3bd878e8f571dec3d549f180663a8c72947798f1a1de24f7ce6f07f927b626b8e9093d701ac4f4c4db07f9279e0f98671801a19c437049d9806627624f2c63b0f1a1de42bc45238c0e148c23549e3835e051a4f0c3cb0e43003439087a70cc907b63d381ec93bf18ec2bc49dd835e035a4edc7330af21dde3d3877693b33a7c0f949d7891a0f2a4e3c2a903e51ae64e386b88dc7197c37147bf869618d2367c1ab0d9e1efc34e86c301c20e040c945938cbe164a319c5b90c65275619b862893a315142a38058883b0e8c20e49cf838202e44d4c529135206b21edc4c507460f6a4e6c4c3023e052a0cac1c3066601fc0ca462b8cb613fc2d8862a939716841cf848708e51a8e17884cd0a521a8c0a54297852e07c24e4c3df0d4f1a9c4e3c71d0e5d27163c586a58ee21a924e1c26b01c126fe0e48012937b071417884cd029626cc2f447558f761b2e3b886ca8daf167429b4681873614da33dc6810dad))) (q (q (ReplayFast.packedGroup 6 0x42fa749ce9308cd42fe03386749f571ca43a88faaa17b0ae414b4eaf892e3abc52050bb892a0f2285cc027216f0f641e350b58e921aec754815f02691ebe37e87aea16300c4858506f89ae01ac83750b384e20e5a858c4971d263faa857c3730375290624b8a40a15b12541e550ab80d62ef2854c4ad07a1429e0388421086e1012852c27904fe0292851c4ed08110d061a08232a1430a9c1a18112a13f06240b5509d8202426e24b80311d2941260189048a1330ce415346238c46181284bce7d08cd42561f980589493077452481f6a1270fa402b4bc782be2ef25e1c3730b192f065e18bc708562f02848c0a3068e0292847c373037d42361ba8654a11718dc762861aa11318e42ee508789ae0fea7f5c1011fd542162218fdf08093eae72a8fab07953e3614a8f8c9e3b01ac78e5083852a3cd2811c3cb1f5611aa7e3c4e120463f1a840c3eb07a141fe7548132a0fb135c0358e70a0f712c41e85079852a2fc283bc28b0c0e0aa431c85e0a0eb125c839c30d09b21aea743c30d09b23a1a838c273049941be298846885b701a416d47a9838a1ea201bc021006d0af60e382bc934f07144d35039838e40e2801c06920053f160178fc49f9b00c47e6474183821d027bfc5051efd1d36286874ca0a70d448294ff7838e3fda7edc06b1fb528060828a0084170c94105506d9fc210125a6c06916991a8e32e86a28e270714389506b889a3f824e6c5a113994176135905ca0a3097c8285037806240da800c2f5200140760e4901c811b005404650698aaa3b9a0c7c505031d3eee19a8fbaa09f133482750078a0e401a7fac4cd1fe93f1e2ac8fc68db7168c36d4fc98b463f22833c03303dd1d9628387648e3b0db438e503186de40c2832c3770ca5418e1bb81be9fcb0dac7f250618862090c4ec505f871e0e54169505d81c22714826505b893e0f2282cc2d103b9415e26485e6a0ab09b4126459384be164a829c32505be1982828c5710b25413e17885e6857b09ac15e501b80d6135c81546098c12062a3d2c5a50f49111e223901aa09b09ac2c8504b8c761742824c0ff0ce53e567ca80e4a08f17ac2a650458bd6153a50cca1907f5269e17884cd134d410e7cc8388a0831c643008190a07f18dc30e4f6f9ede190a7d3c51b1f4d40f63cb85e8a0770e2435b814aa0730bb401e82672016053a74ec7670eb612924f4c67d0cc11ea608e82e31d3a06b239cc06b061a136c4f4863b0e710f1621587011df60f5420587a9078940de0e281c1092e04ba7a1c1c303823d0a81ac6bd02d140ce0b9819ca06304f40dd502f897e1444294502d80ce040c33a502b820e19e2814c0330ce928de1688fdc817f01ac51b403780d210bc1fe90210e6600dc74d80be8d2b10bc1218694a04f0f44227803a9447001400081a10259162e229845f0b15280650084d9144540962039023889a1022810c021085e27ba80fc73b07f9407611a8894a037155c204501987c6154280bc05f0025405624c8522a027126435d501183fa154a807c5eb0b7940360c881a913421b0a805c6b51371402628d83630355401e19b8626a00b064c7ca80e08d43199c3504f219e420a2a11cc3eb079d08d611a83930471400e016842d13c1400617981e29fff016c22e80549ffb09ac2c94ffb86e615fc32b475785e213340a6875701c53fe6056835f03593fde27e87669feb0bc42f24a03820a280a116c22d045e0e5a7f9c3710bb2195a319c3450c653fc603a844508093fbe01d85890b1615547da4fed8aae111c2024feb892e119a7f4c45d0aa137de1078f2903c63dec6f8c1f906da0bcc79e4bf997f237be6f8842f086237ba6f8cdf7085a37c27f3c37703792fee2d68c7097f32ffc5fc842b17f53f9630b86529edb0dd47b64fe386e2194a7f0c44f07713f7e22a83ce9dff135477f421b8436078a7eec24903b91a4e16086929fb7125451b4fd989c21e327ebc42f07f93f561b7813d037d1a561fe869501853f4e13a833b072d3f4610885529f9f1d442334fcd826a0f2c7e5c6b30e513f2632385da9f8f13842034fc5856e03fc33881f09f87175c78b4fb78ac23eda7e0c46d096d3efe2aa82ac9f7b12bc2d2847084170d4416f820a9f77141c043856703261d543144fb985d616b42f24fb784ca16420c7c081031d3ed61b885d90ca53ece1a486349f63066c0884faf896200ea190c3750b090c7e18f838b06413eb601683c69f57133c21384089edf3dbc2c94fa983fa078a3a0c51b06c61d027d3c3630c853e9676986429f4713940c14fa188da13aa7cfc52f0a6618640bf861a9f3b039c02b4f9b8f763e6636581909f2f064c4e18f958cfa1b227c9c2f1099a179c7c8c5930f0e1e727c7c593138a038a7c6c0ff056e0a1a50fc073143d3e2e25684748d4f1a9c1ee4f8989ae11a27c3c197022d148e31d85229f0b01c421184049f070f547c0c42d005a397c36c4a3980d628e223ec337010211f27bfc1c30666021c23e4f7d835219ec2944f7b841e07827bcc46d09d13a1e0838e869e6707f47994f778342030a7bac243005607ba7b9c8bf0ada22e27b8c7030e311e663cc89c513850236030808c939f01844e744018802004a7b7c7870f893db62c186569ed706741a181149ed30cf40ce4f67819e3d8a7b2c347046d3d8e1b981bc9ec3169c27284729ebf1c841e34f5d87aa) (ReplayFast.packedGroup 6 0x43aa8d2c2b70062125c083866d2056469479051bb851a052408a516f9be22a728b6c499057641cc08391311a5e46bc5fa513b896e420287cc107227534be1ce81cb0ab20ab267ac21503f12db61cd815502362db42cf85590f3614dc7f881b921f22f225b6ccf51a5e2db2049c019003e00740498d06a23f297c24c82bb20e6356252fc499020e00bc8b7916d0df63d2452f81651d521d2472a501382360b646ab802f202636fc78e873b1cd23742809c2b70736055408d90131bbe15641568ff103722fcc87cc1a1109d404e08382b709b20c3483990fd091a46ac5f94e3b9ade00bc7188f1d0e7639a471d409383922c0c5bf83eb043e3be40f0809300b1297e083802f1dd2057c8b64401873608e41f5840114bd33ce0838499057644c42ac8ff117e12f8e580911f17e12d8e08384d9061a43e450190130ea21bf414582b717c633cc5b58b6315e12e966a48ba51a5f07240388ef8947b046c51e8d2e9eab17ac0358107004628d480d906f0df6123423b85df1eaa449a8dccd291bee2c52575d08915d546de694919d162946d62f585a3020e406c837848d08ee26ec2ef91270c920bcc16947af8c0611dc3d74d718b3a135c0358107236a11dc893828d221e35c43d7c30d0f5d443e017910ea36b041c301906f005e35c28d9c5eb07ce3f42844c23907d644e27e4c5eb1f911886007908504a207246818ce717960684121884a8c0717ac2ce830d09b2041c5018e870e961d4414684dd0dfa403c14586210552422430150f9861a1364083806721f146c611c83eb042a45e23d7c59d224e34b4146862105121ebc30251af839646b61ce89b0a357111401d5167a2ce3d728d4c5411b2546660a48142a0ff1c9439486f90cee3cd48cc8e8a9d1f00cc2338e8f07913d760198e5b1cb20f1c7ae9066829f053c83f50ff8ab243fa861c5592185469e23b9156a1bf4644018849721be3bba8d2cea502c604d2874c03121d13aee0188497057645b485a816502c23aec7a450b58062125c85a8e54a347008c8b651a1a342455c67d51a19dce36ca84bc495212e119c3a487511cb21bf48cc8f34a33f1dd4189519d843e3cfa8cdc2b7050e0a2c8ccc28d0506078c0fe8e80a12f125484b8e8aa32f07040e2812ca1371354215909aa32b1c9c3a78a4107523faa899c6b30cee44ca8c9c1fd0aa146461d983ad21ad437e1d490de87571c9c3a78a4107563faa874c06b0a6243a28c7c5570dad463624a8522a01f1674807518b934206b28c4c53b1b5934b62ce85eb0b7528f66968a3d057641ca809c2bb2025461e24c9130a30b135c6e0518389b2135c719518189b238ca8bfc6e11ee945be017916f0ce52e1603480611709380629d853f1c0145f626b8e66a2f714ec6c7517988a601628bbc48d0cf13a367468466a2eb1ebc3034f5d83fa3d728b7c49922dd45ce17a82d4a2e30ddc32b516f8d621d3c774816108d545b624c82bb0cda40ac75286f9026a058c7a4516b8a7e3522093c127140145a629d8d00a2cf163c2bb51658056019c8b1c6711cf5458672c8e7aa2bf06841218a24a2bb2fd43cd8bf0a2b70ae473d51598a7637428abc499142644de15b9136a2ab14ec6a94a35803228d28a9c54319fd454629d8dc29dfb135c77e9086a29f14ec6e7514d8a56373c68082a522411c4e266871297bf00bc0148bde9e4300bc15b8f20a2970c346e951498516049c0b651478d7a05aa8a2cb89094d322e29d8c8aa28714fc63051418a763172810c4d500d240826bcc4d71af12d062078b40a27f09dc1a0513d8dc207c2653c2bb194d44ce77291331dd104a6094816ca263019c01481a1226219b2386c4df0e1a0c4a89dc4d9061a43f60338029034243f4336513988a2411a89bc7490ea2396437e8f2d226b3ccc79a5133816619d2898cea50269444e2589112a25f1674893512d8cc606b4895c67b0f9144a62ac8ee6a24f17ac2df51258bd6176a891c4db07f544862f581e51f6616f288fc445047137c6794821103c637c40f0511d858607c288dc36b0cad3fbe22482491fde3f72853c559214d4466010902ca10b155c8424ca7986e0adc65345cf8b9e16fa88bc30d1a1128462ac8a1093cf00bc15b89e6a22b0dd42c18654a2273f9c2f05111805640b2887c2b71495443612180c2a21703cc1cb472d8bce1cb41ee419b83360e5a881d10319b544260358dbca20f01ac6dc51058ce23dd2865d0cb0515440e0358cb4a203135c3a8873b0ee6123401d84271ccd43fe2738406a1fb1afc0b650fb86da093287cc1a11dc53fc67f884451fbd43de15b8e7aa1eb0c346da50f38bbe0dc432a50f18576412a877c227139d39a603584d71cd1421e0359086a03f01ac21690bf203d43b61b481ba941f10b4507473d87be1cac39e50eb9d760a2a874c4970ee5439e10a8a32a1cb18dc30d50e38342030c05e823d01c90f0e1e18772a1c3199c82750df80621c845204e5f9cbe0fe27c4c47b1f11437639d86d8a18b068486249d7884e275a5ddc061177515e62bc85e0a1b711ec7f550d988f6435e5208e8f1fd543565a7801d19f1434e0308674a1a3018433950cf932a07c2866ce9b0179432e0b686c10df53ade0168eb7078d43261548fdca18f127c15d8fcca18b127c09a50c389ce1022860c02d00ce19ca2bcc6390af13aee75d86f494030c3450050bf805a)) (q (ReplayFast.packedGroup 6 0x121c2d08471225e12e26b1c1e503c20a340fe90ce8d570a1c355812c99a306740884ccf892a42f2654c3ed0aa1326664c8ca909ae136470c4ca99c3a136c70a4c9999a2333c26a8ccc863b0c7464c8c9709aa325218ec31d09b613646984b679aea358c20c8b66994b360465284db1aed328e6548d7f1946136c6b94ca99952136426a8ca0995335e46544f5587fe13ba794c7330eee277a77ec32505ce1c42771c36d04e60e5a108c21103c53af61f5821f16b53aee5d287009d0f113c73ac4510a993906494901d1c7715844924e3380ca103c1fd4d8588ae11542a64d718aa635b62a6827d1e0135a61b782d49a9f14f46a94cf38396354c0e581c90a7a339a676c5b70aa52f8e3b98ebd210d2e9622a8efa96db0bec17f855296c7231446483c111992c96113889295d7108c1dc4a5f9b42090c6a64a3f9172222c2b088bc947b072c009478f89b243f2287c06122c50a6e1218d90829f1a5c5034133812604cc0a7852f003e00741ce87b305362d3a23cc53b1575053e0a78133003a024c0e4839d0f660a6a221c53b15f90a6e0e4839d0f462d220a7c1332322053a106c23915b1053e099801f053604cc7f88093003a007c00c81e7041a0e740a78012841b01c403b8b448267040410d8133232a1b8437d919a826704cc29f821b041a15642ab81c9020200bc24c853b1b9a374c8788793235a44cc5f6420d843615640e6853b229a3742099c09302660834657807704360e744df420d8a7e086c080853b041a110c02f8fc51e66443a221c4990886040420484cf226e11aa106c39d0392373c36b8dd08267086c049839d026632bc03b89be82673fc410d82b70126040401783f5073a14fc29d8dcd026639ec12186e10dbe39dc358874f0df21e3c14383251b9e083424c90f108f108361068dd08267072415b810117e21b5c8ae8bf30c7612642e88793234e04ca23cc1010a1e11e4233470d80c22d3a287c101026a11ac1aa850f0e19285e1ec8201052d284639487512045283e0828ee28f530d6c3d449b78a3226da4d8c1051df91ebe0348a0e8e8304147c442bd8cbe0af234ac0690d291ba632c87408dcb072c36b46b3873a2842310d1072205180e2ac8fc6888b072c7a3440180d242aa1ebc07721fd081603b90c284070814101849c87670bf4153414f856e00bc0838c9115b22f2c8409085091a09440a78d030dc2090c3a78e77115211ac1838fd5099e061a099c2b7005e1acc37e813323760a1a1d6c47702290eae1cd8e5c85af14ec56f429b8a7634a211bc39d225108360e486d6841309d41a4823682cb0cec18c414f979643dc681412789b241cc093902a8127041c2a1853b0a7e024c10484970062053c8ca90df2322406c37d8ebb1aea390401884972036041c884859d0bd634cc7e883d521ae3abc23b81651ce9082629d80930412041c1d983b11dfa36e2104c0930a76046c231820d041244ec883829b05ae008c57e429b820e39048d18b1884130824049853b0a8638b416b8023237108361048309053646cc844820c85370c242ce8209012614ec2a18e2d1eaa46e2104c3090a76082414d901314be354a16bc10720de0ebc83e429b8412024c29d8e3b14be35a2104c309012614ec1048db90536167429d811b236a3d540178aea85370a6c2f5859d0126150c6e08f551a122c1410f83eb0aa50a6e08383aa841b1674049853b0a862b7c7aa8d3284130c24049853b023608246d491b5005e35a2104c1071ae2460c3d78e328127041c14d80930412437c8c880671d7646bc5f942098126072c1ce85430412083400e8019002601c48b7420d81260a6c1068d2f235e45b45f990f91bbd0836049829b0a7e150c08d8d0504223ca40fc836d041a0b5a14dc53b020e024c14d90df00ce46bc5f643098a7e453a049c53b0126053c6a94093841214fc29d854302360a6c16c8309003a00641d98b2115be46dc0498b630576455c5b6430985360e7429f8543075a0f5c809911f0ab20c2415643d79b66297c6a743ad9bb636c4679911e853708241ce853f0a76150c14d801907662c843018adf039244a4592429b873a14ec2a18107053634040e491291ba60eae26c87ae8613055408d852f1fe206e4310429b873a14fc2a18d05039244a46ee90f913622fc2104c53f0a86046c2318209053637dc89d8a3d1a5e34aa14dc5430a760eac104853f0612072410f81e3051a0a6c00e83b3075a0ec474382a502360b641ce8ddd0ab20f5c5d282bb08010f5e8d08d6c85370a3401a8107221e0a946ed8db119e60a6a184c20902360b642a18309075a0ec467d83eb01260aec46d84008613041c2a1853f1a0a082418482392026111415d8a5f230e2f22184cdb314be33b2104c53b0a8608246fb8d008413150c29d83ab073a14fc10483b30436072410f81e322520a3474383091bb9086e2a191688413046c104848d210236c42ce85eb0bbe176c1b882d305e6086c69443ab873a017c4df8d00841300d41ce81070412072410f81e322520a34887829b061317ac822845b0aa50a6e6d88d8521f22f8a104cd050b3a17ac6778107005e443c51f8eee829f42d400c801f0062125c08382b707561b8437d8e531d020a2c143825b06120b9c10486e90dca1adc50b829b21b643643a483d7029d39d673a9126a16b00c424b8107056e469485a816502c2) (q (ReplayFast.packedGroup 6 0xe743d144df87ee13dc38c876109bd081e10385e687bb0f041ee4387878210d21bfc38706fe147c2b68f6e840f081c37587a08d5b072c16946ab9012202c009458b868e08c21f2c27504610b261b690b2853f16842e0421390aa215c009419b908e2124009417b90a2214c009409d813a0672098cf2f0f6d03b632a85da818b04c45398151018a03b423b8115054a29ec1f2811987de3982079c02b12fa44f2076c0f314f603140988a7302a21fdc1548a8102322a2c0768a97020e0a3414386fb0e9e1aac50940f3818a0a9408c8a8b1502041c80081c901da2a5c4cf81e514fe0b5484b836d06de0dc4543839b002629fc07980ed026229cc0e281c102a235fc356898d14de162c1218a9081e703140988a73038a070c0e3817b05920b340a880f300aa2594109819a82f704c4539815101da1ab406287cd06de0b5414f82f5022a078c244817a8f9b07140e181c10ff21fec77889788d5b07140e381c112ce0154107c36f22e503b6062813114e6046454581c5038e0aa416882cb059e2a0453f810702a21ab453d80ed12d629bc01580f312de1f3424489fa81e703cc10782a3072d1f360e281c70f961f3400982b300be01c453b8e19151125ae0a881c5038e039c03687cb0f9a004a076ca7f02a21ab453d81c50386071c534801b12d60a341518287072e1bec4be8a6f01da25bc087896492fb00ac868496b82a21ab453d87f7822a12241f246ad854a3ab40f18111045a11be13a8f64818b2a4c08c8a8b018a11dc23d8edd15090f962a18a84842f40d43a541df8a822a4a062ca93026229cc0a880c5051a045408881df02823f0c35689f883bf04c45398a9315020544062828d02220a5453d900106de077c02a821707c9077e08881df07cb0e5c1a381e483bf09dc13d81de841f3ec488540c5826229cc1548a8102322a2c0838151041e29fc14386fb0e9e284c234848d018a11bc54b40c582820aa45408107050e1bd472c8e9b038a070c0e381c107ca1fdc4b287f50026031402f8a6f005639ec05d80bd152208ec213803b150e10b454480770aae3f9c2c643e5899e0aa45408107050e1be41f2896b13ba065c0b78a6f14d200ac030866d003a006c542898314f525ae2678a7709ae13645448a990ab2168c30e86ad869618da1f2c171067a3b12107c13114e6046454582a905920b441668a9715022a4c0a8820f07ca1aae246846f892a420454343e5820e0f94509420f88ee04540898343054e0e5c1078f7b04ee01521f2c7510dfa0a1c14a817d9be229ea0bdca8502d3150c53d413182322a2c08082a902d2017c0bd8a8502fa2a1c02f8011001e07140e181c70382420411c848d084e04c4356868f0d2e0f9405e8a6f1cba01d45348a89003a103c04543e5805e46c453f417d820200c481b8ea90e92436c549817d14f6007c332417d854a05f20bdc10102f62a1c0189037092e3a943928f1b020240dc7548749187e3faa0bdc101038a07041f2817b02623aa43a48ece82f712341e8416982322a2c08081c5055205a40e58a3d1df20e741cc8a87151237dc5428031206e125c53d801f1d4a2d1c39280691cae29bc8738a9082ef3fac5208c93150905a615481191516040453f802f232e3aa437a8169051a0a1c540416982322a2c08082a902fa059e546853d14f504660e281c105520e7c540811902ce05ec53980ff08de29ec14a8a930b42121c4e5811708e2123409886ad0d7a05a451e82d9095635ca0b4c4cf0386070402f817702d229da237c2a9150204640bd8a7301fe05f60f181fd041e29fc01791971d4a1b7c796417b8232054408a8485090e2a140bac53f1525059e08c8a81073e07140e0816701fe040c5398a7702a22014088897d131d059e1548a8102320e7c0e281c303820a1c37d86c102f62a640be8a7302ea1aac53b800702cd05f60e281c3038205444028111131e004c02f816f14ee059e186816682f70aa45408119073e07140e381c10b4e05ec5398151100a04444c7896b00260314048813d02de3f6403c417b850e1bec36086f51d5207140e181c102ea1aac0988a77000e12340b484cf08e904661468a81073e07140e181c1055211bc5b08119021e1fd44bc817514e6004c09e817b02fa3d2c4bf8985153218cc2fd898682330aa4540846f16c20bcc1468f6102262a641a1811914e605d607f89f68233044c7b081c503823ef408c81cb1ad21fe208cc197073e07140e0801302ea05bc08c8993133a272c2fd8631134527de0e281c113ed2d8614681c50382054453980ff13ef1aac017802919e63d14537446f851a2a041cf81c3038e07041548a7702062d84086810908de133c4fb816900c6019c70e8a6914de039c3e749f78d7a1bdc143446f94ee2a040e181c108e611bc2d39031063e2a6418689f696c32a0453b8103051a0e7c0e281c303820aa45b087f512f2387481882870df61b040b38169061a133c3c68a9896c32a041cf810f06863b145b0819d1e8640c423883850a661eca7a1c1c5038e07043fc8f4296c329dc0e281c108e611bc2d3903116c22a627a1c9671de3024400949fb803e2a124fcc1c303823bc408589f513f616b44fc4ef1838a0704778898e9c3b018c0338a691cba29ba4d7c2f7135d386608284d71e8538561af81aa9aff01cc0888d79868e3342341c2f30d0535d608286729ae7) (ReplayFast.packedGroup 6 0x11743ec46e7882217c40e581c9071a2b5c81c85ef0cae31140f486e6a0730c1481c82ff022a17c4007830305f20c141c685ef1616165c59386531e0e32a44e0845d0916034c7a587b6a07340e481f86e783960e541c686e7117e2c2c127503f85fe0c1408a85f10a6614bc17c8391071a174c32b86531e2a2c9c25c84b3138204fc0d7846d063240fa8e0c8eb0f321f7281cc1c9039617c456b8411071a08ec0f48c450ba62c9c32b4c4585f21b9c4784b278a5e2bbe2cb858895af2b9c577829515ad1b9e32c85f1039210440e582f9060a0b741ca838d1616093c5708b271162237c409835904b607a40e28ae715de0a4c3734b278cb210442f882f9060a0e442b9856d100622a445c835d08be15143ec88ad0c6e132c45e833120712c2e29785970b0910462f881cb03920c0c17f82f9060a0e541c68871188a17bc8d9887b08223ffc127865710da22242b98ae195c22c9c58551b38606461e227905388a21542593c295164d01563ea805510f61ff4439800f027e2114069811d015e2aba622c5ef06060c143fe91c110f60bfc43882f910e617c40e58395071a1044127865710da22242b98c450aa221dc22f91b2988b21b443d81cb001e14bc22e845507ce1f5406a840501622fe45f082b91851104620887fd038a21cc2978391071a15ac78a85970b1212e44418f07138204fc32f845d035e1f5418c826b1ffa21d43c39052882321ec3fe81c510e614bc0e4838d028a21fc8c38511098631142e688890cae15ac2cb858911063c1c4e0865f08ba115405587d510f209ac7fe87810f1617b4352876f0866104407051c398d212546354c4598e6311414a8c8ea383114c22791bf8faa46f601f887695e30aec15b8af09fcb1f743f987eb05063f943ef51bb921a11743f251b9808220328dbc40b001e072411281cf0106159c0528b56a00322548008928a36b23a4467828311f946ce01f87d4a34f0c3458251a590f621dc1e0887ea34700f402187e0a343055c618519590da073c445519190e6010c46d518790e6048443f5185912e0f0444d5183a306239408e885ea307047c090884e98a320c441c83c11069313619481572019312e6258c51092a31328c0c7fd03d2200a8a6c1cb05ea45328b9c1cb22e544ae0d4912b0c8145be32f82690e2145b628a851b129d16be2d782eb0bc945761b28f589dbf003c18f83671dbd44fe8388584a27b0724683913d07da0724683913f1b4a398489d5157839614bc0a08f5b028e16348a7c2f7229b0dc416a513f8392150c683513d8a86369289dc5411bb544de137824ca26710f41e74f5b839605047ad8146930f080400b8986a25300fc01e88c50a9621c234fc50301c218a4381869ea24f14d400780a30216065c1c2511f801e14bc2108405221f114c051510b801e23f40ac817aa21309d47805103926a0f0448b47f78fee06f287fc9070ae622aa87ed06506ee12bc0dd50f98a7e342a878c57d0ca943ae11384132039439e2a18d86a1bf361c6d3830d19590cee0e48275067543660e4833b867608c23a9c301001e029c0518275009e3c02098c2eb0ea616b409850d7869209e60e482790465434600781c906763ec405182770465433e1fb8432a187072c136824ea17b43ec45b50b5820e0a227f8cff11a0142ce7e88c90a15746146e550899962135465947558eaa401a6facde5081e37d2842c3c107b540de5b8840d16e940d60e48fd11689408e7a98d00a027021c5bc5001839223d449585f91ba62e041138d089fe314ec67c4fed83923cba7a1cf4312453fae48289030b5623e27e8cb49044e32d27e3c07f010222527d8c1c9046911fe2848465097a11fc3b3450b8a16137a4bfc1cb12fd3e2600781c9014644fc0534f839a0a14fc67c4f7b8a862dc27b7cb791ecb36e42078d9e9a3f347c2078d329ea7150c6cf4f438bf6374a797cb8f0a862d5a794c8410ace20ca129c36904a5179e17785e69e3709ac0714d79890a3aea04bc1510222025c6bc40118022003c3ac4eab80563b940d08eaa9de306bc0a04edf83060cf418d4ea7805e07cc75381349d9f10bc79483fc9caf05440a04e379c7e0a546994e2b956a01b45504e1d87da0ee270cc3e31d8137de27784749aff120c75d4d7387d6016266bccdb0a7a325266ac5431b3930fe3b688a097bb200c3b688ba97b7150c65648e191be2384009499b820e0444089828d08ee266a5b0c5591fe12d1e77d870108163e0a520ce9f20cd242e227845b0cdd2426484890b0a6d28f61f089fb883e0ee24fcc4d51431111e03a84468e4301a4216802d0e423eb2372c3990dc925be4b7804493ef19cc37d8f48934712ac7a5499f873241a24cec42b13d5264e24b8678931f01d47f6414f829e19a2045cf5301151dee032877a931b25bc02444f1840213c40f84987806619c48334985885e45f24c1c42b1cbd25fe2c0824e92f3060c18c457b8bba15ec2a6496f8d0e19924b5c2230aa11e3e080878e90af03fc887485383c63f4c0f24849899e272a405c07501ad1fee5ee8be108562f6a0edc1db0b811fde1b7814503711f361a286308f7b145c32c826b0ada3b7a3dbc14503751e8e2ef86528f43183c832429985be0a0c14c47618a2617e432087bd0c4d1a9e26480410d4e038a375c6eb19a6460471546eb8dd638dc26d8cd48dd7135c26a8cd68a3f))))) (q (q (q (ReplayFast.packedGroup 6 0x69c53b412d838e07040109017017903062138a65038a071c0e081fd03ee08ec21f8a6f0042011c34980c08117022c539816914fe07e40968495152e0b440ba83c98b3a1bb20b4c09b14ca022c539853f152605a40128019038a071c0e48f3f03fa0114343866500be0f24543839b137d0f2602f81c5003200940e3804505821c7c34586e120ce42dc11d80b7084e29bc0058a77002601ac1ce8a8883f3026c246812d150e07e4532839b004a00640e281c70a8614fc53d8a931e7e26fc0fe805f12dd07e653f85430a7e29ec1088a92825b026c5328019038a071c01383d9008e0b041e4409b811629cc0a8809b08ee11ec08a8a93054a05a204dc08b14e603144c88151091a026c54384670e92396c2a18a7b043e016c1ea8e7903f229fa073c49508cd026e0b4808b1d7a29ca045c54314f60724045801d14d2026c543839b05661f4204dc08b00322994000854314f604040e281c1092e04bc754874921b64674549408b8a8629ec080808b14ca008c0738a870736026c332805f137d026e01181c5038e07043438ea9008a04b40fe82a903f22a0415b8a7e8117150c53d81c902022a34544809b0d522a1c1cd808b0fa329dc0498a808d5304040e281c10062125c3328ea9025d039e0118101038a071c0e0849707b204bc02382c10d51026e0e181c700be01a4035806514de29dc53480e7032e02843e887cf0136028a045c1c3038e0acc0d38a6914de103c014808a951b03145468cf514fd2a360998a808d2314ec5464089838a071c393868b0d223eb4216843115122a442ab8089150a00641ec80468113070c0e381e11f0a08945348061002a02227d6c1c7038202f47d690b700d201841ea8a8515122bac534523b8b3a48e65498539151948de2aa866f0b1a09cc87d4b218a7614fc59042d78032007c16b52358bd6122a919c01f2466006416b52338a7e48cc108c2a5042148ce00c853b164148c615284870b4216fc1828114955714fc55540e980da03a23acc5a7073e1d62917c4d909b636da5a6c4131699391e29f8e46a45b370c915c5391b8d276e4ed8fd6a4231c9c73582da842b08549084fd780d23f5a914c26d04654336030802101b643343325227833e12340a352258956409a911c3250506082c3858310a44309841968388a43f0b8c090814aa43b05640c8521b84c6141c0ca468386721a0a23ec65b08f948668358238a42f0f8c255906b0799485629f8d9ea42711dc20589b0a4230fc440a845900b1483e1c58393049948362168fac8f670e743d94e199c323b42905c26f04460e34126520985e60b54903c38b054d481613d80faa40705bc09c8112a403010c16585dea3ff03347b14a178572285a8fec3f300ad42868508114968310345a051fb8306472c0c251f987260e541534f81881a3e028fbcf6b02250f2638f83c8a3eb03bc06951f386ee06ea8ebc51323ad46e628991b8a3e304dc0df51ef84fa0bd41cb51ed8c621f347cac34b022d06560ca807f1f2947ae32385550b0d3d5e32d83551ead44b628d80b90ae644b23a1c30104450be682880b906be0be221ac57120a21d0c21a41938a0e0cdc0c951e980de01b40de51e786b614640d6500986ea194a4d2d009134a3ff2672c53d19c9479615c8a4aa3c70d947e951e18916045a4e2cffd138a3c6a8efc5a1090e11c28eec6590ade1ffa8edc1c30a0e3dc43b2409d8696027201cc081007147661aa81aaa3af171c32051d58b6617ca8c8c3912321474e056825d01c5053608e82e3029916be26385aea39f070405791cea3a311942848e9ca39f14644d451cd82ae14547bf4305860a054a1edcff70e560f6a8e5c369037d472609b81baa00b0df41bd9004a38f0c142f951b98b9a19021c3c511070d46ce2e985f2971f33ec6d6822716e50ede205856707460edc5c7519187260d141a481e5044546061218bf4a2d70ce41b38396a253041c37c8e850f560a2423485b10c0943e6083810519853f9608381051991108e2ab842320d93e3e08286789777018c5dd4f0b8032007454e4d5f8b9a22d2021d1b3008534568d191b90f952b5e56b8f0b159d311645889330ade24e25b3cbf9050643fa586c52f001e102449891b517f12b5e0e58af105862c322f8c8df03d222c22f7d181100d1046192833112090c0e2bf824e85f326940d6404388220bfc18282f90bde201489480430fb6117446242f9860617c417c86e788be154217cc30505fe0c0c7ff86e70be20be4460841103960e541c68ad7238a093a2f8c30505fe0c0c7ff86e705f22304208845d08b61f6c46882670be22b5e3ed88c90396003c45380d503d202c455945f183960e541c689c1049e02ac2b58f8e8bdf10442f8800f0a5e0c0c17c830507220e346228ad7232227048e383d508ba115422d80d30b0a17bc1f68b670402072468a82b922d6348a68ad0f91a292d9e0e581c916ce0a0c0ea8ce896cf14bc007840503962d9c01e91bb0fbe1f8c7f2831902fe357c1fb87ea96cf14bc00784050396204c3558811063205fc0b88b6710313f9631c852f001e10140e591bb0fbe1f8c7f2831902e22d9e1fb80a316cd471e56b8303238b165c2a85191964e2b5a81fc803007a1f6256bc305060610441ca838d0396093c17c8c4515ae33ca81cc0b10ff531164039191007a11743ee4ad7a30207a4021803d115a) (ReplayFast.packedGroup 6 0x7241c991f915130c640bc8116950f166c542c00f0a5e290c228840509d516661ea852f0a66186c2f083650b3229fe2cb8a7e9503131425f893a94ff072c8f5866f088209322ccc5990aa209bc8f54a7b82ca05e48684a77925624a41b18fa70f821f1c38186d5200e06a4419815514e70cf418c4a6f8a0614144204a6990b224ac43c88c7112a07048b6836305ce09842784a05923e2164502892a94cb442c0ad815710c110561d1893b0fce217449f8945097e071c28a82cb0d221f1420a87872099298e4948895243620ca52dc65f0cba256252cc37506ce186a528c36902fe06f2527c35906ba296221ac3c1086929361b282d4941b0d9c79e4a0b86ee035a504cab315da10c45744a05898a1ba24b6c19f091a460c095880692d3210c414868710691c660e384bf0e31259e24c82c311c90ed61da896d12ce02e44b4459584ca16524d9d04f099a26cc0a543cd89560f3202ec3f11dba262410f805c940345d47a4460b8baa3f8a304c60b0c1127d62d2847480bb043402e49e3854a045a0fac26f06da07d412749bf832e3b32201c4e300ee10dc2014975857207c23bcc4311eea090c36e87790aed25ce0a8805692e3034c85780d492df125474a4965802e29323ffc227082602323e8c7c30eb6129a20dc4fd08351d5639f8a51064e296a39fc33506620cac527471f878202bc60946918a261a42384c7090e3e13fc2808a0a8e3f1c24504850714c51c2627e85030a0a283220dc3a308351aa60648f628d33071c3b746938b66122a348c6590ffd0bfe1a282fe8d17235c464884d0d0e229a344d195039e211c45288970d0f0d7c8964055829246fc02a45b5908e3fe43eb44f18cb21c2220ec4fd098a1da439f841c8847090c5d543d38a8631ea1e4c65906ae3e9477e43c78cb2144c2e687fe85ff0bfc2da82a685970d8c320422d8eaa064a10bc44f080907e62218af483ef150458041df8ab206567c2844f15d505f60158ab482ef17ac823855304fa088a0b7c1012135059e018905a825f17741b58654825b065c08840c180ea180a05ec2630329027e29c8b008137150c57a4091889e1174069408f88761012045c48507750226085882c809b054409f404b80961a44542404b809635e4545404b838a0224539804b020207040608a87006204bc75487491d4a1c9402681768113013454280c1150e012c0448a7f150200cc5a58455009a2a1404781c90115023e0268a850732004c5408107011229fc02580c1150e070402f80bd14ee280404d8a991512156403a8a6f012210c42138a91025a29940478477013d04b60628151027e3f9c7b1858c817b017c0448a7f00960304543804d150a0e640d3851f14de2a242168090813f0304543808914fe012c0268a8514de027c0348061151229a474783d515d5027e0608a87011229fc025804d150a02442138431085a2a4454485571f0a29a400a90291f9d023e532804d150a027c0348061011d027e02580c1150e0134542812d01220054216808e812300cc0e381c1017a3ad41e54089950202440838cf5013e013454283990396004c02f8a65011204b60608a87004e013454281c5038e19943438f25008d024604f804d150a0e640e5801300be012c0608a87038e070415480c514ca2a040138107025a0a3408a8117027604dc4ba809114d2005479281ec825b041c0608a87004e0224525409f809a2a141cc81cb0026017c0608a8709122a4c6f88a7b013e0aa40628a651502009c00b8107052a292a04fc09f1be229ec0268a8509122a4c1cc81cb0026012c060846303860704096810b02de059c4fa416f838604e45028167852a2a02096c111028a04fc0b784b323fe416204fc04d150a07140e181c7021a043c4b2845d08b20ee2047ca691d122a22025c0c1150e123424b849514e62a5c02582d1011e29ec2a083c91525023e6f8804a8113005c0be404b809a2a140258089011729ec73081de81130304543849714e6123404480c513210226025804d150a1c041dc840b14fe2994044808b03ca043408781c50386071c22c8964811729940268a850772022c0608a87092e29cc24681c3038e11640478971078241ac4b9408f844a102c38a809f13c629a44e78a6e8113022c0268a85039203045438033092a2a5c24b8a730732070c0e382a9059e0b2c5408d63044a08b45348015139e023c537868f034e19a40318a76809703045438a7f0066071c1ea804b055203145328a8102ce04b4044810714f607f434c81e30df23c0a025c04d150a0fc4025407180e2108a044c0c1150e00cc0268a85038a071c0b38a7b0392022c09681fd03c60a3454082870dea1bec72d8687078e011c2138015011207da096c033038a071c0968e8082cf005c278404b94fe059c02541f794d228c4537416794ca080453d81fd1e7e48e2025c16701822a1c01983d5038a29940e3804b1502041c0608a87092a2a5c019923b091a03045438495152e1a1c53285e101822a1c24b8a73091a01345428399137e051c02f83770cca47a400a8a6882eb040424c8e8d1dd105a676083ce825b0f4c025409b80d6026a060c04d1c322a1204dc1050386070426b82170ee50136026808b820e2a02026c09b14ca00640e281c703f205a46798a7f01162a1c1cd83d100760f5421380c1009a1a2434b8735025a29bc8d58a8922fa)) (q (ReplayFast.packedGroup 6 0xa3c5e942c98396003c1648ee301a619bc128426190b621a412b81cb001e14bc0e4858d01ae212c1b085730c821f1433e878704c21f4c05880e317a609fe1008be084c309fc517886280a307244dd841505fe14cc2f085c5001e17d4309837f069e0e2c1c782cf06da035c028817b10be21a442d884d1096144c32085730f8a1e1c04e884504b6012c1e4409d8a8e414443140518a5e1634021916d00a23c0401a854b0a8e2a2404e82cb0f861f14395878704c222c42c9893284c31a1c45a88ad01bf12fc1ee409da2da253c49c88bf1236257405c843480a345b40e0852f0b1a072417f8261129e241c49c88d7111222fc19282e704b602e428e8efd14420e244d0872f0d4a47640d6815502ae047c4218821033a0c14085807b006a251406f87f300a2027448d9085125514760e481d514d909860e0865905963b4c28e868704c125a6147871084c3229c4368a9704d2098445c90d711151a1e05c857317dd147647b88c910f622c412d8efc86ff105430981c913760bfc02185330bc217140e585f50d5a046c28e837f038245b44cc8a930cb20d8c16587c71da61b540d680ab246e09444b4868b06960e5c12b8a970d0e23dc77e887a952f22ac77e886c9527171400781c9120e24e446b884311120d54192834b05ce2a4486b8ee3117e035c34480b917952a4649c81c1039619bc4ae916f134206b405580b904a222fa4ccc37f082a26ec02185330bc2003c2fa89991272210c1a5839723de09bc3378a89117e035c534c0b917dd26668b685330bc2010c356811b0b8a0d8c16587c70daa06b4055899912d21f461a585458bd618da1bfc1c91376105417f80430a6617842e2800f0bea05ec42f88691046216c42683570a260d2c32083971da60dfc42291ef04de09ec33780d71512212c3e980b117dd0dfe12b865906ae3bf40e3837f0fa609fc431451d8a6617844dd80430d5a050408d84150c26072417f85c5001e17d40c481c30a3a1f4432c8a910a2629a4549817b06ae19047698545022d2a4e2e281cb0bea0d8c16581570f8e23dc36a8687035a22ac055923704a11516086854b0a8a2134422886304d23bf2534c5f50b8a046c54885130a3a003c378817b06520d5c32087c10c020644282845510b11f462e284150c2614cc2f089bb00861ab408d85f50a3a1f4443445218a4240323e8c613120e055c1aa83290a6617844dd80430d5a046c4a7851508aa24ac282900c8a3b14744a78869120e24e448d851506aa055c1e084bf0352129c3ad86d08a3b147454887d111e629a442a4a9190be23ec534c1570de11f4600784bf14d205ec42d835707821f443204a69897e1bc416581570f8623dc3ad83c1094d10564dd80430a6617842e2852f0bea186c30c83650d5a046c20a844d14d21ba422a851d15262a4448c894d10ce24dc25f83c10fa20b2a549c823107214746288831059612fc3e846e982f229ca28ec51d0dd12a465348415089a17142fa850708aa2a44374c5130a2e1ba44884a91937614bc299861b0bc20d9402186ad0282105422684550a0e0cdc0e18a690cb2046c2e285f5150a1bc41b182cb0f821f1c38186d50c5206b40aa831902ca0e4c05581cb039243ec22b8a3f0aa21a1c0568223009e1f92542c85f10b6166442a4a698a5e14cc30c89bb0bc2010c30d83650d5a1054226811b0b8a253c4348963127214540e0865b150a0c6419e8a68950b196c226893902f229a622a88431236141c2ccc4bf0782451438b44158a6617844dd80430a5e186c1b286ad023618642e285f514f610541c9831902aa05e453485990de222944218fbb12c529a642c892b0de345b41b1912a882b10542b5852f1376010c299861b0c3217841b281cb0de21a0c1278a69150a2a2422783b90bd64782545c5630ace256a534c5330bc214bc30d8365082a15ac0e5824f0d0626ec02186f10c3229ec35685f509c229a2544cc451ee615cc2b8895c8dd324bc42d86e9127129a600780a70236010c2e285eb1cae3c04534845301ae03ea534d027001e15ac068844b0d162a245378a9114d22a2c2b9892f10b61ba625f86e8951722244528963236e1fca544c859125622bc343891c94d315ac00780d108961a2c0e48a9115162f2c502d07917c9105629789bb008614cc30d86190bc20d9453d86ad023617140e5800f0bea10545028a6909c2139418c902707260ce419e80a71af2395c7808a7f049e2a2400780d11522112c5458a8c952321b4453888b0fb246dc45e4a8b951602b4058885a951b308459a841918112a2e3e987f30d0e46ea544c0d908a611748dd885512361a1c4564a8783924262534ce1d14d129de3448d0294d314cc89289bb0a5e14cc30d85e106ca18642458a6906720cf408b4a69808607241538a88940b010c299852f0392242442c8895125245b419a8a770b52152c84c8a68882b14cc89284148b33211c4338fbb104510562cc83d507a20ee429789bb008614cc30d86190bc20d9453d86ad0282046c2e281cb001e07242fa84150916139472b810b021a0c6405383930646093c7808a690aa211443458ae11b420f6471c841916e510564dd85330bc2010c297861b06ca1ab40a0859907aa0ee430c85c50bea11c4543855103ea2a2c3788f010e12013c546841514092a360e48d210a82389220ac3a3082a25141b088b29517) (ReplayFast.packedGroup 6 0x80e6798533001e010c35688e523060adc40b8cab1b26060c084810b0b81057e679809d10be01441b58617128e0564307894d0a66057c4729183056e0b0c40b8cab1b2a0c542ef8043060a0e5c0f5c3f30442166c2a8415f83960b6482f85d50d06252c2d688cc813b217c028836b0c2e251c0ac860f129a14cc23a8307001e072462d8c53187230bc083818302be16a404e415f8a66072c630815f11ca0b642ea898082bf31846298cf30a660aa415c86ed18c505660aa815906320cf441c409d852a39cc46686fb150e1d3c0218a130b56252a028c09d02be253c1b185930c8245b40e080510a66072c29781c90bea33cc15c88e505b2046c7ad8141116a0bdc27a82d50c36187c47d838f099e409c10188cd050a0c940f582bf19f6055c01988391cae042c111847110fe33fc12d83c90ae625ba101c1cb05ee13d447d82d90236072490481090b7220e449d8501189907ae0e5805102be19042c98cf30572239416c814105ee0b541c7838b1eb622d404e894f06c645b40e485f5046610d20afc5930c8202748b680510a66072c29781c90bea33cc15c841505b23d6c0a082f709ea0b5430d834f07160e3c81387bd0b7e471c17f85a90466080c4b0815f114e29b48ca415f823633cc0e581c9086a230c4468327057e040c0af82870df2395c111887103d607443364435823633cc21a81d510d629b672b8f00886b0a3c32c81c1065a096421a87110486462a4b0c1c919f6125467f420399e607040e581c9114a235c1968e57044622240e78a7d040516fe0a090270a662584084810b0b7e18da526c8bf0b8e22ea15fc1a9057e0c4a4b0c999001e06044b081571086171c41f4999920e171c4814961995e125465947bda3be01440e5841505b23d6c2c989610b8e22fc0a082f709ea241c32e853308e214bc30d91d505aa0e3c1a7809d038207242fa92091cae1ef4111810b064a22244cc884292c301442998471082a072c16c814105ee14bc27a861b23aa0b541c7834f1eb6164c04e81c1039217d44818961117619648ef92091cae1ef4111810b064a221441f899984b63bf40ab919e882b164c04e8051028e172c41080430be6409c4b491df082925a624a849918ad105662d849f12da10546d547bd91ae171c4694641839601442c986410f7a25a40a3814105ee0b5427a838f133207246798cf71cae088c57982011112171c4424a2f99ee26ee29e8d8e933314bc299861b092a07248ea84711bf614f46874969892a127c0e582d918d6172c410804323be17ca2e5c5c70b9623c2410c9610b9a23b23ded0271b111cbe0e58c6905863572377c5a90b6616dc085894d119a20e416f83310dde401a34cc1c9187614f463646418c821a645f2809d116a02e4056892f08a61fa2378c4cf1cc91a6600786410d17035c344c45301a119062c9805103963d6c16c88e519e60b0c629461385f62a1a2f2c45f0b0916c608581828b27014489e4435851e0a44278409d80a221a404e843510be072c16c884f0b9a318c28ec2b719e510d642f81cb05b2213c2e68d9486af0a0c6ca409d813a2174434885f0a260144299852f0bea046c7ad81470282212c15482f706c213d430d861f23aa133c43285c70982475c3e186670eb612946ca81c9020e11a43a886fd050e0bac2f282951a0d0276434885f00a214cc0e5852f08ee11c41ab809d0c3e2184232843505b2327c27a443590be072c0a3884f0b9a37f46be82b719090d5e434885f00a214cc29785f50c36219c1ab804309ea051c427835d0b9a46e43e087c30e061ad421a85a90b622a1c426443589ea213c43384bd08ee14cc21a85c1200e208c084921f0ff113d60e58a4c86af219c23b885f0a66072c2dd88650b56171c1ab843522ba051a21ace090396360c16c8c8f056e213a1abc1cb02821fe416c9183191d027642f84bd10d2196428980510396003c2fa861302f60d5c04e88650b8e475c3e187c70cce1ad42d7884d086a05043fc82d923060bc40a544358212208c0e185010edd0276434800f0c2605ec1ab865910be01440e581c900860bfc4268325013a173442782d905aa05041c5838f238e16a41198847009605446798043039607241118845039e080e1018ad8813b072417f884d001e184c0bd853308ee11c442f8051013a051c427828318e637f48c184970ff237cc20ad081060902762fa886910be144c007861302f60d5c32087c50f0e1f1c0e482ff109a010c25e865900a2072c16c82d502363d6c1c5838f10961054119915710b602742b98a7710891056226885908a613f434c87d286ff042c0a042cb897a13d432f91d084c3072c21c843b04a1014602889bb082a010c29985e1039609841c586ad0282113c228855102a24642164c4bd15022442130c9bb0a8a1052028c1c91376105417f80430a6617842e2800f0a5e17d401d80510c3e102419f836506321ab40aa811b0592163406b82610d1607048b686f1127222fc5fc835f017206a44d086d505962224173837f21ae22943448a6d24410dfe1738939117e02e41af852f0b1a07245448a9105222f4a165c52f0b1a0d941cb82570392478c8f788a515120cb4538896917a5098600780d70a5e16341b28397081200ec0e4886110be21a442d884d0a12212c1308bf906c215cc42291e323de09ec42388630fa60cb40e380b10f7a))) (q (q (ReplayFast.packedGroup 6 0xbe445b41898a6614bc30e895512be0564284865d098216f40c4844d08ae0abc1bd418990ce070449484f723a2250c2458fe1055e24dc4db88bc826301440a381cb06e2050417b82d50baa191c08d8303013a003c29781c90bea183430b837f082a14841e4813103120604275840504c2447c228844f08a608d452d84a310ce241449491cd1145128e0c487090946145442e885910aa1f4c4238081076d128e0e1852923b619ec51f85b50ace38ea1e4c52108aa113422b8459055e129452d837b079221743e984ff038e2a121e4c1c10b260f2449f84a31265164e48788ad121a1f8427f835f239d0f260e083c9116622c4251c4ff0b310f260e0835f05f224b43f284ff015a26a21bdc867126e256c17c88bc826314840a3814105ee04c443389431082257c49481c10a2a13f41e4865d0ece235433385ae826314840a3814105ee128c1bd8515094a2194411885908a20f24431884d0abe04c21bdc14702820bdc08d800f0a5e0dec0aa84eb1d0e10121c1c44f0a990dee29985bb001e07241bd83c91dc2060405390b3104d0dee251837b03820e0c432885d109a3ee42d587968a43130425e8940894b1454288885a86f7196c25185290ece1dbc33d86670f760dec4328fb910990dee0d4837b06aa3fac31344a389fe140c48f4415801e105427584998216060220ac533001e14bc08685bd0916107c836437f80a2185c306814703960dc40a082f705aa1754323811b060602742318fd91f7a105424c837f104621040e08515107e19742528b890e2e140c6c2883289331304085883e882b046c81384150652126428a815706aa06a4368875b0a42129224cc1c310ca219c32e84c10a0e3a74288885b089a1144229844b10b2218c3e980ab0abe02043cc44158386214448189050a2a197426085071d390c0e02881cb0b8a0c0c0a3914f02810c0e2e29027013a014429981cb05b20c0c2318f4b0f1a11c430b8415047e127c08584990e5e330442788d902ae20b224cc2bb109e23644168157195d10562e2841519e60ae4629441583960b64007884f11b2105446f8f6d08a622a43ee80d1086b02b45d54415909e0d540e58435175602e420a4435909e145400780ab012206b446d86d1097e0f043ad84a2860717140e582d9204e027417e830312d2316a20ac0af11521f741ba827184e20932181d027013a259c24f8daa85fb312c17e8d6f092e35f217ec499093e359a177c2b90586470a157c1cb001e093c128827101a508fe4b691830ff1081e425811f10050276028809d028e072c1b8814105ee0b542ea894b0c8e171411f8207057e0abc78042bf8aa6116c2a742af872622d442f800f23de09ec13a89490fd2034444d8d85015a2484052856301062cca103c2a90396003c11d825103ea093c13880ab0122034c43f82570fd2244421382ef0d4e132402089d9040d0aae15f8cf2850b003c157423f9cae0272101c1cb0556093a0afc2511169027642f80510a6617d404e88fb050a057c32486470d5a23942ef8203023a205c182851d047e33ca157c0ef01a108fe42f83550382003c157823f01f20aac06888b5057f0a6c5f2423f9b222a0c0e58397049e0c8c45a830f047e3942155c0f90396003c128826f01220162101cc530a66057c14280510c921ab42ef88e5013a23ec42f81c90bea0a0c46682ff129a0afc0ab8cf310720aac10142bf839214cc0af828500a2192435685df013a23ec4728283119a0bfc4a6885f001e17d46798c2f05560604101c1c103920d0c1538397021e16a412b893b09fe3d5a0afc09d00a2072c2fa82d911ca080c4a5815f0c1a0afc17e8cf30572318a17ec5f5013a080c4a5805102be183434c82bf91f6253419581cb05b2239442f8533023a205c8e385a9057e1bbc49d85c109fe042431388390f76055c7cc42bf83960b6428e88e482bf072c16c88e511f6217c0078947030e057c17e83028407072c16c88e5050a027447d885f00a2003c15f82030c1a251c0c3815f05fb058c65342038bc6072c16c88e511f614cc4a682fd119a16f414185ad04050bf64a6885f03960b64472811d102e178c47d8533001e04341e4893b0b76060441c85ab02ae329c66442bf8bc60a1404e88fb10be014400783030c1a0bf415f83c90302468441c42bf929a178c29982bf11990bf60e582d911ca23ec42f800f050623341e481811072055c17e43c98a6607241a1897b054d0c0e0e582d911ca23ec42f800f128e061c0af816305fb30b415c8c36850b217c04e88fb06aa0704028838d072a0b74021894b050a205c17e88cd05e60bec8c1887f06060f24193832b1136253486b854e8607072c12d8269116a0c0c4a443c9899a197481d42fd850a205c021894b0cba0e541c6885f013a23ec1aa805103960c9417e82d905ea1714323887f049e22d412d89a685fb0a3414288170086252c04e88fb00a214cc47291830bbe0a0c0af860d129a0afe2de8bfa850b010c4a5809d11f6014429981cb05ee0bf447285df119a0a0c0af860d129a16f42d68c71040735841618e0882bf23ec42f81cb001e251c0c38163199630c41618c9c82b3003c19c810912f1027604e885f00a20dac30b894702b2183c4a684f9039617d40af820312960a14472905f05a61a0c16e82f7119a205c19884cd20790a16679853305520adc16185df1b29) (ReplayFast.packedGroup 6 0x249447a847d118d11fe44f889d112a226432f84f708fd13460e48b8f16ea10b459c849516610c460289171069a16a41bb84d1062112962cb854f0a9a09bc2278b26869b165c29785f31e0e153c06c844f04de1622188c00f014e165c7a5815500a2137c2b59027039217d40718415069a0e0441987cf104e3ca41884381845a401c7e387b9148e1fb21a6c1550bea095c1be8381072e290c06c834d094a17cc2db87090c4e467c3d844df8a5e114c1e480c90b11134600787a10c1a061220ac1c912b61fc4494841511450c465c7808307b90276416809d11dd0a661a8829905061bfc3ba8310894b241447a882f1f762242251c5250a4e10d224dc8df126623dc464847d8cbe10d61a892228847144423e44158106158c5c783dd974212545cc43c9839614bc22982710b110ed633e87470f0e0384219841320990dfe15a89e8860708044e242f9a19e13dc7374255806a2712101c441001e14bc06a845f0b110566220814d801e091c07880d4826337cc24b8dfc81c725243f4894d1ffa20e43c18703200d03662cb81cb0392153c2a683f30445014e2d48323039607242a88223006a0a8c029809d12b627143f8409da00e141c7cd4053905e20ac4168c51050637ca028c1cb00a20274813830302620564021805305b217cc631823f060a00d410183f30aa2013c11080d906ea3db402a40d98a66003c0e485f50312038c3258b27072e1134191862d0546170408580a3046a03643e988671046486c42340d98382145409588eb11b6237447784bf029901560e5800f039209bc11191f50499014e0ac80430262409c04e80510396192432385d500a6015412a80d905f20dee137824e85f3114c227844d001e14bc2fa818908964094306861705f2218c42c88670abe317217cc2f906f60dfc21a88aa86ff14540e08bab015a22b445788bd097e0cac0a6437b886a22e217cc51503821f8c3f087f10fbe12fc19587ed029b140c32f855f1ee218a206cc2af03120be442d88b11266197c12f80d9086a1f9206cc8df11620d640e081c901b209ec8dd81fb072e12fc01a804f0646204c0a682e320150be6157818903920be4198845d04f607ec1cb8035009e0c8c1bd80b9115222b440184bf07ba1ae40a6437b909e212c43187f906b2097c2b881c505c615a2198c331109602c43e942f98396003c2978bb117522edc1e0842b08462ecc456845508090956813813102b2014432486470baa014c02a825505f24252198c0b9015e1f6217cc13102b2409c02886470baa014c32480551fd109561828fe90396003c29785510122113c22a8251080a0be4198837b04aa00f481f87e50ae21fb212ac1cb15822b1c12a8ac886f7072c2f783b517510cc60e581c9189e310c1008acc85f3072c12888450faa220c43d886d0ae202bc5db40558396003c297845108ae117c22d82af080a080c182854700aa34545608ac715922b3412ac42b0be1015602a87fc8407117c4e8405380a205642ea86470c9204c4813809d047e0c1401a8203050a0be4029804f0a8e038e198884b10aa1f4c43184bf01c6216c2b883c101623042071c65f04ba071c0e5800f0a5e17d4226844b10b24094306861710ce05ec281855f065618a43dc87bb0cfa1e1c3b780e30b22126c12a4331801e14bc0e08515025622a447588db0fba197c25f80ad23a61a7433e85ed0ed20cc446f844d0896237481285030c1a23ba198c571070d0be6142803506620bac17c812b115223ac1bd805911b6114c25f88df07ba1e14828437b88ba113c3ee88df015a15c44e242f98396003c297884f109607a42a8845d089e11543e9885b080a40e2175c45f08b601620acc13100a214cc0ac82eb05f204c41819027013a072c16c823f057e0c040a9803500a6013c1bd812b11b61f742a684510e3e237a1bdc37f109e219442a82e50a9a114442d83c10e590bae0988051001e0baa198c87302562112175c09103120dd4175857f0a990be6098830318c604c4028853302b319240ac42eb8a66072c32b824f20be177a0c4c00f0d1505662ef86ad05ea0afa098c303204e02740288533039614bc2fa811b028e05041b882f705aa191c2ea813108ea0be430e818902b2196c198886112a6233c0e0851509823ee417585ad0f3e1b1c3b7883b09fe042c49e43318396003c28484f906f60f2426084bd06fe0cc4048845d0d8609443f789a11ff222ea1e4c1c109f2142432d85290ece4744366866706623ee4465810b10560cdc90e433189f2250446983310216487441f437b90ca213426083311f7216b43cb42f986e217d43078e8705f10d5627d84f710650be66c2800f030e14bc81282af01ae0be422f845b21ae02941aa88611262244c3f58923113a0f040578083165d0d5600780d7094a0d54432885910aa216c3e9865d09ee071c2cc435586fe0d5432e89032206058c53c42f9894a003c0c3852f204a0dec22e82f90982254c4328903117624d4493895902c60fdc2b88cdc85f3296c007818705f2003c06b835510b2216c43187d310960fdc2b880b118310dee52d800f01ae12940c3837f05f20d5442c885510b6218c42584f707ee15c454d859886ab07041bd88f7123a058c1aa84f71ef90dee0e0837b115622bc0b184de86ff130425f891686f707041af80b913522f0426984d118290be6430893112a2)) (q (ReplayFast.packedGroup 6 0x14cc297861d0846014c323902700a2003c0e485f50322113422980a3046a17bc05580dd0fc624944948833203a15847e38b7881bb072400780a3046a18a433d882701ba210404186408cf7072411a85ab9f8e0cdc2d588a2866f072411a8fc7066e190444f855f16f119061318a8b0d3d18a60e482350fda1fc43e787d70abe404a313cfc71f2d189653187e28be31f5c01f88008bdf3f9c273844a832314cc02985df0086108c2e28051032211642da9063028a046c2f4888310fe21e443d8877104a197c2888a6f038616622f4c1cb039209ec02782228b6b409c0e480f101de03ac78082350a4d0646813805106ee014c32380e9001e03547f3815500a2003c813837700a6191c07480d520c605140a881908b5f07244138c51171d03a60e5824f04a2430c13780e90a4d064629980530bbe010c211805106ee409c00781c90bea03547f38503072e095c2a882750bd626fc8fc82a3038e126c2d6873f032217a441345ad83922534451820b1231064628381910d921b2c33e87870f7618a451f80b120a2038403f889e8a07010c1c98f010aa1108e029864700a20ddc299800f08a2115c22f845b098e03547f3815520c6166c2d783971486140c2ef85470332061430685ad10fe1f5443c887b10ee209444384bf038e29bc21145ad801e014422f845106ee014c32384c701aa3f9c2cd90630b5e0e5c0cc84570146072411a85ac8a07003c22f845106ee191c26380d50baa47c428145af8a6648022d6c457001e117c05281fd00a6191c0288377098e166c22880d51fce3d2c0aa845b0772409c2fa82a3057e071c02185eb072e290c2458199030a183438485ad00822a0453185af1136225c4518423104d16be22d8451204e07245c780bd18a116b6299852f112624244188fbb1231149e0e4887f10d621ec10588768a07117c22d80571e020afa263c1cb04e6093a071c0d520c5014e02891710b2e01441bb917100a6010c1ca81cb0a5e038c05585ee81c7014c02180e307220e540e484c704662282263c0530086038c4ac852700a245c42b584151b0a249a20ac0830ac64172071c527038e014c0218a5b00a20ddc8b884df07220e5400781c90b5a1e2c3c386a50b6a102c2f880ab0882189407184c11e961e343068233014a0674537862681c7014c29385ad0f161a942da85f10156189402891710882102c3c3804314b60ddc26f80e307220e54813800f098e105403d80a5138608942d744158816071c0e482310c6e105428186278ed2144444b89330106270a312c391072a07244a489c300f6020c118889a898f072426084cd098e252440b893b138601ec0408083021608c441345f180a20ddc8b8805300860e540e5852f0bdf09341c185888b6b16b40298391072a07242da85ef046622522f7c0431b0916d63c1870300a20ddc8b884df01c6014c02183910bea36142da45e980a214cc29781c90c6e2e3c628819d206616fe0b8861c8b6b08940078925014a18dc4948561066a1d94314883309f240cc49145ad8a4e01448b880530b5a15ac7fe80431b0a24922d6c52700a601441bb917109be038c1c8856b0b5a0e441ca81c90b5e41342af82330c6e228a2d7c391072a0724119889e8b5b102c00782250106029431b85ab95162de22c9c89f0abe228a293c05300a20ddc8b884df01c60e441ca81c90bea149c11987d68b230c0415f452780861fbc3f683910ad6149c31b87f08a4f158419a8fb70f061c0c31287650b5a16ac3e787db021e1f9a26fc45f09bd038e029839100a2409c007852f01c6114422b845b1ff609e420280a5077203547f38f4b05460c4444d8921125e22d404180b107bb40dc59943118622224c44b888b230a02c45f44311877214bc00784050a6607245c7831112120f0448e4311810640dc1ee42a383921fa43eb87e50fc2082e1e08b8e81c716a4029804305ba0e441ca805122e215ac0e4823301c61fa43f687ef0fae13041328f910bd1038e0e4805307220e54071823300a21e840218a5b0b520b748b8856b0bea153c17a830105f60a8c188894911f6226c472820b11990c4626085e90f3a1e7c3c386b71ffa23ac90f881a861f23d422a88f28547296c476895912062284469820b864e09ac0e383510506082c385830e81c7014c02185330b7a0bec15f405380a245c42b58377204e14cc0e5800f0bea0b542cb84df069a16a402991f31fce1edc2208159072e0364191862d0622263c230854b0546477c2e084eb0216291405180e302ca105429387e30f9e1f943f587d707ee021c5ba45278a4e3ff43c187030c4a401c2af88328a4f2494441889f236e2342188c1cb039211542a88151044502763e7822d0fe1014e0289171069a16a41bb859709be072c16a856b204e14bc2fa81551e960c4422684550b121544137839714862d4412683230c5a05cc05581af01c60bf402982ef01390c46028917106ee165c26f800f03920c4426883970a4b0d1c290c0a3046913461368275164e11fe22791c486230f5c7a5815500a245c41a683770b2e137c2fa81a5062205cc0b88b5122e2165c1a685a906ee137c0e582d504ae0564831814502121344835810b0532071c23e847f010613fe81b8b7889a3042c26882998fba1f6c3ef83250531134681381c7093611f423f808309a22dd41fb894688ff11fc44d447d91ba) (q (ReplayFast.packedGroup 6 0x21c5bd81c9204e08d4043855f171e1a9c544844f16f21ae44ae89490fda245449288eb149e20f432c8513038e12fc8dc8505132d1ae62b1892b0ade22ba353c1cb001e14bc12885cb015610145ba842b0fca24cc48e85630f31157e29985e1114a226c44f888f0b9a2e8c314856d0b96225a043c55f010e225234cc5330a5e0e140ce862d067a186a290c00f039202940518347070a08cc1c7827504da06f42a8844f01a90a061c1804300a20dbc35681370502148422780570d2744242a8452180a2014c211836f0502430c00781c901aa06f41c285208cf70bfc08843858a6614bc0b981710c3d0a061c1804300a20dbc3568053084614d429981cb001e14bc33d8405050203540d7824f07263b1430d861f0c6e16cc1c242818cf61184028836f037a014c0e583830846094402186ad026e14cc29781c90a960a041cb8a430c360bfc33ec34b022119ee028836f00a6108c813867b08960f5c0de467b80a20e0c021836f0d5a04dc22780570a5e072c16a80530a6607240d791250aa2088c1c9908a8b97072c33d4423839614bc2c3858508820dcc227824d04de15421c1c0530a5e108c1c185848847014c02885330bb6108c2c9837b1bae0e0c2e58a888cf7033c1284629914a227c2b7888a8b9703742a7459383960dbc7ac437b86f620844a5442382b614cc02985db00a2153c0b2814523fa072c29781c90a9a113c2c280dd0b2606fc1c6838f04450dee2e5894f0b9223920b2c36f22e503760e5837306f5014e02880530c8e108c06e85d502ca3f9c314854e8c830bc44d9462983ea056c2c9c00f070603520b2c05301ba1754211805106ee072c0b281af05a60bd42a7420b8392205c406820b100110d644287d50ffa21e444084cd0b2505960b2819702ca01440c8834b06ee014c83180dd23e205cc0aa85d50846191c2fa852f001e4094813844b14b618dc2d4843508aa398421244358236012c21a89270eda204221ac435102e207440988190982142a21ac76d129624d44a984c30a150cde481876d1011059602980dd0baa108c323902700a2003c2fa8165086a361415f854d03ea113c06a8fe70b5a0cda2f7c217010e2de22d6c00f0b5916fe8c288928b5b183430781848b5700f43ab40878abe021c4134561982e301c2078b32866f14bc0078405066d10d60b2805301ba17540078d850145059602980dd0baa108c0adc45d0a99037602985330392177c06e860d05fe11d40b2815b08ba11641dc8693022d056e06e860d0c1e059429984750392014c2ef82ff084617d42d5815b069215820adc52f001e40942df85ad089a20d43f2893311ee237c49888c90386098c32f815b086916fe44f888f104e22443eb888d113a197c13583510386056c91145ad801e02840c281c92166157c5ba8b6f16ee135c8da45ab80a20ddc00780dd0c1a183c0b281851fce14cc0e480530bbe0bfc32381cb084e035412783930ac3158408b455f8b5601fc2af45ab8f9e020c41945998fba0a0c3ef4593838e142a24dc7e5038e126a2b3c44b126623ac48088d105062fe22b0c5b30c6d059602980dd0a661f442ef40dd8a66014c2ef80430c8e01441bb852f01ba06447f387b702ca1584539861c8ac314d4007852f0ac2116422984050325158629a81cb001e1584052819d0726042c1278385087603522b0c5350396003c22680d5049e0e4c0ce84210327042c1c2416580a206447f380530c8e0ddc299800f0a5e430c1a3839704ee059406a843b0c3a1c548938fb0832314cc29781730b7d0376211800f039203740fe8193032208d47f480a28323108c06e81fd0322113c2a8455f810e1f8a10bca8b0b2507460e581c916d22d5c1008aa8832317d402880530c8e108c06e8193001e029c813852f0392101410b83d508ba17bc0c887cf104e20d44208b8f01060cd45ba842d0c810646297800f080a17bc05381c9010e19ec297800f080a17bc04380a7039607242fa8191171e2dd47dd8567220e2e1c5ce8b6916ae040c215803303a23d7a0c8c52f001e10142f780a70bea06443eb40879f8e021c3eb42178846464c06e419383fa03a622a855081bb14bc00780dd0c2e409429980530bbe010c21186470b8a01441bb90270bea085c226845508b203a406a8fe720c60554521811b04ae064c050850984ea15420c9d027039208d42d782a30386142432d85070326226c44b88930a2216620c9c1c9171e01fc0c98b748a13072411a85ad126d064e03f81930d921b2c33e87bb01c21d9421685611265085e29984750086409c00781c921a2029c2af82170fc6249449089291066248c80e865f0ac23f1c2848b8f1732123c8ed42178086003c053855f0a5e40942998475204e085c314844b015616ac413884104c62a2c04183350d3d18a6021800f014e157c297902508c2152c43d882511020fdc7e38b748abf409c22e84530b6a149c8318145009e481210bc7ed0fe21f3c3f587d70abe021c5ba8fbb09ae2e6206ec0530846191c0289027001e14bc2fa80dd08ba113c22a821701460cde2f786290323072411a8337104e20d45c78a8b0106064219bc1c9046a3f1c19b867b914624dc5c78a8b03210cde0e4823503960cdc05582511fce05547dd88970162222a2f7c1c9001e028c11a87e3124a24744948833203a15847e38b8f03232dd42158b9c81bb) (ReplayFast.packedGroup 6 0x404404ec09d0226014409c8111070608b4299852f029a06747b48ef2829b014404e8139022608b408a838308b6053452d86a7023614bc007844f08aa101409e81cb039217d40aa81b1035e19f41c28171032208d431b85a91396122414c83e10cde1624259824d04de0fa412b84350a4211f43858c3e87c3296c353852f001e10140e5865704a212c41f08b0d0ace09dc23e849b0a1613344038805094620221c1c22d0226014404e81390a5e003c2278455080a04440b98fa11ed509de12f826b0fb108b60078455014a028c1a3844f039214d41198277032e06f20a6c52f001e0144227845508b607240a680a3014a0d1c29a823304ee09b40de85890e2a0e120a6c11300a2027409c852f089e116c0a68393045a16141c186370d320442116c14d071e010c028852f089e116c2e991b30e2a16240ac8f151ec63d3c259414d8086044c0288533029a174c1bb91b30e2a0e5c78a862d0966121c2e0414d839208d422a845b089e14bc2c286ef07062a245bd8087070a0d2c0ce4113801e014422a844f045a116c297814d014a027409c840502260d060e482ff008601447cf8717236505360e48535046a0d0413b814d037908b61168455089e003c0e485ad014a14d41a08277037916b61168051013a04e4297800f089e1154202845b0227044c2c2837700a214cc29791f70d923e8479c8f190c39044e028809d027214bc007844f08aa101429981c9022603540da86ef23f247dc3648fa11e6d044e028809d0272113c0e481bd1fce0e2c1c68383054e06742dc811287c314bc2c483e1117508b6028845b089e14bc04e81af0362072c0e4822d23f209342c481391e3206447cf81130cae12bc1f6848a845b014422a85a91e9e053411683e7096514860e4823510021ff4408870b0f9508b60e48235013a06bc0288139023614bc007844f08aa101422d813d0a66072c2e2890b0bba09445ee822d02e60f8432088131002206440887cb01060fdc5ba43e1839208d449a88a112b2249c3f780830ae22dea116c1550bea021c2d685210c8208b20a6c1971f110276028845508b6113c09e8533001e07242fa86ff071e095c1c98395037606fc0aa80ab029a035413b80dd0e1e0a9c2d48f4f096a12dc1f083e90b8a054c38b8a5b0bba1c4c0b9860d010e0274116852101c21a847fa47138d4e003c052852f080a10d438f87130e161fbc3e587eb0fca133428547139142200438987d68e3f249c40887e30e2700f43894717839216dc17f819102251c3e02886ff089e0e3c0df814d03760e5438783f30e2a0e1476147158ba6195a387c00f0dfe113c1c781bf029a035406e82be8e17020c81b81d08dff014437f83e7097110d621a887a845b207c11687f48e1314cc29781b920c6472c7a046ff80a2113c299800f0a5e242c37780d50372418c8e5861f09ca0f9c25a46ef83960dcc127413d80a2072c007813d1faa0dbc82f82d90dde113c485845d049e0352377c051027a072c16c836f05a60bd42eb85528ddb10fc1e746cb8a5e47cc5e181ba8d930c6419e833902211b1e68b85431bd51b0e46f88a90ae623c22d7c5af05f91a9e0e386a68d730bfc08a46a7838a1f2a33ec34b032109de007827704da03522d7c2ef0a4f2d0c15b8b8a82630adc098452192be08b441f4311848633ca0c9c1cb1ad1014e68a87d5237a1ff2028c051001e014c0c9845708be0c4429383910086148413c8637014a1a6476c82be8a4f064c22f845b0622015c2cd8457001e1144029902700a23c042d7867d21ae029410586990a4e468c0438aa08cfb064c2cd845f08b60c4402b8f0108ae14bc007845100a6409c02885330392186c30c83690dd229ec05180870416149c8d181d10a7a2a722d7c3110a5e014c02885330b5e186c30c8369150e1ba408845af8c6e3c6433e43118326166c22b845b0772117c2288053204e014429981cb001e16bc35386b921ae18dc052838b06960a8c0438597049e03548f881bd0bc23d2c2f9848b06220dec488892112760e8c5c846b98326117c22880530d720142353c19308a2117c02980510d4e1ae658583828d4f16bc0c9859b08be115c0298051001e435c31686a7014a1a62353c45708be09e4043800f014a14bc228858f204e14cc0e5839706de0dcc2f0858d01aa1a9c0fe854706f6375c5b58b950ef22ce2353c1c9057e0bfc2d981168b5f010c2c8452187220e34299852f0c3618640bf8318876707241d943838a6614bc30d83690a41064e0298051039607241c18043032611742d782ff0aa217a413d822301de1fdc1c281108417082c40945b59dda35022d7c05300a20e0c0c9845308ba010c299852f0c36186452891930b69148629981cb001e14bc30d861902fe294438780d505030e4c12741938502115402983830086003c29084210326028429a855f8aa214cc2978fd304ea186c1a483968a6b072476d419388aa113402980510a6a14cc007852f070a157c06a81bd0fee0da40c9861e8abf014402984230abd1486140845500a2014c21185210abf03742a8452180a2409c02984230502113422a8521039208d4151800f01aa157c03f85af070a06741c581bc8abf2a24452889b113e225c449888b0a2609ac8c280b11e7514862a880dd15122dea140c05100a60e0c21180430a6607242fa82810bc217cc29082350d32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2605380e504fe003c04e80d7022607245f783790706216c46f8283177a23240ab82a7068620d21c1ca5b0706218c4ac889f11d622e40e0851906b60b941938259071233cc36a82b703590e0e2b8888b109622ec454832704ca070428c835b05ca0a0c1c487a9114e1b5440181ab0212055c4144379920222ac2b888f684ff003c04e80d700a2072402191b3151204f2072c0a7013a01440c8845d01ca09fc02191b306f2154413d839684ff02740ad819081cb0144053809d03221174299852f071609fc1a280e50c3509fe1c88051014e02740c8845d0a6614bc2a691b30c36187c1c18f94814f0274089805104fe128c2688a8906d61c5418c833d02b6003c05380d70322021c59544d1801e035c0e484d1014e117c0c88087166e150459444d1801e0cf40ce845f0149128e13f805108ae2a241b587151b0909fe13f800f013a035c268833988b2064214cc8a7119202e4426427f84fe003c04e80d7067218dc007809d01ae09fc297840506720c641c68a8706d60e3c08980510a6618647d08117033a029422f80f505310ce6089800f07160e4c1c8833f06720cf40538b7b010e03ec08b852f00a214cc1c186190d9246cc02782be84ff044c04e84a3067a115413f44a386320e341b58a8709461154028800f0a6614bc2028fa10c6e1862268c1c90279128e0078113022e067422a845d014909fe00780d7014e11740c880871669044e13f845d0225126e42788df017222a2089cfb104fe03d4089434997f20aac458411384fe117c089433186824422181c3cf156a0c0c5f483d917cd0c0e48a8571121909fe198834904fe0c0a23ec5411c5d09fe0e4827e886b003c11d831101a22fc21f0c84b11721f6445f88ad115e22cc28d865f07b713141ed43038662435c181844f03920d2476b8550870b00cc520430386620d2486b809d0396003c0e480d304a206441c28a8917a62f845ff8535046627541ca8275208a0b5461482b90fba23ac1818872870b0cc486b8051070a0f842a6438586620d2486b83f3070a0144884854f07c314d438a438583920e5411943698882034a1a3cfa70c7e21942e4884e86633ec400781c90662115c8528f128663027402881cb001e14bc29a833108aa113406990550b12361402187150abd0cc67d8853500a2003c0e480a3068e08cc13a833106661c542a743338a6614bc30c86e90c350cc600781c91f62028c1a3827f89a208ca089c1130a990646198885b0fca02b4458416990a21f7c05688aa827b309c2a08bd281ef30242a18bd281e309fc55e409d8666027402880f101ee117422f816906d213940c8809d01e201440b4833301ee0da422e83cf09ca12d4259813902e604f429981c91f3e19ec2ee43698a5e003c22c840503723e8409c91f681ef0ccc078816914a202740288533001e14bc0e4845d08b2117c20280f7014e05cc0dc8fe71f4204e430d86b90a9903de07880f70a6a06f207bc09d0666014422e83cf01ee05a409e853309ca12d425981b106d218341a485dd00860e5a1b4c051013a11740b484e508be3e7c0c8c1910a990cce229809c82d30274229809d08be05a4078809d06ee09c4028852f0b121c540ad41698a5e05a4299861f013a117c22e833314860d06021854c8667117c22e827b0aa109c60e5827082d303c4299852f037a3f9c1b4861e81e3027422e845f01e203bc14c40e58e2a1532050cb57170e0a545cf409d81ca01440508139013a003c2a682bf08a2165c1e780dd096a035438440e580a2028409c809d066603940b481b903761bb41c5854509710cde3ed879911a105a60e48051014204e404e833301ca0bfc1828059008614cc2978385022e16cc1108a430c3e139425a8169091503967cf80e486670ddc19b82538ba612e2072c5330a5e47cc876861a81430144299852f0392028407283430666010c1a082ff04a6186c1bb87151fce05641cb4333813a015c19980e4866f44cc3769171096206fa199cb6d1ae10396072811483230ddc38a85d3226612ca072c0a101ca0d2c31b805101420ccc072838502e2027409e81cb0b5216cc7a7854d08a20f3c25a84b3023606bc323825117ba0cdc15583e10eda064440343e191da0a0c4694333814203941a580510a66003c2978333033a04541f083770c3e3e84210853501490f8607280a1069618dc02880e5022a02740de86ed027a14cc00784870b6612cc2ee86470aa6037489c80d483230a0c40240e58142027402b80510a66072c29781c90322045407285bd00860ccc30d83771fce1c540ac822323890cce1b486c881cb01440c885330a5e0e0c30c861d06ee1b22050c09d001e039405180a108ae0bc628482f08227010c34940e5813a0144299852f01ca0444129833323ee044c30e838388da3e844fd848a822703940e48111013a015c089838286670394088809d00ae044c0e4833307070bfc2a9433380a203940888253013a015c0898533001e14bc30d861d06ee3f9c2a883330b763e841bfc45108ae1012199c7150afe080a178c0570533072c0e4854d045b010c4b5414d80ae35c2089c1cb03920bec6b6822323f216dc8fb40e581ca0d0408840e5813a015c09e811301ca3b646b640e580ae1a9c0e4888510e621dc3fe87d5104a1974178803f01ca08d443540e583960ccc131807f01ca2a7c1bf8aa28227) (ReplayFast.packedGroup 6 0x29c08983190946134412f858f08c21f94212807b01c21a943c5853d0b2913461e7858f1e221342251c23b0312211c44b80b90ae20dfe09e853d18410d361ec89c4863302740e2823b0312044c0a6800f069a0dfc251854908a2117c1dc83cf0322029409e8319112a1584546834721d62faa18cc381123a0c643f244a3847606240078863113e2494251844f08a60ee405283190fd9128e49980b90f6a0e021bfc23b0312113422b845508b2128c499434d814e044c0e2814d013a01440078603069a115c22684ea869b08ec0c4800f0a5e1014227845308a20ee40528863113e1fb449280ad01060d1c54641c5814e0144007852f038a0d3430184f106fe22e2278c58f09e222c4227843709a113c62c7800f0a5e109c20284eb88aa0f3c268d04709650d3608981c51116053404e8189069a117422c845f08a622bc45c88b1079e158c266c381099a38e42178e2c899b10c42168e3c869b06241a6844d08aa22c4251c191079e0e065f48bef08562faa1a6c7d91116003c05288af1c3a0c6604181c9206e3cba0e2c14d014e027402881cb001e094413280910dda03bc02b80d322723a820a6c09d0396003c29781c9029a071423e845308a2161c905844f014e01448998057208e3a820e2cb0b029b027402881cb001e192c323914d029a09bc7b6824d00aa02443768301027e12e20a6cb27013a0144323914d0c9615ac0e581c9089e15f4229844d087a12cc25c813f029a05443a1414d8226003c05280a7072605340abcf4f033905361c98257013a044c00780a5014e16a42fa80871f460c6424389cb0c1a053442388271122228c0ab8380829b40d40e28b79029a085c42c41c591e623e448283b711e905360ab8f2916f104ee0e081c50ff1029e1a6813b014e027418a814c872b010c2f94315801e14bc23e831503960e5223ec4410bca0da21cac367226d053609d80a7013a01440a6838b072629fc23e434d80a20274053813b0c96191c23e8395069911f68b981cb001e14bc1a68301027e11f489984b888fb113c22e80d308b609342c4414b899a052a21ac1c9042e35e40508df51a3e38dc14a840f1c4102860e480a0827704ec297800f089e116c053890b013a02442c489c106990f86445832d114d0d2e02c82eb066703bc1e443158b0e11442c6414d8a6614bc872413ba38a029a072c8c90ae6229a053c0e5014e0bd40288fc3057d039602880a71fe603940e5814d071e0e4c82f813b0c6e0ccc088414d814e14cc297814d072e0d948724299896a0b3c259427f8a3606b20a6c0a700a23f0c04e85330396003c297838b0d5a0b5409d84af05320cfc1a5861f030213ac0a6827e8533072c053838b05aa014435684af02763f0c299852f0c32186c18a84eb0532053622c845502990a6605380510d5a04ec7e1800f0a5e09fe202844f08a60532072c0510a66072c29781c923f20bcc9048683054e17641a2861a814f044c00780a704fe039422980a48503072c065825081cb029c22781cb03920a6407291f9049e2db490340e580a2029c13f80e50532113c1dc809d0a66072c007852f022e122c2368fa307c2187430f863706ea0a021f0c1cb06ce0a0418c429981ca029c13f8113013a0a6401a84530312021c5bd8347111620a43ec88af0a0a02f21a3c31116550a66053918701ca072c0e482990e863b641114299813a003c053827f01ca014422783b90a6614bc0e4838f07260e548fc8d6d236618dc30d83191f464782072c051014e113c14c80e5068e35b478091b3071e0e4c31b8332868f113c0218e7484cb072c0e4826f04460e3412740e5853214cc0e5852f04420394132824e81cb014414c80a7089e044c13f845300ae0c04228854d2366039401a83b9013a003c0688151021610d41df834707c110d6028800f0896180c25a434788a6003c06881c9068e2dec5f7838307bb340c1c4c2271b990e0e42380ad0fad0d1e229800f01a20aac2288629062210d45f4813d086e0a543ed88c701060f7219ac88b0fb2020c4574299a30e029a13fc44d014f0274299852f014e0abc132c38b0c6e2962072c3430765029e007809d01ae029c07242598a822fc20add079055504f60e48bca814f029c102800f013a035c0c8813d069211741e7413d813a126c0c880a7001e035c0e4813d060e0a0c0c0829923f20d0c1d982a7032e0bec7ff80fa827b027424d8191014e044c09e884b116222ac1ad827f04ca09640ad82dd05be2a1c14c42658226222c132845f117109fe04e88b1032208140e48431085e11741e7847d1a4909664458335065a22f478c829882b702744258519038201442fa84f1117e446c30786170ba6117445e88b7117622b432d84f909921c6a09ec09d0936029c089831106b204f40ad884704b209fc42281e919e509fe089809d108e06442fa827b14860b74021830105f621943fc82990cba0714266832d0e2226e47698667068e21a488d860f0b8a3ee4433415b813a126c0c880a7022602e444b845f04fe290c021815a84ff0c440c881cb039209ec8fc887b053207a40e78cf0827b09fc42840a7813a029c09e837988be064213fc0b911ed04f6007809d01ae03960e48bf10a822f2a053c0a7001e027406b81130392039413f84a3071204f41bc83831162237c1418cf3119207a417d887a8947003c04e80d717c9)) (q (ReplayFast.packedGroup 6 0xf2e0a582c5801e14bc812414b8eca014418f814b079610a41628d8900a2072c3d2843f087a193c1558251117e22dc2fe88aa8d47150c352442980a213ba1e5c14b089e1db422683b90796150c6f143cb829614cc02882c51bee113c22683b90eda1234213876519e600cc1e587230e6a27ac2a18cbe858b014418f84f30eca362c3b888fd0eda14f43b0414b8296150c3b6414b9b0e362c3b28051063e35e4279877111fa24c40a5894700761c6c1e083ed1225052e3b287710f061a8c46787650ee224c4028831f11fa3b4425a871b096610a4216814b12ae17e431789548297171408d80511f6a174c474895305be0d4416287070d6e1b540d688610272052c40c46a39262014418f88fd0f9a25542fc89571d7604340878ed1096a206441d871b0966046c28384290ba61a8c4a9478389122e94730477189aa136c662476d839233da3b4c52f0b1a0d223b3c7f702811d9602881c91a3214f470247619b1e452c65a475f805a42b23adccff18723e2c67d426d84da093c1c58232896312c40a34759861a0a223abcbeb048635423a2c45f01a91cfe2ab843908091cbe02887588e5b1494119471f8e561d121a2cfb30c6a0d140f2471b9b1243d46574717890a3b5238ad09f022d1c4e1f18f10855b0144156470f9bda18ec6f3470b8f22412a047c075011d1c260838a1a809b3be40a8804d136a480c7b546ff892e1eba374cc910dcf14f465a46cf8a763442364c53b18d91ae6329824d0b191a963af8cac8d430b0c7728f310ba11a7e16185628d3345446ce46958d2a006c00a8adc8d2b2d4c00b8aa486332cac18c8bca8c5b167c31685bc8d2712543b84683967a2d0459f467d891a3f62338c0690ce516ee11d800a82cf059c1618fcb0b7519be21680088cbb041c24a8a108c3f090c87b8e6d0c3d196e02890688caf067c026464b827206ea1e3c4bf078d1906437886d0025013e180804f02a518fe17d916a816f01cc06b406f80de3a8a05ac029016a3a9c09a8fcd1d4a02dc33640b58c7e1ca41e580b9016a19c4729463f8cee40a40598e5282eb06840ba46378a763102314c5591429187e03380291eed008e0118f1c8c3b006c596461b9cf6090c2bcc2a90af1044e15b81128c33005c57a46179cc2471a307ca5f17cd18362f590f30a11180e13180830d3d17965a48b6f061a2e022ecc2d1028d11ee23d846686570cac3b045bb806243122dcc0ff13cd143e015850e82b7056c09e434988960d222dbc015219916b621789da8b2b01a4767457380ce3aaa2b3c1012029158e07e91308ac30404757455f820a41f2252c10520dd036625280d88a8b01ac89144fb89f6487229ac39d231d14860158694850f041c143427f86c609fa164c4770591142e017911c8a13167489244f986de47c2278c36f239113ae139897e89cf007c785444988920f3a268c02f21c5133607f919a800f001c8a444a3820e425a23fd0050d9d0f7608190ca879303fc79043838bd616742dd8345225d053611a82751e25044e15d8d6481d314f46dc40e18a7a301a053c41300ca1354738409d86e60db409f405182260274028848d001e14bc0e480e1029a0e0c05380e9080a117c175845b014a0f3c1dc83dd171e0f242128f6516ea0744216887a884b247442c80af0fc50f260e48b8f0a5e003c20283c9044e2d3467e43dd908e225c05787d6879314bc007840503922e3c81b8b7506f310b448e415783960f72074c457014f044c007838301d20534055852f0b0a192c1e4837908aa029420281cb0cde02740e2920f014e01440e48f150966055c0438b791396183410b8895123a2e3c2168b7482af055c053437981c215420a6c0e1230e0de421280e9829a0384089809d01d2003c23f80910aa111fe297800f080a072c128888b116222bc45c8563099a3b441e783e908ba0e22212c379029a0384089809d0396003c297845f05d6116c22b80d307721014128838886f30de422b837901c203a21bcc0e1013a003c1bc83691fd2003c04e837908be0da21eec36720e10de6089852f001e10142cb85850b12192c13880a506f10e2600780a510da222c457870b0fb10536297823b07062bbc007809d04760e0c06b814d01c2044c1c4845701d10e26007852f039210141c480a501ea117422f83b9060603da1c4ce1d068d0e0e070918686f307245e58beb17da43ac595414d8476038404e814d08fe071629783790b1105361c0831101c2044c04e800f029a114c22680a507060e245bd414d8476064422e86e681c3071411d814d013a003c297818901c2409426784e707ba04f420cc53d17d90f760078603055601442468311070233cc65b8dc50056019c815801b003e2dec0ef8da087030c440e48d0281c302740e2823b0312044c0a6800f039203842278453089a02941dc834707060c441ee8b7a868f04f41c08347063222542b084130832301218cc22717d9038618c809d038a08ec0c48113029a003c07083d508ba11540c880a5027a0e041a38571112e46ec041891c8703308460c90eb16f5038618c809d038a08ec0c48113029a0f3c25180e1099a158c1c0823b032202e422c885881c30274089814d038a0c64251823b01c206441888459123a158c6e640e1813a044c0a681c50632128c11d818901c2116448e856317d903860a6809d038a08ec0c4813d00a2) (ReplayFast.packedGroup 6 0x37045fa8dcb0056014418f88fd089e113448983b91246437c1d383a30949089e0b1820b80a2003c29784ed2049058e0578051063e072c228844f089a0ee40b184ef04c210e421b820b11e623d445583a50c1d082e0a580510392445c679814b020602bc2138051061a437c3b6871b17ea007c188803300ce3d7433241638a66014418f800f0a5e4094239849b14ca089c105810d118621340b188ce844f052c028831f0392445c6848cfd09b623f2105c53308e6052c028831f052a082c186810b105d082e02884871bb9071614a8487197102be11380af0296014415181c5061a37045fa842d085e43d478a876c838b0a8c028822709de082c1fb849b044e02bc1058051177a32c4216842f0e361db41e7822b07d207144e0815287ef0a8c11380af029601440e48cf31966041c1ff8bbd196232440158401085a10bc38d876d0076123433c8f1f003e437a151c051044e13bc49883ff00a2089c27782a3126202bc0a5853308e611d465e8051001e17f42fd8939126e3ed431988e105062322151c931044e02bc105816307fe126c42d4227815e052c028800f0a5e072420282a3084208d42f28761112e089c88b90b286731dc45fa419b801e226c447812b03350a8e297800f08121014057820b00a2072c0e4842108ae116422a84ed046a17941e7871b0672094490789c11ec616140ce900906ea01541a58153095e0a8c628807f0b7d0ce619c81c9046a02bc297858911161db421883188673072411a80af0a5e08ec2c4876d086215c418c889e815f014418f800f0a5e23dc19c8405015e22ac0e4842108b208d43ef889101620c62057c52f001e0ce42028051063e23dc0e581c904a2483c9148891015e09c622b8584815f003c028831f1ec605ec0e4837504e21f7c21080af06310ce602884ef001e014418f879702f623dc47e87a10672104445580b9164e193c2e984fb07ee361447a44fb83961d5c60c441180a2270480483750ba6015415f43398416014418f88fd11ee003c3cb817b0a3214cc0e5852f120e1a1c1b18251241e27043c6856b0b0a23642e487c10f8e180436a87a9067211cc4e5810d021618c4461882f082213ea2e4c051063e23f40a585330396190c33185f70b8a0ae42e489051946240c8ea84728f53046c028831f04fe02bc22f87de8f43014418f853308ea1a8a3cbc051063e10a447e820b07fe126e29981b9027211d2105c051063e14bc105849b0f3a1e842c6879711ee43fc21488fd1bb236ec26d8cb68f43072c2978251013a44fa3cbc49b0f3a082c29787970b1a1db23cec0511fce1e660a08fb5027d1e5e0a5805119e61e641868dc117ea46043cb479999622ef41888797885e22c23c6c1cb0a5e094490789c11dc61612343c051063e23dc29788ab0b1a43fc534449b8416014418f800f09361aac34386a589de23f2343c00f00a20c7c0dc817b11ee1a1c45580b917ea2ef426d8bea8d0f003c028831f037205ec3b288d9023a014462c8c2f09b6319224dc6a50372082c0a580510d0e133c3c2849b0eca33cc15b88df109e058c6588bbd197a10b42fe871b11e21e94804476583961d9224dc7850a66133c23a81b9029601442978cf3056e1e3418685fd177a126c7da858d117e0c4465b478d8f0a052c67982b7099e06e402881cb1b822fd465e849b02c60b6442d87a5085a1c6a3c2c14b00a230bc1868c648d0f1a940dc820b0d0e2eac214893110c202bc3f58785017222da3c2c1cb0a5e09443c2832104e11e164e081cb241e052c028831f03923b8c8da89cb054d1a1e105805109de1a1a3b8c30d17791db60a58051196e0c346ec4207840e22d23b2d05f21f51a1e35281b900a214cc0e5852f08ea24c440c8861023a23a482f8fb521f6255c2c68687116d1a9610581b906730144279831f06721a8e47e83ff80a20f2c8448cbc879748bc02890aa86730144279814b06720c346e08dcb18ca2fd426b81a110c10ce6679805109e6052c0e58cb3197a30bc6588bbd09aa0adc498886111d202e482f90bc84170144007852f0416428a116d183056e08fc4e9420b8a5e003c204840508aa116402b8421039208d41e781cb23ee11b424387f7041605041168cd107160e4c1c8920f05a6088c0c8918300a62aba116c45900ae072422b81cb23f208b46c2414b867208ec1e5814b001e1a8c1ff86a50e7f116406a46a582960f2c35183ff067208ec29782ab08ae1622351c14b06721606007852f0e7e023c15543398296014418f800f0a5e072419c8581080a1084351458180a20c7c19c858111551a8e11a889119ee363c1138b6e8673052c007852f0d460ce43b8840486731a8c19c83cb0eca014429984ed08e2160445f85f9117a1a942d9c5b30c5d1a9635188b5067214cc2ed8a4d1b291606130814a850315342a9858104ca0a0402b46a387961db43b2805109da11b475d86a286730f2c0a5876500a2003c29784ed0f0a11b475d86a50f1a101419c90090ba6361219cc00f029614bc1e587850eca0144276846d1d761a943c6840521fa202c19c8be48f1b0144276846d1eaa4454227878b915e22cc1d188ac8f0b1db40a58765001e14bc3b88405089e0ee4351477180a20f2c813871b0eda052c0e483ff08aa10843b887610bca08d411391848ee301440e484210ec2179411a8b248d6f22c445a83c11159))) (q (q (ReplayFast.packedGroup 6 0xc7c29981cb001e18e432c811f1156092c0b289030bb640c40bd81c10a360d8c33187c30f8e3b4c33386d504fe046c16982dd05ee0bcc38886ab11860a4c7fa41658166175c31c808f013a0144299800f0a5e059423a84ef087609c42024165813a023c50e8051063e23ec31c800f0a5e13b447e84470dd6110423e842311ee116c1e088f2823f023c04e823b040502ce047809d040602cc1b9811f023606ea08fc051063e02cc04e80c90fbe02ac007811f0b26064c0b286ab008621d448182670b55047e028831f0166027406780c9001e23644b88051063e02cc832890706ba027406788f701921f7c0e38517011e14bc2c286590ad602ac007845b08ae23cc20288f5085223f427b82f9078e132c47d8139101102ce028831f0166241c8048189013902ce0078639011e0274297847c811f0274028831f011e23ec08f816911ee00ec059864f120e06d409d88d9028e17346468c830ada0f04480845b11e506d6028831f0166193c483808f11f606d44cc85cd0086064c46c41b5816601443278169063e23dc04e8207036a375c48390ff0ada131c480420781660144327831f02d223dc08f8c8d03760dcc87f40b38b8a014418f816911ee023c04e80ab0a66003c0e289070bc204ec1b78163026e1aac10386a903ea131c3ef80b310e9081e028831f013a05a40e28907011e23ec47b85110156003c45580d521fe0d8433187c50e8e0e1c22e88f2838b01440078655211a282a0b4c051063e023c04e8533087605a20dec1cb1a7e0b6208fc051063e023c299811f02d310a46fb86a282c7072c16c853323e60dbc2ed804305a504ee00780d706da0aba08fc11b013a10ec04e800f0a5e101422c8970815f1b5413f408f80a20c7c04788ab013a02bc22f845d01de04761328550815f014418f80af11ee023c455908d120e0274055800f12e2034c3ef81b501ba04e426388750d5602ce480803d0ada2712057c051063e023c455908d120e196404e80ab001e10ec227845308a211342e584ef11e61f7c48088f502f623f40e3826b09ee0d8c28d80af101202cc4d689c30d3a26840d58a65105e131411340b391ea072c0e4808304da2242057c1c7099600fc294880f1e35023e04e823b011e40c40c4408f84760274028831f011e202405781890c960ddc05940af80a20c7c047880911b208ec04e814b001e0adc0f480af10ea04e418085e901a1023e028831f11b208ec04e814b0292047409f81b50caa023c05984ef057223f489e84af07fd0476028831f11b2052c28e80ae8167014418f8907047602740e5808f09de23f465290ff0ade23dc2288900811f003c297808f08761cfa057c1c91872150463080af1afe150c62a40af80a23194617831f18b6136427688fc813b014418f81cb001e058c0b481b902761aac0bd809d11b204740de8251023d0276057809d087204ec028831f02d21d9445581cb015e02cc22788f3013a003c297844d080e0ee447a84ed08da183c1d188f8827705a43c280b3091a0274057814b00a233cc15b813b037a1db483084370e3506f60578439013904ee0a580510671047e4558bab0622317a059c09d02c602bc028831f001e1fdc09d81bd0416118c16284cf1eaa113c1dc80b311f605ec47a82a311e614540b18051063e003c35584c302d2052c6798c57175630bc62a8a750066019c08183a70ce619a437d86bd1d1605ac2828e9c816702740578533041611c42278051058a3d541dc81630fee05a4007878521be08fc3b28207080202cc42c83a5042502ce02880af013a0b147aa83b921be05a43c281630296047c408880d074e02cc18681a117e902ce679814b03922ef464880b3038a215a200c1630fee05a43c2823f05520274057844f00a20b147aa83b921be06f438d885f124224441d381690f0a00c40a580ff015e109c67980b5178e27821e5c14b00a232cc1868dca8547003c15186aa8417082c04e423fa30608fc40b41bd813a10dc057416982c61d9c0579187015e058c1e5813f037a0e3c1c6844f02d207240fd845300ad0f2e057844f013a058c22984510416015c257855105ea3c041c79172845b00cc74f8e8082d3027413080ae813b058c05781691ec608b404e8140845b02bc0b1844f08a605a46798f6302961d9420083cb091a08b204ec9c10396027409f82d507d3175c74343cb815e072c0b48251087a113c229823b02c6109c0a58051063e1d9420082b711b2276438d42a391f6047c0bd4169815e058c0a5805108a6113c1f481690f3a0a8c21e83cb0c161004129822d19e5100602b8051063e003c3c28ac307ef1aac479803f0fbd0f2e74380ae854705a4057842900a2112c1e587a50c9d05a6057852f08a2161c225842907961e940e585331f160b641f484530296014418f8cf302d21e141fb82b7197a0a8c47441698a5e161c4558169120e24042b78bee87ef33cc057842702960144186876d0f0a187c5fa43cb87d2058c0578453089e015c214814b00a20c7c1ff83cb11fa206448987eb007e469a1f4c163015e114c227805708a2072c0e481bd071a0e3c4b5416382c602bc0e48c91089e11341dc8bda879710a45de83ff10c222dc05687ea8547052c0288533039217f42fd8c9107fe258c2398633038a235a113c10b11f1058e0a580af00a20c7c6798163044e10a41e588fd061a) (ReplayFast.packedGroup 6 0x47e4568803007e1f62065c1cb0195016e0e5805b01970b642eb8e7480b704bc8bc805b047602cc097811f0196016c11d80ab1d8201540288441087610fc25a81890366195429985dd08a6113401a8055001e08842f58397212206640a58fd30c260cfc0438625086a085c19b414b88a6113402a80510396003c0c2846d23da045c3b19001010e085c5c3868316d20adc8e0412f823e032c02d823b01560154028800f039204bc2e9843b087e12d40c48451089a114c0d9855103f644242f58393014a0a9c318831b200210d43ed875511aa085c46188d7111a17e4301412f819635c2072c1cb15ae0394573411f887e12e2072c1cb15ae2bc456040cb8086016c11d80b30a99027606783650d59016e02d848d084e33cc1c281fd20a5023e0e581c904de0a04021822280b733cc21f808f01ca072404e88ab0196016c02b8f9d04f6436408ecb8f1115033e028811e819702ac02a815500a20624228844d08a606cc0bf8171117201643ec831b116e20a41aa83011fa60c8c313409d80aa01440e5800f0392033c065805700b20c04137843b096a12e41b4824f08a211341c58367208e23d40c0806f054e18c42c584351185023e07280510a6604742208451087e114c25c812f222a09942ee8305013a014c047412f80a214cc45588ad11521f64097808f060a00fc401411f871a0e4418d411d83960472072c1cb01ca04761f482d881cb0c1c21f805500a214cc08e84b50972114422684530772039445488db11d623743ee9115019e197c2ee88f10d0a213c182851b08da00d41ed88e281cb315c0e480e4823b10fc62b81c908821144226845307720274072c2b71a1a150c6f0409d80ae0474454408f96120adc563405580a2052c04e808f19e6058c11d8055084e03943c282b702d212344ec811e82d305a4679814b011e03943c282b7013a058c02a84270476014429983d10e36276424b83cb087637da0b4ccf30296023c0728785056e058c04e8055084e08ec02883d502d1039602a844f01c905a64f8811f887e1c6a072c09d02c601540658427023e08ec679808f00a210fc38d8169091a0e140fe820100b203920b4c09d02c6015406580cf001e051c1b481f520a50396047814b00a205a202ac163013a05ec1258247047633cc047805101ca07f45858f150ca61c6c83386e10e4e06d402185d50ba6015478086cb02a21eda0dac59700a214cc06c854d05ea0f543d1848d1cf103960bd808f00a2165c65480e4835b14ec3b041ab88ba47120bdc163013a003c0bd82730dde117c069417b82c6027400781ab01a605ec077826482f702740e2808f02f61db20d5c09d038a023c3b6816301ba05ee0b28cf3011e052c028811f040215441f98169a34e2b4a0b2c883111215b443d4163811e0274297816302ca16243b681c515110596227811f00a20594047411f811e052c02881c9023d05962a18ec121bd058e059809c823f445c64840e58ec214ec86f40d181ca235a064c2b7045902ce00784510e89023e04e808f0406052c028831f01a22364047809d048e02cc08f864d0a66058c3d18043072e0c8c0bd857f1202197c0b2816901921f7c0e380ab0ad606ac43a82e10cc20ad467941ab84aa3c020bdc051063e02740b280c90fbe023c08f816302d2160c47b88fb0a2215fc480856b01561d1c1da8387061d0596028831f011e047c2c188f702c623ec28880d111b215ac04e80ab001e05ec1ad812b035a1b4c3a38387012223ca0b1c051063e023c08f858311ee15fc480865f0166034446c85c50ad60274055800f0ba6240c172816302f6034c0e0851906b61174479905709921e543cf85ed13421dbc21981ab07ea134c352416380a20c7c059811f0ba6240c047857f120219342e2856b001e05a43258f930d55047e028831f01a2236405985c5011e15ac04e8533001e14bc48385e10bba196408f835d008622ac123824b072e0c8c0b180c90c96033c3ef86ab11ee1614322854710ea1a9c17187c904ce28820b1c051063e241c08f88ab01a202cc46c835d0b8a023c2b5809d0156052c007817b06d2146c065866311ee1f1c36a8cf3056e479a068c0b30b8a023c2b5809d0156014418f81cb001e03441be81651206058c7da9031120e05ec08f851b1156198c12587c30f8e1b5413f811b05a60bdc87086aa82cb02cc028831f0baa0594483416381a202cc0478051063e14cc2f185db02c644542be88ab04be24020b1c0b3011e14cc2f185db0c9a034404e8051063e072c00781b502c60b4c06b82f50afe21d41348900836b014418f88f70166023c29985e30bb623ec26080d10b8a15ac04e80ab001e046c0da88f3037605a404841bb8a5e22ac2c4825b0a9221d20b4c08f013a014418f857f0192240413587de81a302cc2e2808f0ad6014418f800f02d2241c2ea890301a213c435581bb011e080c04e41b58a220f041c389f3094d0346028831f016605a448385d512063ed447d84c1013a023c326800f036a1ab40a0820701ae03442be85e90a9d081e05985c5011e15ac04e8051063e003c2c1857f01a624042f488751f22179a0dac00f00a20c7c0bd80b302d2241c2ea89031f6a23ec2e2808f0ad6027405582dd05ee1aac15181b506be22ac0ddc57f1f2624020dac515035a1b4435a876a82d302cc2e2808f0ad60274055814b00a2)) (q (ReplayFast.packedGroup 6 0x114422684530aa205340b49022807f0e3c1c9831a8073113c02a81550396016c01f807d010a0c042f4809d007202a419d844d0772022448887e9129e248444d8083017a05fc0bc885f107245b4282847f015602b418a815e817b0c042f487e91242020c32c81c7001e14bc2038947206e143427b841d12763afc0858035017a20e2044c33b0a66178418085e907a2072c04488f11256246c3f988a5097e020c06284750b5d031602a815502fe05e443488430a2a04ac5338f7e81130cec29985e1060217a41e88055039602242e680c502f2021c2938b6a818b14cc23a80c48113144c32c83b900aa0554007852f11b61f7446e888f097e071c0418f7f105a02240bc841d080e40da062c1cb05fa17340988c628153113401f80850152015201cc03f010a015422680390153065c3a9403980fa14cc02d809d0bc200fc04283010bd20f441dc80a9007211dc23880c5021a03943f087dd074617346d2410d83960bf4478891b05de0e8c6f582b718fd039616481cb0a6617841e8847708e20bf408688db0b9a039415b8c62821b144c32c8ff70e5614cc2f083a3021a0dec6d2410d860a00d41ef40c5839601f4299805b013a17841e8847708e20bf4164803f010a0c042f4805111ba1f8c47a892b0b9a071c3a6892309d209844578c63056e160201cc0a900fa14cc02d809d0bc200fc01c88dd11ea247c49585cd021a0d5c4634039815200fc04283010bd201f402a815500721f843f987df0fce12fc32c8513021a042c3ed87cf064a070c28290408073027401f807d00aa05540e3803911e22514483810d02160d4446b884308a20a0c16f8325010214144ae8a6b018900e605483b900fa14cc02d809d0bc200fc02880390a0a0224090882f14de20dc0728633050620aa090c109021623e4465828301c9022604488e2807302a42898659013a00fc02a81550072236c4718719021618040c7882c807302a428981c7077201f4299805b013a178401f808500aa003c2e6835d08a200e4479890111f212fc1e3810b23ba15ac0c085cb115500e607282830072042408588ca80730c040a98035007204347758899017a20da01cc5130cb2231441584bf065200e2072c5cd03921b1a054c07d0a66016c04e85e1007e021418085e900aa05543f488e5129e248447d81c70cb20d74054893b021a2334085845105be0c9441c89490a0a0316135904281531fa448889210772003c0e482c909fa0e8c054814d113502a632c81c700a2072c0418263064e2e445b28b930c7a0ac204ec03f010a0c042f4807d00b60f4402a80510a66072c007852f03920b6482f871d013a0b4c2e285db04460d3c1c5836f0a8e00d4062904703020a1403785870c621134085858b089605a41fa900116f2048416480e501522442090c7e701062262072c4bd09fa02a4456891b122a15bc34840a988360e8c39e40858aa600fc8bc830480fb016c01f807d010a0e348bc8152810b01442998655010a1e8c17b86ac810b0d2c182407d815200fc18085e900a2445402d83d100aa14cc00781c908a211340a983b901ca0d3c1c7837106ee0a140c3818100de133c08581090b1611c43df81691b862de40bd807d1882150c63c407d839607245ef819b02022e3c042807d1325039622683b9007e0c040548051222a016c02a85330396003c16987a30caa080c21c81bf0932058a054c03f060217a4028805506d63f4c878831b067a0cfc4df844d011f021c0b48b78807f114c01f814b20a6016c02a80510a66072c0078057011e3c041c7839320be0c6c05485e10caa080c21c81bf036902a601f905300ae3c041c7805107260c6c0e5905f04fa095c6b69109011e052c02d83d100aa072432980a9037647e417f8ec1137e16a42268169200204840728b2315962c5424f88e482430f4408f812116f2367c20b81c11236244448c88db06b2173419541c1839217c41ec8b8e8243003c1fb40a980ae003c05480e507ee0a0c6798d8d1b2a259c62940a98d4e22a440388d911e223ac1748353064a15bc2b4403fa0a6016c0288533071a010c17a80cf05f6177c329837b068213ac229805703762c0c08f80a911b6201c01f87dc81531a9c09088170f962074404825d0151048629985df024200fc12e8911122e23cc054c325015104863f48599024231ca0ddc0571182231440287db007e03920dac4e9030d052e73a814b20a6014400780430a8e113422980571e0244241c980a5031318d40c2c16915f9052e02d853308e2414c02881cb001e00d40478e750086151c7809109089a114c1c7839320be029431a81690296178432a8203019631720a5c043090e17ca097cc7f0a7e323a065c5330bc2418c11f405ba0a6016c76080cb025e11440a581850a9a058e1808153006a113422880550392058c0848199032e0f9418085e900a21efc1108397069e05a45bc8f6502f5061602a800f0a5e10dc81284e3096905ee46e88c7203a24943f182df065a0af20b4c2171c81058e2268451060217a40e48753022e0bfc77585ef0c49052e02a8051001e042c8fd846d096a10dc274412f8196016c760805500a2072c00781c908a21134229805724160cc42a6804303f60e3c1c981bf063618d40c3812f08da48d47e0412f80aa06fc00781870a9a010c0528051039242842f584b70ca6138c80082171edd) (q (ReplayFast.packedGroup 6 0x72407b403d807200f4458886d207e2c5c2168b1a807b00e4058881310f600f457f409d80aa002c03e82f107e6072488480910ec609d41c8812d046101f601c803f0396015450f825100762a24005807d013a015c57f409d8072003c29783d508aa0f9c1f683f3080a2c5c5888abd16363e0458f4091871a0e3c8fe8f008077014432a8377007501f60e5803f0072015450f825115120dfc01c803f0396015450f82511512002c03e8381010b14f46e6407d8396094402a811f0fb2115406d81a516f500fe005803900aa01440e5852f0b0a16248048375007606bc126826f007e051402dc5d3057d010640087d7007a21aa01fc0510c160afa01dc00b00a21e62005c15100fa00e402a80510396003c29781c90076002c22d845f08ae0ee406984050082016c25784e9030e060c01f8157067a04243a1819106363e1c1b590d90b1a021202dc00f007214bc22b84050082117c22d89af0b2e003c01c852f080a034c1dc83cf091a01440e582510692193c0c8813d00b6003c01c852f080a0f3c0e5825106920ee4361806f11621e2c3fd82b9181901be01c83cf039613ec5f48ab5021a183a020c0511ef2028a005c07d00aa003c048845500161c0420f806f0b61002e02081cb0016094403e8039012211640c88fdf08aa015400781c9013a061c0378421046a0c6444588930fae227c1818be9069a183a04ec1cb039200fc3a18550812301040e5800b04a201f401c8055001e14bc0e4840500de061c0c1803f0e86065c08580fb0b163bec0c88085868e0e22037c0410396002c128803b091a01f401c805109d208ac23684af06923aec3278a8900de064409e805b97c22af4608805b185101be22e854d00860212005c07d007201540288533001e14bc0e4800b143e02440e282af011e1164075838b030e060420283b9046a18d4084810b09d205a42e09001086a3d9446288cb11aa0edc4464041807601f401c805500a2003c29785850b120dd432984af0082287c22c840509d20272020c0390a5e1614028858906ea194c2e989c101b100ee03e803900a214bc0a382f70076116c062845b08aa1174007809105ee014429981cb039201043a1854b071e03b416a40418072072c1288191027a014402080f10a9e182c54440418072064402a8155001e190443c87d5110621ec422887f04ba15c428883b50da6385201dc07d028e0bdc01c803b00a2072c00781c9008201bc2e281bd1eb602a47f1838f01ae2a243a180ad17a6304407891a4808300e401d81cb001e14bc0e4859b08be115c3a180d3080a0ee487d819101ca04f408b886d0fb21adc45680411571045e01c803b0396183c27d8be9234a03c455a810d88560f6448640e5839643ec01c8b2680df01f40a382f700720144297806f018b161430580d880df01f40a382f7007201440e5813b04a201bc167865515122fbc056c039032202162f4855080df072c01c813b04a2015402884f5037a3f8c037838f151203ec0c88c2880fb046c01c805500a2072c0d78137036204e40a880ad072600fc2cd808520ca02a41288a89018a375c01c81cb04a22a241bd810d0c2e0aac30780e517c20ae403e40e58a860e02062c1cb04a200e401d8051001e14bc22a84051bae0dec8e3854b23be03145f08d6b1b0235dc3378d7a810b00e402a80510a66072c29781c90b8a178432a84df0b12482c82a89bf0aa2115431a816917da01544df8085010e2de2042c52f001e00e42028055137e00ec0e48109021605cc77d808503a2020c04481cf171e3d941bc8d32815b00e409c8055036204dc0d780510a66072c12680ad0bc22c9c32a40ad80aa06bc09b813902a2072c0e48743036209340289065015a33cc062c0c501ca375c086829b07020ae457f820110e5043645f8d5f1151039601c803b001e14bc54486c30622116c22b88bf116222d435b8405085e173471840c5807200ec007852f018a2a243618457080a1da415c8bf2818b072455e8c2917a62ffc10082b910e502f60e4823506221de408e40ad8072015402881cb0a5e06c435c40a98072014429785890b0a41947ad40a380aa003c2d8409d9dbe061a047c03f00720d9c37782ae807f014401f407d80721b0c5f7405b942e302201cc44f00b600e474381c90cf601f40e482350072003c226910e80fb00e402a8451089a114c0d2808e8073113c02d8e87008600e402a805103963b04228844d08a6015c051809d032e10dc21f907b087a193c12885511e0244241c7831b0f7e05a480080a900fa047a054caa9161e103c58c40a3889e016c743845300ae1144281409d813a3a1c2278ec100720144051810f0f7e02a41ca84af091502a6243900f0965028e02a844f00b60274743845300ae114402180390a66072c0e490a10aa2411c78084b3071e11cc16a8173027d0276227805b00720154007852f028205cc8128e870086113c02d803900aa05040a281930baa3bc41e8844b08a2108a044c88f112222541418df481071f6c4468083118d016e74381c901121c0402d82ff0212114422684531f1208d404381691e5d02260858e8700a2003c0e48451089a114c76080a3046a021c7f685b302d1016e02a811703320144299805b0c6a1702042c88110fa1f54441887f038e0b2a03eccf317da090c6e6405b80aa045c0cc80510c623e1c380800f0392) (ReplayFast.packedGroup 6 0xc0401c83cf08ae00f401a805502aa0144007852f01560354069826f06e603741cb856b0b0a361419181992012094c2f5806f0c5e197c4e287e10fca1fc43e787e90a0e070c0c686cd205d010601f80390082010c1f98460808700e4020852f008616242c28375066600fa021c041001e00e42978405007a00fc01d81cb07e6205423080f501de2de41289037115d010600780390a5e101401e803f0076072422d845f05d6165c02783b9029a22bc05284fe807b00ec0e4807b007a010422f8597009e08d419a403d807e0fcc0f5805b006a002c01c800f0a5e115c22c8d85007a02ac06a80d30dde15ac2c2825300de27143f087e500861fa2037c03f07e600d401c891512662524021c3870e3e037a01ec457007e07ac01c81cb0a5e010c01f83f308b2015c22b81eb00f600ec01c80510a5e072445c87d90b12014c1a7838b0462222c03f88290212229c1f0806f151200f43278191208e281409e406f80761f640e38277007e00d401c89c50ad2064416f84f91151014e01c84570a5e162422c803b0fb222e401f8035001601440df865503222a244e2404180a600fc01d8039039614bc02088af00de03e4077804280fb0c84128406f80f6072411a803900aa014400780870f7e24a403780d302e205cc7a188f480df407401d88af001600e40e4908f084a0c62029c40b0082003c01c852f080a00fc029846107de3d92029c52f081601040078039080a11741dc8f6480870944190824c808301ec01f800b00aa014400781c9046a05a431a87bf067e0e2c043818101de06fa01fc07d0b2e01f42b5800b0072015402881cb001e14bc0e485890b0a4024020920b0e3a09bc01f80ab1e020e4402180cf05f636142a6845d00a605340d240538a9a0fb422e800f007214bc6c284050b8a01440e482310c6a05a4807805301063d940448811124a1f8c49382631f25014e0508336808301f40d5803f00fa01bc0478055007214bc2c4800b211e003c2c2837500a2072c907831b030e41540e480530082115420281a509d20c6431a8d79084a05a47b7408f839600e4297807d0b0a16241ba806f20aa483c02a80510aa211540d2818880df01bc01c800f00fa0564028852f0b121614804837500aa0724047805308aa41142a78043072e424411a862f02d207440cc8086811f154422a807d02b2014401c852f0b1216148048375001e0724822854f00860e5c84882350c5e0612037c07d02b202ac2b588830faa27143ea888300a6115443c841500de010203ec03900aa01440e5800f0a5e01f404885511952117422a8405013a0944047908d01a606cc37790c30726069431a816920023d945ce81d102c90276007803900fa02442a8845d057e00fc02d803b0016014443680d5207e2bfc544803d0c9e094c305819101962aba048c07d007e0994048845d0139024601d88b9001600e402a815500a2003c04887d901aa06fc32a884b03222a244d288be80fb00fc02d803b007201540e5800f0a5e07242c7845b08be115c2cd804f0772101445880d5023e2bfc504806f0712069444581fd017a0c62037c00f03921cb2027c45f007201540e5800f04a2131c0d980d2807b002c01c800f01c62a2201dc03b001e08ec01c80d501de080c0e280b3007e028a01dc23b00722c9c01e803f009e2bfc02d803b070201f4037820119e501f601f800b007201f404e8191012206fa04ec45f04f615340218f0080fb154422f805280df002c01c800f0a5e117422a8191080a06fc048807c8077013c01d405b80721ed2027c03d007e00e411d8b27001601441888bab009e2a24831864f0caa0e341c783711e02016c11f404f862200f401c823b164e003c297845b08ae10141dc806e807f002c0a983050b2100f601c823b164e0154007852f03920fcc01f845f08ae0bac02b8405102a07f40a68149034a00f41888346807f00e411c83f304762c9c00580510aa2153401f8459009e028c07a864f04a6182c7d880cb17560c4404e403f87e615440fe854d007208e411d8b270016014402b8149007a2a241888be90c9e195412985eb07160ecc0ad8b62807b00e411d8b27001600ec0c8819f18be33cc01d8029007208ec59382ab01fe128201dc03904762c9c5f7400b807e165c00780390a5e00fc22b840500aa117c50f800b08b6015c1dc81cb0392094401e803b00a602a42cd872d071102a61888ab4807700f401c8055007e117c50f800f0a5e115c202845b079e072c12883490076002c02b827d1e020bd417d80cf0d8603441418b6711ed00f601c8055007e117c50f800f0a5e115c202845b079e072c12883490076002c02b83b900a214cc0e480a9034a00f42a3827d1e020bd417d8391019e2dec31a9001010616f4546859901b62b8201ec03900aa00fc22f8a1f03960944007852f08ae1014005845b00ae0f3c0298abd162e2c6c01e842d0fc902a601f845f001e115c0e4852504f200fa03ec03d0fa900fe005803f007601f4051c03908b211740e581c90aa2153413d8043044603bc07a825115123ec404ec051039237340b482ff0f7e044203ec03f0076002c01c805500a2072c007852f0d4e287c1288a8900fa0bc422a83e707da0fcc2028349013a028c0c8803d03621f943ea87d90fe61f2c3f6905104b6145c1b082ed0f0215a476983230c860c6c18587de8147))))) (q (q (q (ReplayFast.packedGroup 6 0x341a0c5d029031507d60058cf683db00745a741eb9a5614e469441d58a7a386a0e8c01f1b39073e29e8c78839714f46f241c9820a11dc2328714838f007c30c41c3873a004a005c03f001506762a18be68287067c0a141898a822e6a005c00b018314f45bc400b8312002c06081a680170624005801b00c600cc082855900ea40a40ce839d021206ca0dfc39d0a8606fa04cc7270e9e02620e0c53d1c4506ae27085a70cd5069e29e8dc283171d4439481050133026407341898a86002c0198559073a062c0c48be717ca2cac081801b021219cc5f986e10df60ae44ba8e4f04022fc408c8ab4831706242a1800b035607040c581a716de2a845bb810302f21cbc5bd41a7838215641ce81090036070c2d38d8d15f637240818201034d062e0058543035607042ac839d021206240198105038e2dbc5508b7f040225940c541c7820a002c2a181ab038215641ce81090066006c4be86e10df603c42cf89bb038e080429e89751ba1071e5819083160107062ac839d0212062476e84770382070c2d3859f038b15046e341c38ab203c20e0c10503822dbc5bf817500fe2cea0e0c01b20521d4407381b38a7a37420d5c189073a361c0b88103035606cc6ce80331b4210c433e89e0835744441ce81b30ab20e740d581bf821236920dec53d1b3d06ee3978da0836b11dc76e41b381da06c62a08da283571d4439481050ebe3cac073843107aa11dc3808da0834f0ae407941a5893e1a7a0cec4951f55066e24a8f8e833314f45874193804a00ac55b416580ce4412005c03f001504ae2a08c0a8017061c005801b002e05c490c8aa08017061c5b081891e2a0594082800b0a860644095818f8a82063a0c8caf51b4205e45f3418f96022fc40bc8dd4801705940c38b610ab20e74005802b055a48640c6cbf10a7e2f9a005c239084e4864840839d0ab20ab45b08189020a19b474286651d3635d43708f1501ee062408281e70016183c6d28be703e615cc06182a90cae3152005c48d08f62fc46ed8dd51cf60b0c23382a918c211dc005417d804a05f20c5c6e112e9062603180671655061e29e8dac8307150c0c141858a7a303a0c1c53d1c19060629e8c1c82ff150c707417ba31236620bbc5431c2505a62a08e1082cb15641ce8169055a03e40b28b61073a156407b82ad214e36340bb8541183d05de081806702ee1b848ad8dc882ef00ac0bb4179840225948bf41778ce6259400f801b154e48645c64173a22612c20b8c01f00362dc20b4c559073a0ab407c81691e2a15047224169873a156415681658a8238d20b1c065003627ba0afc2430b29056e2678f8a829b272c0a691de82b301945a440a98b3a02a20abc069085a00b40a940a98bd602a20a9c4891cc23bec1ea840b1cbd053624686f0829741641688faf1ece12c20a2c7a70ac1050626a89ee807300e44f7413f88923fbc2a48a32827b278478489ee80b712bc02d413b857600a4525404d8b4a013209cce591cb6191c2aa80331d02419c154823b0db6275c2c640cf8b4a033a09bc489070618d4696413187e22d6a027d21907c6013a026c4ab0c19002e005804c8257002c314412180161aba08fc00b1ded04760058534822f002c4cf41158016147a088c00b075504360058ef88217002c8d6410980163b9a07dc00b0dad03e600586b281ef002c11b40f18016062a077c00b1cb903b60058fbe81d7002c7a340e580163d12071c00b1379037e00581a681bb002c3c440d980160aca06bc00b1461004e005801281ab002c29b40d380160e7c77384871396184469640d18eee459a067c4ef0cd5032e1f18e60818b40647828e82801310ac00440bd8a823392059c53d19c502c60ea8a4a815b279436e4057805619c2021c0570086084466b40a98bba177c84690590969015600a8674808701540218cd700ae02961528489225d028e24b82b7052d0226005839902a2004c2448efb136a04541a1800e809f002c1cc859d0bd61b5c0bb8553071a0bd417d85dd0af6403c30486548087022402a804f008632846708cc321f2027490c8cd2809f013c64a40a1812a25ca027c08900aa3b74244804e811333840508088813b41fc04e40a180ae328456a8025198601546508043014207f44ba86e10e4e027470c8cd281430154650804303c60a3479a86f51cb6027466983e319da0eea04ec4a30133324c79540918862090c1c2408f9dde324c0f6408995aa32546508201004a010c6708055198625d436f86f91e6a0a5466f8e6107aa333c1f18cd280fb0ae45258673051a1b8403e81e2810f087c793845f1ae5020e03f8151075901fe019849501ce3a3c3a483d51cb22d6c03ec1fd12e901be005868080b7002c2d2839f05a227d42f084ef0c2a14da02cc1511ffd015e66f853919b5014e0fe8f3e80873364021805280ab010c66640539af23332028c02b22c5013e2a08cde808714ec66d404185a233d201fc00b0f6500f620583d5130500ee24689cc807328ec33c400f81320672005c00b001e00e401f804108aa116402c803d00aa07245bc8ed7137d00e601f804108aa116402c845700760144005800f0c6a00e41378275147d00e6028800b001e18d401f804108aa116402b80590602115c01d8039039614bc0e48397046601f451f400f8082072c1c5920f00a5002e01f804108aa116402b800b00b2) (ReplayFast.packedGroup 6 0x4f20bbc10301fa2eb20b4c07f001e05a4045819c82d3150c6bc8c0281432ebc29d8bb4812314ec5f6400f801e01fc050815d02d2169c10080911af2150c0dd4169801601fc00780a102ba35e439782011b76366c2188f751d2e42e20aecd7901350286050800f00fe002c07e8d7902d208040bb815d0e5e05fc79183d282bb019c0158243085e05747ba41779af203f41118f2318b105a607e816882bb1b8434d8e6b018605747eb416995ee3c8c56140a180fe003c6bc8169014105ce6f3853b1bfd05a603381790e5e0644069c53b1b9902866bc80670e5e110c0c840919eea0244370848d1cd611d42678fd6812b0eec2418011818a115c787400f80fe002c0da8181001e006c00f8103006a019c0aa8d79002210b4050809501a6068415b8fcd0922075c79686e10e4e1a6c90689c909a1034e6bc8c7f01a6150463e4095885a02540e740119af2007c0aa8173014205a408682392102004421384ab1c4e187c63f41699af2384c069816882e735e400f802b057205cc11f823908a635cc84981fd029225d437086b10a7a288c63c41739af23c8c11f400f80fe06d40c08067020600ac0d2823b1af200ac03381030cda1be40aa817702e614ec1269081091a12ac0078c7e849b35e463b8e131f1a034c708417382e636b4255908082ef35e479181510ece12bc0bb423b80ce040c01580b18cca396415c80b112e902560818094842710bc30f41f5899e1e920d2c42d027905ce03381030056199472c866d0df20e7c0d2800f1f1a43dc246908102e506960d2872f18bd069601580670206199472c915b18c500462d38010830301fc00581a5003e06020d2c1b500fe002c0fa802b00ce040c33686f902aa002c05081a501a6084a0d2cc59034a36fa0fac155014207d4246800f18b108d61cf865a842731647c68dbc83eb42046d441b580fe35e405941819af2366a07ac4ad1cad02ce8bd8d8681430e7c009807907e603d44b9407f80fe060403f80b3002e028455a40e1803e0382050c07f0166007c00580a081e3300429c8bfc81432f9c40a8edd081611dc4d883f11cc207d204ac1a1218d01fe03f80b3002e2bec00580b300fe025400f8d9d1b6e0284216801b16ee03c46e2839901da48b2078c3990c3e093462d40a1816601fc00f8d9d243236aa04acd8d00ff02cc078807f09ae1bfc000842d1d2208d400582130732005c0aa80a1036a025432d8b028143028457f41b5822e318a04ac39900160252050c4d70dfe002c62f839902aa025600980a100f101fe00580b301e2084c11d807f073202cc00580950cb636fa04ac01715f2001424a81bf036a119a03fc0170036000c1cc8dbb15f22dd4218861f18b2004c03f83d512e6025440a424d8026028640a83f1014108ee0058d8a8427005c00f80050002084c21684d7213a3a54246815515ea31540a887f71cad084e00f8d9a83a720549098edc837f1d4437e87491cb200044ba81d31e6903c6109823b016603c40df824b9e1e484c1dd41bf802e007c1238af481e3155400b801f000a3664078811f0b4606fc23b8edd15ed06fe26b84691cfa06fa109c213016508ee11d80b2848f0fac51c423f803e366211dc213046a005c00f82379b5e368490c8afe846b26143998e5903ae3dd2109c00b002e007c29e8e2d1632486470b40b38166069a0e1c55501e102ce05981c300160414109806b20521cec3a8823522fa10ac2a0853d0ee6308c610848d1f9108d6109806b0066135c0cd853d1849070e00581c30165082e08284d7203d0346218824301a1070e08290bf0e7603a4216917c816702cc0d341858a722fc2059c0b30016084c0c2819d0416070a116c543180902ce015800b045a08d40e1853d020a019c01586750e7626141cd81050cda3a140598dcd0e8203b46e742359c3208ce0058226845b00ac1168da90463129423b8efb0816157a116c223020a019c01586750e7636b47348d98844f150c6cd42238a86382a110c2a91cf5084e29e8c16841748640be41f58a82306a0e1c4a508ee0eea0dfcd891b62420c6d940b3816606ce2a08e208357104c2af40b3873603b46d0400f856e158a005c0f90016003c67f400b8016081422683d68017002c2a1800f016606ac656418b8a8606f2007c03f001d05d66578f15196d059e1ef872b0da1003e0b3800f022a32420b3c10b022a059c083800f1955059e060816702ea062c0d98061083106ce1028427003600cc4f084950ab2082c0d9418b82ea08140b3818b00c206720c5c01b084e00cc4f084950ab206fa0bac00f0dcd059e08a81671c32003c65741739b6203b46d74167801e150c0e180771959020e31b8c3c80eb01d4009400f8216084c0ef800f00162f2a007c2130ab2082c007407f8862090c4f88eb70552195a007c18b042605cc0fa8103001605540e18b4f1a0e005456c800f1872059c6498174801f0ae424a815100fe020c4cd84770686003c77d418b842615640ca81f502e6084c00582110ab2082c0058d070206062a10bcbcf003a2ca2109c00b1fe105ce0b9800b03db386467d417382e6002c8538cfa82e705cc0058cf882e7002c0f681f50126002c109810302aa05ca109ccfb1e2a340a108c06300ce2ca20b9cbcb19f62d3c61c850f05520ae468385a302e5082e2d180f0840f2d3c00a8ad8840700545ae41fb8cb6)) (q (ReplayFast.packedGroup 6 0x65c0f1419d8a76391a092d2250249057e0f1846f03c904960ce81ff010604940af87131b0d06760ff8083024a057c062819b9bd214e46f2415f805603fc034815f0e2601f46d2415f805603fc33886e100d2215c146819b0452057a0cdcfa90a15065e0fe8fc482bf03147114125a44a04948bd413b853a078a092c1ff005603fc33886fb0dc201a4041853b1ba20adc01580ff0cca3aa48cb81cd02763d24772850b064a2a3c11e824105ce14fc24e408383fe020c0258bcb00d207fc01581250106012c2d3815f0956268c79186e9032e30ec621902d020610bc12180510efe15e20cbc9a30dd201a4015804b01fa068433486970332344c0cb92171a410666034802b085e44320cbc9a30dd203f402582b7032d057e0ff8083009606640cd815f1af2348a0cdcd791a15057e0ff8083024a06640af804b0b4e118c1df819d0dd213943ad415f809601a46bc8d0b02be34820ccc1ff0106012c0cc819a833b01a415c810300a2340a0cdcf230c6d06660ff81250106012c03481991a2e057c6a341998586066c0cbc0690a7601446a041258e5e020e9128082816301a46f58c671bce1c3c161842f04861a84028812503a1020e041819919ee1c4c8734083810606646bf81971afe0672041c199036602c40ff80691e4635fc04182b701fe01442da40b19e4601a40ff8d7f0a8602c463f8e2702bf090c2dc40b180d200ac05880ff18f63204424815e8367093c680853b19f2165c0d9424f83323c8c03481ff0a7a093c01580b101fe3172127cdd10a7635fc6d240ad885e090c056915a82473f5c2908733024645820c7c18f2151092e3648c668333092c90b8198849b01a40288172849700440cc40c58b2e031211fc06500d22caa11dc06917cd08e666380fd18d908de63380fd197d08ce701853b1bd508b6713853b1c9108ae26d89eb061a1cdc37c87ab20ed07fe0f98df122aa022c6a641f381163fc429e808b1ea5074601589fe8397167489041658056059204ec107013905c60b890d482b301ac0ac41bf89ce1a520dec26f0c7d012e0e6804a800f01ac73389ef0e6e1afc37c80068367485c38980c4835345546a6419b81fe1b3a0ccc1bb1f05065e73f8bd0831f11547a84189887a08aa095c06b020a04aa0c0c3c508ee42c20bcc0250461059e08090e882a310ac0a94139816a366a04dc107011d012e0c5804b013604b60398120819314f471f409b8192026c025812d1af2012c064809b025a0e7c0778170825b005c00d81d115f60e6476e80ef09120622064c0c91af2026c0d340c98a86032409686e90272040c0e541398066002c6cd806b02fe14f43978e1e80c7018c5ba412d8096060c06ec3e70dd9032666a809b8dd2012c055809b0036005c06480dd0732074c715801281bb026c00f81bc8193026c00d801f00160374025409b81921ba404d822d025a135c0358399020a04e4019902903361cec29e81811b9a196c2a08e4a827304e480d848d1cc6061a096c09b073203b4374822d00d6041409690290e7614f40c08dcc825b026c374822d025a04e601281d304962bda096c06b020a19d439d84d700d60fec2058f0f030d026e06486e9046601ac26b809b0066406c0cd853d091a04b42a181b31f92388a096c10500d640a439d818101cf14f42a18e1e813708cc374806b020a060c12391010cea009404d406f8b3e01ba064c04b0192007c00d8d8701ae2dba070cda30a72367a06ecd9b01ae2dd2064c00b0dd2012c6c5854309ae01ac0828d8701ae2dbc0648d89006606ac6c740c9a4323b445798427004a27ba05ac53b1b71012e025800f002e02d4060c53d157502d60708edd09120962007c04b001e1ba405a80e30181030e29e8c5c8183006c06040b58096003c37480b50036007c5b880eb1b3902d60258017003e0664005800f0dd2012c00f80b51376030c00d8b711b36369421680dd18aa125c0eb80c881bb065c00f8005000600040f38151136a04b423b828d1d2612344c88e570552067c14389ff0dea075c09c860e8187118c1df801b003e00140f385c5037e0ae424a80e720c211ac23b84cf16e2065c18b8f87136a417c8fc84bb1b42239c07640b5816a012c00b801b001e1ba40618e1915ed030e1cc921901b22dca05ac04b001e1ba411f805781ba05c2027cc1f0a723072025c419009e062c4dd800b001e012c6bc81a6809700ac1d08399020e012c05a80e900d210b4390867120061994370848f092614f474d80570486374432d8dcc80af00ac4c381f301860ad40b381a88097041c24a80990572041c01585f50dc21bec3c8897503e63cd474585d103fe090414886590626012c3ba8efc809f062c11689bb009e38646bc8daa809f01a4007810700ae1b8437d8237030e48641cc81e702f2013c32d818e82f32c0c0bc8dd701da44ea11bc10700560e841cc85f5057247944ba915b21063a2c0f9829103fe08041208313009608dc3ba80ed152a3bf2116c00b01d1088e1ea8720816b0adc05a41cf803e361a0ddc53d242a373a0dacc5d0a7631520d2c53d0a82373a05ac101092e02d20c8cbf70a762ff20c0c42b22f905a621589ee825719d439d917c817f123405f407f885e1b62007c1690066003c03f818100d635e42a1812a8303003c03f800b030104ae0958d79073e03b40a68c08830335e4116417f8856) (q (ReplayFast.packedGroup 6 0xc7c2f286c5145102d600780770806138c0f9842123f640942958473021e057a008c11b05b206e4008408b9be207ca029c0f9001d0046128860f0b8a014c0088cac801f022c0078d9b001e02d2089c79b1d5a3cfc24389cb0c22076a07fccbd1bb203f48b240f5886e0f9c1e640eb83163fc202cc0ff00ce0c3402c40c580ce0c341e440b9a1ce02c63678d0a80b300a44fb4057825e0312007d225011602c4043800e80a737ac65f8de71ab60b0c8af401182260684512400f8022015c05891b10162014c397801100b2003c0b9804b1795003e00880b901d61ba407a801f001e353207acc3919ce084c68140b982e20042058c1350172004479180f501622ada07ac01908f102e679180b9026a00440588af4817302e402980111e4603d400c8af281eb006407a8ac300322b4c109872f15fd03d6919801915c902e6029801101d63d3c0cb4053a44a03d4029818f0172004402984ad23be056c5f340b980a606240c78087031237c40c4801100a612b40c8819b1316067486f8d87000a000c0008cad1b4a369c15c80b8833b004402984ad23be0064590419ba3be065e0cb8199810600545b8419780320074555419180222b9400c8d4c831303d40c44059895a016207ac053095a420202cc0f51322083c02c418980a6063c09ac01105ae01fe57a801719f1014e09a808700a601fc0088aaf003202545d7413580a601fc0088135174e007c90c8bae80ff025403f808700fe014c918818c82b7006429f8abe80ff04d490c8053002200140ad80eb0dd206240b9807f179e2f345eb8bd5061a3a2c1d886fb1cd6151203fc01f181a01fc5fb4189a36204d20b9cbc9003e2f620adc217003e187209ac0530022022c09a8ab1003e2ada09ac01700322f3a05cc4db1d1639dc1ee86fb017239ac4f5412f8032007455140c5960e00545c1405380a6021c06241238a723772069c0d31626007455640d3802a00645c940c580a6004404a81f90163006491880e081072a8400e8af480a7004402980831876007c00b8c670e2e2b12041c0831872005c05880c50e2e2b3a062c00500020ae40eb81d9132a25d2041cc39003e005c0418ad124323202041c083003e006c0458c4918fe2cf463d8445085e1ce43744083810602c600f8c5480ff0adc00281d703b2265428540538022014c70c8057839e33da029c0530022022c02b8d09000605c407586e903420c3426d807f0bfe0aec2178d4680af007c05880571c5102c600f8003016203ac37481a1061a136c03f85ff057610bc71340b1803e006c5c880578576015a029c05301071c4c06240538022014c0588d8719f20adc02bc0031b4e015c04140b18022007c8b440838dd201fe0d08051861a0142029c01100a601fc6ad8d0b002e46c4583407f803e006467491b115b5014e008805300fe020c05882bb0382348a058c00302e203ac37490df034221241ee40839b4a004405880eb010502c615d8011000a0004374831f0372437c0d08f4914521bd47f18f171d5228b451585c70269020e8d881be80ff00441cd82d9022633ac00d8b6501b21ba418f81b921be01fa029c053002101fe0d08a2880a7007c001817119ce3424683844505761ba40d0911700a3136c1ee4011802201447918bb50022014429c8bb91afe14ec5d740518022014438980ac80a3004404181ff00a201fc0ff808300a600440c8405380a63f12056c18517d90146028807f812208ea028c1251c022fda008c01100a212ac2d3806903fe01fc21782430f4a133c0f183fc80ff0044028807f0e5e3c8c643853b033101fe02884ab0022169c0ff807f044207d4091407f80a2485c008872f02e607fc008872f00d2079c2dc80d30c1d014611e80110b4e07fc02880b11afe02b403f812f02063c8c7a78c368163022c058412f9c0e31cc0ad8188816301440cb8f23025d01fe034802b0cea08b439d80b100fe32242068c7e832f014404580ad847a07fc05680ff046502b601586710dc208b487b81b31bd5014611e801103fe01446bf80ad1e46065c1258103033614ec7a78c3283373d3c61a4197805619c4370824b22b6317a056c11b047a004404181ff015a03fc0cb8f4f0a7608da0cbcf4f047102b61618069005601f41264051811601447919143032d01460ff82c3047a020c028808b01fe066a028c08b005619c4370806900a209340ce80ac847b1cbc008422998ba14e46304011a44a0042110c243085e01a4015867100a21df42bc41e38b5a1ccc31c8e59044217820cccf23242e31ea0c4c24300563f5c2908733033e39644e38e98816300ac03486690d2e01440cc82a9033e3a62056c1e31c4d00467918189016207fc0088c7318ea31bc217824313be1df4735807f081631b4364853918ce3c3463840118452062405881ff002235fc63d8c7f015a3202008c229016200440cb4229831202c40ff8c8b0a76321c0568c88831348940c441b59e4631520cdce010335062605881890e263c8c0da4189816208a40c480c5032d08a679180b12285078e8f28f3312e9065e63e853918f102c691280b0824b3f140fe81e3051a215a058c125010607fc0cb80b1045235e40b942298056090c114805303dd08a63708e6b10923f5a0e8c55d00fd06ce29d83a1049a0b0c70140b183fe04940cb811b1c02022c058419783fe01a442b828d0106) (ReplayFast.packedGroup 6 0x36ac5bb8dc51b6e0c34081801b0856136c2a089ef000e371c0138c5b01122bea011ccff0013086c01180e10052068c01191af09e602ac0f3831f00da00242b582491fba1ba4154804113761364082830d051641cc1ee8a570df60d7c12286c10e9e1bcc0b58a030cfe140425e8541090100260d18023235e01b418f80290dd2041426c8041001236446c38d891b162dbc215816f02c6150462980271b260224579404180d6018a004c30d09b2041427980090082026c6cc8b730242006c0408c57024e028436081291ae9028637d8e73051636c415480a8810313640829059019a031c2ec8977091a27f44fc874b0102451a04dc5c5020a026c5bd80a10a8216745be409b861a136408280ab03ce006c0ce81670df61eb485a828b0c0e1814147835d058e1c1c382853d0daa1c0c13f862b141d01066cd85410f0636f2004c30d09b2041402080091b5e36cc291863b0ace1234530814718ad0026004809b0036005c5bf8197154100266d080091b49026e186819d0df642d4146812b1bae065c04d802715fd04ae18684d9020a10ac4ce87091dfe1cdc35f81c8808336a46dd81891b7d00a60d18023235e01b46d38db5197a37046cb8b81020a135c035801b02ce31940208fdd146e0aa46ef84951f1e395435d80270ea2469c37e8089005101066e0816718ca3764215812b1fb6009c6ef8041160901b618f84f300da035c00990df193223fa011c1a30336044408584f3063a04fc3748035063e33dc6848b4f1a0633f456c814b220200540118c388337068c0d986e9033633ea0d9c1a31a1233dc6838cfb1922125404c90c920e5051e8328651059a051a0d6c0991a4d02de0d681af016d06b60ee8a4906de02da0d1c0730343048407540b780e61a2405b419d80d639ac3a78d75078627aa0cdc0991a1233dc7ee8a37055241d461c41979fb610ac2a181d31b41052e374830d0296193c530863b1a0d053e010814e8073135401c4191873e01d20c7c21117762d120c4c1070311063669d8d450ef62d7a050c42b0141062e032801513dd053e030814e83131364186918c83033bfc23b8b468137125404d4177805a10c44f040b5816a129204cc0eb0132340a0a2c497020213540a289f882eb1ca439d82da82e7080c571403d80ca121477d803d0e0105461549226829f00540a7409982a2339c6808033013233f4215817302ea2f2c12192110efa03442bb873303a105d60968c9082e701ac29c81531a09059634b8e9b0e461ccc16d41519a0203f40a8821515b1054604c8cfd0732054403580650dd203645a74151804e05420b0c4970301056e2988a0282ab040c0838c9700ee048209ac495011d04be23b8a02813333dc04c810f09123a245a78d7f19fe041c10a8d2f15b204dc01380151a0e12540478061235e2f2a08dc2d10151026667b8ce71a06002c684810f026e341c15c8d7f19fe041c24a80990e1503fe07f8d42821f03f468040ff8a72352207ec5391a0903d62448e8881e710c40338f5e81c338640c5403980d2008401c40dda232440205fc0651541021e0078cff001e069a01ad219010e02e40439219006a33f42a18d9b006b486404380bf01ea03cc01a839b01b2041c2a18d09169e420426a8065081e123450c40bf810e003c8a980f4806b021c06e80f5017e038401a804b01162f2a01ac02b01fa041c1cd80d9009600d40348171169e083433a840f084e437207ec087001e012c67f40f5810e03d407980dd001e0e6c06c810d01be017c6ce8da702e22f9c08384d5005645dc84040f581ba021c0258cf881bb46c406e853b0a86021c67740f3817e038604386e881bb46c46a640bfa43202fa062c02b01e63ccc52540bf81ba02fc06240dd8a8602fc6cd40c5810e33f205fd219048e021c00780bf001e454a05fc1d51a3902d61d7855e812b1bf433b8094814302fc1154095a26a25d2028c06b00a1022e1cd80de80b3040c3ac405380ca2dc2026c53b1a35003e06e800e805337747278d0880230c24070400f9e4600440078029147a03dc78a804d031900a604a8029002202d45df853b178900a604a801117ca004478a8029181214ec6104029802205dc04582d900a602840f98087002217d40aa831f17ce2ad45f9830d0bea18ec7a4802914021bec0b08a3480a7004400780f917e900460078a3d002100a615d863b1452419452e40118052004402c80c5001e014c256853f23be32e2062c0b5185d014e27180770a5a4092014c08b0022014c0aa831f00b203147918c530b4a3c8c0aa84ab0052003c78a825108c6040c2e28f15077e311c62f8c650056090c1868e7714aa289c15481a30bc212a431c875d0f0e03d488881650efe14ec371857481eb007401f8b3a818b3c8c02c805302aa0c7c78a808b00220b643648251188e318c62f8c650572090c1868a5280b306d4008c00f01ea0042014cfe7036e0dbc2f04011823602d40088cbb00a6022c0088da51b2a03f403380291e2a016433986e11aae031487b8e4c80b300740978b7e80230efc78a80530116046c05a801105b2094402c8cab063e0aec64d80ff035a294a07fc24302e90166045811b016a00a40298f1500ce03f408786730dc201646a5829b1dc9016615d805901fe3562087c1a11e2a014c045811b016a004400e811b05b202d409781b9021d04be01f800e821f)))) (q (q (ReplayFast.packedGroup 6 0x3424894832e80cf016c0008cfc80b7019c028405980b2000467f4059804200b40288009000a00fc1cc80d90dd2000404c8117023e3ae421684d712de03fa004c05107320164033805b004200040048d3080b3014403383990042000406c805919f9019e010800100e2026202dc10301b21ba2004c0690011014600082070002014402d8cff004210b4034802d0002041c334873507ea05040c6405b8002016c0838cfe80b700840288069005a0004334873500b62d5400d8d3c80b70084016805100d2199472d80010d260e640fd809880b3082c3744051800233f4000870d000233fc010800102aa00b404c8557026a340468386e501f9013621689ec803710b43bd40179b7a44bc6df400181d608540004009805a19d40ba40018012005c0608001038e0022000c021003610b40048017000600040a981f68037002400d801703ee14f40268b18801300244dd401f884e08146f7400988320694004853d0a8635fc6cf4009834a007c01085430012041c6ce8489168e04546db400980420694004803b82ae03aa004c53d1b8603ac29e8021034a007c004802d1b7201dc08e85571ba2065432e90d316f100260d280090a7a00841df8db91b9a00ec24a84971ba2046c62e403b886200b40bb8e9300c211dc7448b78801314f40048db8807301845ba401f937600e400b80c10072008401d8017003e2be403f815703ed013607a8aa88077005c00d801f00fe2a842a080f5160100e620c802100b61ba404480390a8600b4816873b020600ec028804d1b4e088c788403b873e040c01d805901da021202cc02d00ce053201dcd9b0076047c6dd40398042016c04486e90a86040c86086fb005a40b439d803900b201341058dca80b3040c6db8dc1061a0164146806c807300b4816873b01d210b401c808122fa3672040c11f0416371201cc02d0206020401c83d51cc23672044c02100b61ba40498543020600b4816873b0a82019c6de8da3160201346ee85a7038602246ea40938042016c37485411b7a082c6e3405b8dce016c2a18021012603ac2d08103073a00ec042855701a900ee033803b02ed024e6bc81b0810f2b0c0498af480b703ac010805b010e02f42448e891df6102c04d81071965026e7e889cf1691021e0168103205a1ca40d28e6109120f547448efb08160204081808716ee43bc6e14087820600b485d839d010e155c07d8dd121de2dfa043cdcd21de2dea040c02d01e5016e3c181f6809b10b44f5403980d6135c0b440238862053a010c05b19f6016c67b91b100420e6c06c805b00461ba470c8cfd01022b6400c8cf8804700fc010d1b11e2a008408380868043026c02d80210046021c56c8bcb009a2d6469a8015007101360268015169d01368108cfc804701dc0d0402180b62f2c011805b0136063c56c8021001e38640df86750cda1d4467f8c910d7e1be488b878f009a30e204dc05b00463422040c08722022f2c88c8ad880c71afc37c806280db019c33486bd09b201b40e4867880b7016c0c3406d80ce056a031ce85009b041c18684d913fa0134145403d804200f202dce1901d501360a8816c807b018406d898c8047008c6c480231c3202e2011c0eb004607b2018cadf002a2d5a011c0231c32061a011c03103060e6c04380231ef6036401f86e90a862f9c57a807f01ba366a018c0a1003600c42a18d9d17ce2bd40838061004215043348da31b3e1a3c3ff8d2f1b3500c60c18023804600d2013c0270152439c05480b1004f001c013803d046a02641cf805b0dd2040c026803100c601ac0778d7902e205fc0734063804e001c01e80f9046a03a404c404d809a030a02dc007004e00f411a8099000e03ac7b08483034900f601e80ea809b0644072805a807b009c8d7800701ca033a013c007001e026c6c4809b004e33dc2a18080804f001c036872f01362bcc003806d00c6364487380270136013400380d7007a2dba050c00f030d026e04d80a1000e02a40078182815335e400340a1800e003c67d409b800e01b4397809b042a03aa04dc09b010a026204dc04d000e01b40d186e9013201ac081815d011310ac00b8027027901b6044806d000e439c6bf91a8811301b467b4081842a361a036c06d000e03ac6bf81a480db0134003800f010202247ee82a900da1ba4081911705161bdc26e8d091a02341426d862280db001c007808100da022604c81ea8103013404083f5000e1ba488b839f0b4203542ad8fdd0552040c14586f709ba1bec7358d091a02136c2a285650c09020602683f5000e0e7c2d080d50ab601b612480b6809b01348d785411d65013602691af019234da031c72f013101466bf8d9a809b01348d780071afe089a026d1af1a6601346bf8007800e03aa014c0150355001e70c8006804734bc0dd40099a5e0692003c009004633fc66a8cff000e047c0e240098012008e5178023030e33ea011c029000e014401181a480a300a408391af03461ba407484d70a7a03ac6e680d7042a10ac5bc8afd004e062a014c099000e340429c8d050047047c0754009834e06b2003c009010e068c00491af0dd2008c279831f000e00a47ee82a9049215ac05581e70082372c6c68dab16ee36dc186810300a2006c26d828b14ae1bec37b835f209213741228607015e1bca003c0070053150c03640078a86372c0208d9d1b1a) (ReplayFast.packedGroup 6 0x66150822f03c9002e00c81af00e6002c345401989d22772008c48713c5003600680030022169c1cf8112801b0064006917a803300340018d86801b00348a8800d00063672006c00d005200c401d81110032008e03480908033006401a811102fa011200cc111006a0c2429d8f3f15fa2fb401181fd003201a47e28c5c807700340188029007600b401a8107008f14ec013802515f9011608380278a762bf40138dd0807700c4019c3091d5a3cfc1528209201d00c60068031022200ca01bc00315ea06646d2802500f900ce0018029001a0e6c01880df006a2bd4012803a806300340148107006600c401a839b0006011400181e70c1e064c57a8be71b42315401b8213056e133c6568ef51ced00c6001823b006a041c01880350736196c00181e70c1e08ec0cc85b918a900ee0cc8b711b3e06ac6564033801a00a4019898b0046000c1cd803b008b03b4008403b80062f9c6d08da5195a0ae402240338006003401480350476041c0118003006300845b8402980520032016c05f021900a600180290ab201bc008402b96e201845f34029800604e2013c01900f9008e1f3907a804306646d28be70572031200fc02500a9006e0838468801b0014001800d02f63cfc0fe82a50b3e000c0198699002a369415c84a3092a025423b87930b9d003679f8219054a00ec0064015a2b2128c1d48cce801b167c2f5862d072e192428482990bb9002e01d8367004e06f450681e08013006404140058022000e6bc80050012000c02581ec800b002400180711c320012004c00b0012000c0258cf68017000c00480711d95002600480d70006012c1cc800b00e203b404c400b8732002406f8003001a1ba4005804b1a0a33fc00a81d31d65005629c802c801b01b40018399001a1564084400d80060e6432d8041001200cc0288059245a041c0068cb716f6005457f400d88560584006803118b9003604f853916fa00a465c4009808e038c001804b001201c4006801b0006012c004807101e1006e02381150006012c0048071001a011c00f80211b1a2dbc6ca86930e461cd400d8d8e8043000c025800900e237e200fc003077e0e6432d801f00420e64001804b0012196c5c2829b00e200cc02c8df902ca2dbc5038af28043107c1eb400d8006011c0118115001a012c004804f013a0172006c0230006012c0048059007600cc010922d051a02740af8ec316fe0034581402180b605d437e8677099a2d1c23b842d006648b4114809d020e3a4c1438b7f160612340104023815a0e64001804b0012196c07b85a300b248b40838033077e008c2168b47242211dc370877d1d2642c424682290c362dec0068afe804700ac011404780d6000c023803303be019c5f28d8b1b1a32ac0268d9480cf000c02381df00d6012c00483990cb602945f280671b1901ae001804b001201ac038c59f0912398479f82a51e9901ae001804b001201ac036d22d013a376c29c8dd080d702b491683990006196c07b806780ce375429c8dcc80cf0344218873300ce14e465c917d1b79019e65a917d1b71017661585391849005626b801480b736dc04e8dbe808f011c03c812080a336f4015c5391b71001602e8dac800735e401581cd00060012015c02b034a046470c802b0a7a06946c78dc315fa36b4730813704020f546678dd0802b00540c58231085632da002c0470009003608380610019011e20f8e1c801b0054062800d011d001670c80051b5a374c6e18db9006600c462e8145025a1882018cdc30732011c06f80ef15fa32d40188b78800b38646d68dd31b1e370c6dc800517d901060208159008500e611f803917d500c600a8230805b34cc018817915bd00ae6808003805600b4024800300a201240c24003a456016c70c8123030a04b44d5853918c232e40018db080b748ac70c804702460e640c280df01de26ac29c8fe51b622df4580803300b500b6016800900a30e6403a402d805a03f46848489026e3b7467f8e6107aa00241cc80511a72349479584950e4a3a144fe80df008501461de840b00120e6467d803301be03bc3748be30abe12540b9402b815600ac00440239c8638bc58e8b970486008a015c04900a2019c0358ec924560164083802b0a7236f46d88b011baa10c406882430e92053c5be80e31d1204bc65c402b820e016401585391b7a36c4580807116fa018400a80c5024a023c006822880d7019c0248a3d1355019e02880491c32017429c8d931b8e001603481070009017629c8db080b700540534059902a116402e4051824601262448e611e7e0a942a583450b85011e10f8130807b005401e40278076214a000c027000100d61fa80348077087409d4007800e0002004cbcb001200ec67d40459cf63ac44c2403b821e032c075402d8196043a004c00919fe0004673810f007600b40058cfc805b03ac67b810f026e33f4083810f005a0264038870d1a0e04d408c8206801b1234154802d001a0b04334869701b600841e08049008e07a40a48143017500861548061002a003416080db029e16dc0f4819f23320112004cd7901d5000e03581448003000467b8001179600048b4800119f208540014005885a0602001cd79000233fc02c8009000a000c028807b07320084000805b01b21ba418e911700ce10b48be87370d7e1be4742816b05160a24234850105be)) (q (ReplayFast.packedGroup 4 0x5f4083853b00662de4030802680170e740098077012d00260058003016600340028009054a072c4c48f3f03fa000c09c8017002a05ec088817d0046011200bc107001a0a940e589891e7e07f40018da71b4a2bd426a82b9004a07c404a86df0ea21be400d828b08ee3e1c86f40098012002e0018698801300141528989002e3ab4112800d0006007426a80091b0e2dbc02b8af3081e019471980250e621cec2af868d0cea32ac046810117ca002c6294009802e00141528989003a135479f81fd001a00c4004806502b200b401c80bf16e60f64051800b1675002600182a5131213540188009020e00d400f8aa1004a19d403e875100522dfa00fce330e7619d400f902902fa022c57b4035801200d45508b49004a02d201ac10709aa38cc39b873b003e2b4c03180868063041c152898900062dc457a8053003e00dc3a88029805244ba00ecf3f03fa3ab4112800d0006369c5c08d9701a62c142078065020e009400f89cf1f8a19cc39d8bf518ca1b841fc908703de109c2dd8cbc802f36dc6c581070006366c5ba801d001a37040028f3f03fa0a944c48af9002e00c46d4802d0396011a018cdb71b16041c0018d9b16ea00341ec80a3007a31640058bea802f262457c8025020e2dd42d480410086007c03e84d90ea2005c014c4770035) (q (ReplayFast.packedGroup 3 0x73400380091a9d0006005800f1be20002007c00f0016028400a400b8026000c0058013835235fc00940159be233ea008c53900223552009cec71aa900460388048801b001c673400b800a03aa004c00301d50016005800d0012001400c8635090e0a9414f400b80120014152815f0021002600180091b3a4544004c0051e7e07f41528ead0012003400180131b0e041c00a800b18aa00bc15b81f10dbe1be4145811521bd005600180131b0e00140838f3f03fa0024001810b007e2f9c57a802503ce2dc40158199004225f408e86e10c1e07ba009c00522f600240999141001200fc29d810b17da3ab4152800b0216) (ReplayFast.packedGroup 1 0xc002800722aa0002001c21b0003002400380011a9a001467c4001800e00040018d53001200440064007800237c400340098002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33861 : (runProg 6 (evenMask 217) (s33861,get4 s33861 0) p33861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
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
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6475 := (m.poolC false [20, 53] [63] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6483 := (m.poolC false [20, 57] [63] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h21 h50 h66 h67 h73 h74 h85 h89 h104 h110 h111 h115 h116 h118
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s33861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4062,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,Z5091,Z992,Z992⟩,⟨Z1901,(R Z7125 u89 89),Z1901,Z1901⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7724 u89 89) u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z262,Z4294,Z262,Z262⟩,⟨Z1250,(R (R (R Z6449 u21 21) u85 85) u89 89),Z1250,Z1250⟩,⟨(R Z2162 u10 10),Z7361,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3339⟩,⟨⟨(R u1 Z421 1),Z4538,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1456 96),(R (R Z6826 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z7507 u21 21) u85 85) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3564⟩,⟨⟨(R Z665 u73 73),Z4911,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u32 Z1633 32),(R (R Z6981 u21 21) u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2823,Z7629,Z2823,Z2823⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4118,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1034 116),Z5205,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u104 Z1954 104),(R Z7163 u118 118),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3158,(R Z7760 u118 118),Z3158,Z3158⟩⟩,⟨⟨(R Z294 u66 66),Z4358,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u74 Z1350 74),(R (R Z6719 u21 21) u85 85),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2210,Z7415,Z2210,Z2210⟩,Z3394⟩,⟨⟨Z522,Z4598,Z522,Z522⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z6875 u118 118),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2461 48),Z7527,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3644⟩,⟨⟨Z735,Z4934,Z735,Z735⟩,⟨Z1712,(R Z7029 u118 118),Z1712,Z1712⟩,⟨(R u113 Z2927 113),(R (R Z7648 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3864⟩⟩,⟨⟨⟨Z160,Z4182,Z160,Z160⟩,⟨Z1165,Z5355,Z1165,Z1165⟩,⟨(R u104 Z2013 104),(R Z7315 u118 118),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3234,(R Z7810 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z325,Z4422,Z325,Z325⟩,⟨Z1379,Z6766,Z1379,Z1379⟩,⟨(R u48 Z2248 48),(R Z7435 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3447⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4662,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1556 96),(R Z6927 u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7557 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3677⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4968,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,Z7073,Z1770,Z1770⟩,⟨(R Z2997 u114 114),(R (R Z7666 u21 21) u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4234,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1212 32),Z5746,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u104 Z2079 104),(R (R Z7340 u21 21) u85 85),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3317⟩,⟨⟨(R Z377 u40 40),Z4484,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u32 Z1418 32),Z6802,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2338,Z7466,Z2338,Z2338⟩,Z3505⟩,⟨⟨Z633,Z4726,Z633,Z633⟩,⟨(R u32 Z1581 32),(R (R Z6959 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2749,(R Z7585 u89 89),Z2749,Z2749⟩,Z3735⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z5017,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u104 Z1845 104),Z7103,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z3051 u115 115),(R Z7688 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4078,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1015 u52 52),Z5158,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1923,Z7133,Z1923,Z1923⟩,⟨Z3132,(R Z7730 u89 89),Z3132,Z3132⟩⟩,⟨⟨Z268,Z4310,Z268,Z268⟩,⟨(R (R Z1279 u17 17) u57 57),(R (R Z6461 u21 21) u85 85),(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u74 Z2182 74),(R Z7390 u118 118),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3353⟩,⟨⟨(R u74 Z497 74),Z4554,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1472,(R Z6830 u89 89),Z1472,Z1472⟩,⟨(R u48 Z2402 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3589⟩,⟨⟨Z671,Z4921,Z671,Z671⟩,⟨(R u32 Z1642 32),(R Z6989 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2836 u115 115),(R (R (R Z7634 u21 21) u85 85) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4134,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1116 u21 21),Z5247,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1988,Z7168,Z1988,Z1988⟩,⟨Z3182,Z7768,Z3182,Z3182⟩⟩,⟨⟨(R Z299 u66 66),Z4374,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1360,(R Z6726 u118 118),Z1360,Z1360⟩,⟨Z2215,Z7422,Z2215,Z2215⟩,Z3422⟩,⟨⟨Z530,Z4614,Z530,Z530⟩,⟨(R u32 Z1522 32),Z6887,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 (R Z2471 u40 40) 48),(R Z7534 u118 118),(R u48 (R Z2471 u40 40) 48),(R u48 (R Z2471 u40 40) 48)⟩,Z3651⟩,⟨⟨Z747,Z4939,Z747,Z747⟩,⟨(R u50 Z1726 50),Z7055,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2946,(R (R Z7652 u21 21) u85 85),Z2946,Z2946⟩,Z3869⟩⟩,⟨⟨⟨Z164,Z4196,Z164,Z164⟩,⟨Z1193,Z5379,Z1193,Z1193⟩,⟨Z2022,Z7322,Z2022,Z2022⟩,⟨Z3250,(R Z7844 u118 118),Z3250,Z3250⟩⟩,⟨⟨Z334,Z4438,Z334,Z334⟩,⟨Z1394,Z6771,Z1394,Z1394⟩,⟨(R u48 Z2259 48),(R Z7441 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3455⟩,⟨⟨Z565,Z4678,Z565,Z565⟩,⟨(R u96 Z1560 96),(R (R Z6934 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u116 Z2673 116),Z7564,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3699⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4978,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1789 u33 33) u51 51),Z7082,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨Z3006,(R (R Z7671 u21 21) u85 85),Z3006,Z3006⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4250,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1219 32),(R (R Z6053 u21 21) u85 85),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z7344 u89 89),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,Z3321⟩,⟨⟨Z382,Z4494,Z382,Z382⟩,⟨(R u32 Z1425 32),Z6809,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7490 u89 89),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3514⟩,⟨⟨Z640,Z4737,Z640,Z640⟩,⟨(R u96 Z1601 96),(R Z6966 u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2758 u53 53),(R Z7600 u118 118),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3759⟩,⟨⟨Z941,Z5021,Z941,Z941⟩,⟨(R u104 Z1851 104),(R (R Z7109 u21 21) u85 85),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z3078 u52 52),(R Z7694 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4086,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 Z1019 116),Z5194,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1933,Z7141,Z1933,Z1933⟩,⟨Z3139,Z7738,Z3139,Z3139⟩⟩,⟨⟨Z275,Z4326,Z275,Z275⟩,⟨Z1312,(R (R Z6477 u21 21) u85 85),Z1312,Z1312⟩,⟨Z2198,(R (R Z7399 u21 21) u85 85),Z2198,Z2198⟩,Z3378⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4566,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1489,Z6844,Z1489,Z1489⟩,⟨(R u48 Z2406 48),(R (R Z7517 u89 89) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3614⟩,⟨⟨(R Z694 u10 10),Z4925,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1648 96),Z6999,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z2864 u40 40),(R (R (R Z7639 u21 21) u85 85) u89 89),(R Z2864 u40 40),(R Z2864 u40 40)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4150,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1142 u85 85),Z5319,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1996,(R Z7296 u89 89),Z1996,Z1996⟩,⟨(R (R Z3206 u118 118) u128 128),Z7774,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z310,Z4390,Z310,Z310⟩,⟨Z1369,Z6734,Z1369,Z1369⟩,⟨Z2235,(R (R Z7426 u21 21) u85 85),Z2235,Z2235⟩,Z3428⟩,⟨⟨Z535,Z4630,Z535,Z535⟩,⟨(R u32 Z1532 32),Z6894,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2518 113),Z7539,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3661⟩,⟨⟨Z762,Z4948,Z762,Z762⟩,⟨(R u50 Z1731 50),Z7059,(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨Z2965,(R (R Z7657 u21 21) u85 85),Z2965,Z2965⟩,Z3873⟩⟩,⟨⟨⟨Z185,Z4210,Z185,Z185⟩,⟨(R Z1197 u85 85),Z5441,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z7330,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z347 u67 67),Z4454,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1406,Z6778,Z1406,Z1406⟩,⟨Z2302,Z7452,Z2302,Z2302⟩,Z3463⟩,⟨⟨(R u74 Z593 74),Z4694,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1573 32),(R Z6948 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7570 u21 21) u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3706⟩,⟨⟨Z895,Z4994,Z895,Z895⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7090 u118 118),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z7680 u21 21) u85 85) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4262,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 Z1235 96),Z6155,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2133 u73 73),(R Z7350 u89 89),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3325⟩,⟨⟨(R u104 Z389 104),Z4510,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u32 Z1432 32),Z6816,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2346 u110 110),Z7497,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3533⟩,⟨⟨Z647,Z4758,Z647,Z647⟩,⟨(R u96 Z1605 96),(R (R Z6972 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2797,Z7604,Z2797,Z2797⟩,Z3763⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z5055,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u116 Z1860 116),(R (R Z7115 u21 21) u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z3093 116),(R Z7701 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 Z1028 116),Z5198,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1943,Z7148,Z1943,Z1943⟩,⟨Z3152,Z7747,Z3152,Z3152⟩⟩,⟨⟨Z282,Z4342,Z282,Z282⟩,⟨(R Z1330 u10 10),(R (R Z6489 u21 21) u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2205,Z7410,Z2205,Z2205⟩,Z3386⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4582,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6858 u118 118),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2410 48),(R Z7521 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3618⟩,⟨⟨(R u74 Z703 74),Z4929,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7017 u118 118),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2873 116),(R (R Z7643 u21 21) u85 85),(R u116 Z2873 116),(R u116 Z2873 116)⟩,Z3860⟩⟩,⟨⟨⟨Z153,Z4166,Z153,Z153⟩,⟨(R (R Z1146 u85 85) u118 118),Z5337,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u104 Z2006 104),(R (R Z7308 u21 21) u85 85),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3211,(R Z7787 u118 118),Z3211,Z3211⟩⟩,⟨⟨Z320,Z4406,Z320,Z320⟩,⟨Z1375,Z6739,Z1375,Z1375⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7431 u21 21) u85 85),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3439⟩,⟨⟨Z545,Z4646,Z545,Z545⟩,⟨(R u96 Z1546 96),Z6899,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7544,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,Z3668⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4956,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1761 u66 66) u114 114),Z7065,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2991,(R (R (R Z7662 u21 21) u85 85) u118 118),Z2991,Z2991⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4218,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z5583,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R (R Z7335 u21 21) u85 85),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z353,Z4470,Z353,Z353⟩,⟨(R Z1410 u89 89),(R (R Z6794 u21 21) u85 85),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2314,Z7461,Z2314,Z2314⟩,Z3498⟩,⟨⟨Z622,Z4710,Z622,Z622⟩,⟨(R u32 Z1577 32),Z6955,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2724 113),(R (R Z7577 u21 21) u85 85),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3716⟩,⟨⟨(R u50 Z903 50),Z5012,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1822,Z7097,Z1822,Z1822⟩,⟨Z3044,(R (R Z7684 u21 21) u85 85),Z3044,Z3044⟩,Z3994⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4278,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1242 96),Z6315,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2141,(R Z7357 u118 118),Z2141,Z2141⟩,Z3331⟩,⟨⟨(R u104 Z398 104),Z4526,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u96 Z1446 96),(R (R Z6821 u21 21) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2351 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3559⟩,⟨⟨Z654,Z4904,Z654,Z654⟩,⟨Z1624,(R (R (R Z6977 u21 21) u85 85) u118 118),Z1624,Z1624⟩,⟨(R (R Z2813 u51 51) u53 53),Z7611,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3821⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z5070,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z7119 u89 89),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z3109,(R Z7709 u89 89),Z3109,Z3109⟩,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4066,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z995,Z5100,Z995,Z995⟩,⟨Z1919,Z7128,Z1919,Z1919⟩,⟨(R Z3128 u57 57),(R (R Z7725 u89 89) u118 118),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z263,Z4298,Z263,Z263⟩,⟨Z1255,(R (R (R Z6451 u21 21) u85 85) u89 89),Z1255,Z1255⟩,⟨Z2170,Z7368,Z2170,Z2170⟩,Z3341⟩,⟨⟨(R u1 Z423 1),Z4542,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u96 Z1457 96),(R (R Z6827 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2362 48),(R (R Z7508 u21 21) u85 85),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3566⟩,⟨⟨(R Z666 u73 73),Z4913,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1634 32),(R Z6982 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2833,Z7630,Z2833,Z2833⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4122,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1036,Z5206,Z1036,Z1036⟩,⟨Z1957,(R Z7164 u118 118),Z1957,Z1957⟩,⟨Z3163,(R Z7761 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R Z295 u66 66),Z4362,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u74 Z1352 74),(R Z6720 u89 89),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2211,Z7416,Z2211,Z2211⟩,Z3395⟩,⟨⟨Z524,Z4602,Z524,Z524⟩,⟨Z1519,(R Z6876 u118 118),Z1519,Z1519⟩,⟨(R u48 Z2463 48),Z7529,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3645⟩,⟨⟨Z739,Z4935,Z739,Z739⟩,⟨Z1723,Z7032,Z1723,Z1723⟩,⟨(R u113 Z2930 113),(R (R Z7649 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3866⟩⟩,⟨⟨⟨Z161,Z4186,Z161,Z161⟩,⟨Z1167,Z5363,Z1167,Z1167⟩,⟨Z2015,Z7316,Z2015,Z2015⟩,⟨Z3235,Z7812,Z3235,Z3235⟩⟩,⟨⟨Z326,Z4426,Z326,Z326⟩,⟨Z1380,(R (R Z6767 u21 21) u85 85),Z1380,Z1380⟩,⟨(R u48 Z2249 48),(R Z7436 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3451⟩,⟨⟨(R Z561 u73 73),Z4666,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u96 Z1557 96),Z6930,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7559 u118 118),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,Z3680⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4969,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1783,Z7074,Z1783,Z1783⟩,⟨(R Z2998 u114 114),(R (R (R Z7668 u21 21) u85 85) u118 118),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4238,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1215 32),Z5800,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2083,(R (R Z7341 u21 21) u85 85),Z2083,Z2083⟩,Z3318⟩,⟨⟨(R Z378 u40 40),Z4486,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u32 Z1419 32),Z6804,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2339,(R Z7469 u118 118),Z2339,Z2339⟩,Z3506⟩,⟨⟨Z634,Z4730,Z634,Z634⟩,⟨(R u32 Z1582 32),(R Z6960 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2750,Z7589,Z2750,Z2750⟩,Z3739⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z5018,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u116 Z1847 116),Z7105,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z3052,(R Z7689 u89 89),Z3052,Z3052⟩,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4080,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1016,Z5163,Z1016,Z1016⟩,⟨Z1924,Z7134,Z1924,Z1924⟩,⟨Z3133,Z7733,Z3133,Z3133⟩⟩,⟨⟨Z269,Z4314,Z269,Z269⟩,⟨(R (R Z1280 u17 17) u57 57),(R (R Z6465 u21 21) u85 85),(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7391 u118 118),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3357⟩,⟨⟨(R u74 Z498 74),Z4556,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1473,(R Z6835 u89 89),Z1473,Z1473⟩,⟨(R u48 Z2403 48),(R Z7512 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3591⟩,⟨⟨Z681,Z4922,Z681,Z681⟩,⟨(R u96 Z1643 96),(R Z6990 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2838 u115 115),(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4138,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1121,Z5265,Z1121,Z1121⟩,⟨Z1989,Z7170,Z1989,Z1989⟩,⟨Z3184,Z7769,Z3184,Z3184⟩⟩,⟨⟨Z300,Z4378,Z300,Z300⟩,⟨Z1362,Z6728,Z1362,Z1362⟩,⟨Z2229,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2229,Z2229⟩,Z3424⟩,⟨⟨Z531,Z4618,Z531,Z531⟩,⟨(R u32 Z1523 32),(R (R Z6889 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2515 113),Z7536,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3654⟩,⟨⟨Z748,Z4941,Z748,Z748⟩,⟨Z1727,(R (R Z7056 u21 21) u85 85),Z1727,Z1727⟩,⟨Z2958,(R (R Z7653 u21 21) u85 85),Z2958,Z2958⟩,Z3870⟩⟩,⟨⟨⟨Z166,Z4198,Z166,Z166⟩,⟨Z1194,Z5390,Z1194,Z1194⟩,⟨(R Z2029 u111 111),Z7323,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3252,(R Z7846 u118 118),Z3252,Z3252⟩⟩,⟨⟨Z336,Z4442,Z336,Z336⟩,⟨Z1396,(R Z6774 u118 118),Z1396,Z1396⟩,⟨(R u48 Z2260 48),(R Z7442 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3456⟩,⟨⟨(R Z588 u10 10),Z4682,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1561 96),(R Z6935 u89 89),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u116 Z2674 116),(R (R (R Z7567 u21 21) u85 85) u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4981,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z7083 u21 21) u85 85),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨Z3009,(R (R Z7672 u21 21) u85 85),Z3009,Z3009⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4254,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1221 32),(R Z6059 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z7346 u89 89),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,Z3322⟩,⟨⟨(R u104 Z383 104),Z4498,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1426 32),(R Z6813 u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2343 u110 110) u111 111),Z7491,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3515⟩,⟨⟨Z643,Z4738,Z643,Z643⟩,⟨(R u96 Z1602 96),Z6969,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2787,Z7601,Z2787,Z2787⟩,Z3760⟩,⟨⟨Z942,Z5029,Z942,Z942⟩,⟨(R u116 Z1854 116),(R (R Z7110 u21 21) u85 85),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z3080 116),(R Z7695 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4090,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1021,Z5195,Z1021,Z1021⟩,⟨Z1934,Z7143,Z1934,Z1934⟩,⟨Z3141,Z7739,Z3141,Z3141⟩⟩,⟨⟨Z276,Z4330,Z276,Z276⟩,⟨Z1314,(R (R Z6481 u21 21) u85 85),Z1314,Z1314⟩,⟨Z2200,Z7401,Z2200,Z2200⟩,Z3382⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4570,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R Z1490 u21 21),Z6847,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2407 48),(R Z7518 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3615⟩,⟨⟨Z695,Z4926,Z695,Z695⟩,⟨(R u96 Z1649 96),Z7000,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2865 u40 40) u52 52),(R (R (R Z7640 u21 21) u85 85) u89 89),(R (R Z2865 u40 40) u52 52),(R (R Z2865 u40 40) u52 52)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4154,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5327,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z2001 u40 40),Z7297,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7775,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z314,Z4394,Z314,Z314⟩,⟨Z1370,Z6735,Z1370,Z1370⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7427 u21 21) u85 85),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3430⟩,⟨⟨Z536,Z4634,Z536,Z536⟩,⟨(R u32 Z1533 32),(R Z6896 u118 118),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2519 113),(R Z7541 u118 118),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3663⟩,⟨⟨Z764,Z4949,Z764,Z764⟩,⟨(R u50 Z1732 50),Z7060,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2984,(R (R Z7658 u21 21) u85 85),Z2984,Z2984⟩,Z3874⟩⟩,⟨⟨⟨Z187,Z4212,Z187,Z187⟩,⟨(R Z1198 u85 85),Z5521,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R (R Z7332 u21 21) u85 85) u89 89),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R Z348 u67 67),Z4458,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1407 u89 89),(R (R Z6781 u21 21) u85 85),(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2304,Z7453,Z2304,Z2304⟩,Z3464⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4698,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1574 32),Z6949,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3708⟩,⟨⟨Z897,Z4996,Z897,Z897⟩,⟨(R (R Z1817 u67 67) u115 115),Z7091,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z3031,(R (R (R Z7681 u21 21) u85 85) u118 118),Z3031,Z3031⟩,Z3982⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4266,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1236 96),(R (R Z6245 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2134 u73 73),(R Z7351 u89 89),(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3326⟩,⟨⟨Z391,Z4514,Z391,Z391⟩,⟨(R u96 Z1440 96),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2347 u111 111),Z7499,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3542⟩,⟨⟨Z648,Z4760,Z648,Z648⟩,⟨(R u96 Z1606 96),(R (R Z6973 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2807,Z7605,Z2807,Z2807⟩,Z3764⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z5057,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z7116 u21 21) u85 85),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7703 u89 89),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4106,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,Z5199,Z1029,Z1029⟩,⟨(R Z1945 u40 40),Z7149,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z3153,(R Z7749 u118 118),Z3153,Z3153⟩⟩,⟨⟨Z283,Z4346,Z283,Z283⟩,⟨(R Z1333 u10 10),Z6613,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2207,(R (R Z7411 u21 21) u85 85),Z2207,Z2207⟩,Z3388⟩,⟨⟨Z512,Z4586,Z512,Z512⟩,⟨(R (R Z1514 u85 85) u89 89),Z6859,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2411 48),Z7523,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3619⟩,⟨⟨(R u74 Z714 74),Z4930,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7019,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u104 Z2885 104) 116),(R (R Z7644 u21 21) u85 85),(R u116 (R u104 Z2885 104) 116),(R u116 (R u104 Z2885 104) 116)⟩,Z3861⟩⟩,⟨⟨⟨Z154,Z4170,Z154,Z154⟩,⟨Z1148,Z5342,Z1148,Z1148⟩,⟨(R u104 Z2007 104),(R Z7309 u89 89),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3222,(R Z7789 u118 118),Z3222,Z3222⟩⟩,⟨⟨Z321,Z4410,Z321,Z321⟩,⟨Z1376,(R Z6743 u118 118),Z1376,Z1376⟩,⟨(R Z2241 u111 111),(R (R Z7432 u21 21) u85 85),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3443⟩,⟨⟨Z548,Z4650,Z548,Z548⟩,⟨(R u96 Z1547 96),(R (R Z6920 u21 21) u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7545,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,Z3670⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4958,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R Z1762 u66 66) u114 114),Z7068,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R Z2993 u114 114),(R (R Z7663 u21 21) u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4222,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z5606,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 (R u104 Z2073 104) 112),(R (R Z7336 u21 21) u85 85),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z354,Z4474,Z354,Z354⟩,⟨(R Z1412 u89 89),(R Z6795 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2315,(R Z7463 u118 118),Z2315,Z2315⟩,Z3500⟩,⟨⟨Z628,Z4714,Z628,Z628⟩,⟨(R u32 Z1578 32),Z6956,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7578 u89 89),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3719⟩,⟨⟨Z920,Z5013,Z920,Z920⟩,⟨(R Z1840 u40 40),Z7098,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R Z3046 u115 115),(R (R Z7685 u21 21) u85 85),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z3998⟩⟩,⟨⟨⟨Z247,Z4282,Z247,Z247⟩,⟨(R u96 Z1244 96),(R (R Z6353 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2144,Z7358,Z2144,Z2144⟩,Z3333⟩,⟨⟨(R Z400 u80 80),Z4530,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u96 Z1450 96),(R (R Z6822 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2352 48),(R (R Z7503 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3560⟩,⟨⟨Z658,Z4905,Z658,Z658⟩,⟨(R u32 Z1627 32),(R (R Z6978 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2815,Z7614,Z2815,Z2815⟩,Z3823⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z5071,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7120 u89 89),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z3115,(R (R Z7713 u89 89) u118 118),Z3115,Z3115⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4070,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,Z5121,Z997,Z997⟩,⟨Z1920,Z7129,Z1920,Z1920⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7726 u89 89) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z266,Z4302,Z266,Z266⟩,⟨Z1260,(R (R Z6453 u21 21) u85 85),Z1260,Z1260⟩,⟨(R u74 Z2171 74),Z7381,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3351⟩,⟨⟨(R u1 Z424 1),Z4546,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1458 96),(R (R Z6828 u21 21) u85 85),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2363 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3574⟩,⟨⟨(R Z669 u73 73),Z4916,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1635 32),(R Z6984 u89 89),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R Z2834 u115 115),Z7631,(R Z2834 u115 115),(R Z2834 u115 115)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4126,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,Z5223,Z1095,Z1095⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7165 u118 118),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3180,Z7763,Z3180,Z3180⟩⟩,⟨⟨(R Z296 u66 66),Z4366,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u74 Z1353 74),Z6721,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2212,Z7419,Z2212,Z2212⟩,Z3397⟩,⟨⟨Z525,Z4606,Z525,Z525⟩,⟨(R u32 Z1520 32),(R Z6877 u118 118),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2466 48),Z7531,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3647⟩,⟨⟨Z741,Z4936,Z741,Z741⟩,⟨(R u50 Z1724 50),Z7034,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u113 Z2933 113),(R (R Z7650 u21 21) u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3867⟩⟩,⟨⟨⟨Z162,Z4190,Z162,Z162⟩,⟨(R Z1174 u21 21),Z5365,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨Z2016,Z7318,Z2016,Z2016⟩,⟨Z3236,Z7827,Z3236,Z3236⟩⟩,⟨⟨Z328,Z4430,Z328,Z328⟩,⟨Z1383,(R Z6768 u89 89),Z1383,Z1383⟩,⟨(R u48 Z2253 48),(R Z7437 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3452⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4670,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1558 96),Z6932,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u116 Z2671 116),(R Z7560 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3683⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4971,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z7077 u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2999,(R (R Z7669 u21 21) u85 85),Z2999,Z2999⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4242,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1216 32),(R (R Z5981 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,(R (R Z7342 u21 21) u85 85),Z2084,Z2084⟩,Z3319⟩,⟨⟨(R Z379 u40 40),Z4490,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u32 Z1420 32),(R (R Z6806 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2340,(R Z7480 u118 118),Z2340,Z2340⟩,Z3509⟩,⟨⟨Z638,Z4733,Z638,Z638⟩,⟨(R u96 Z1599 96),Z6961,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 Z2751 50),Z7595,(R u50 Z2751 50),(R u50 Z2751 50)⟩,Z3756⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z5019,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1848,(R (R (R Z7107 u21 21) u85 85) u89 89),Z1848,Z1848⟩,⟨Z3075,(R (R Z7692 u89 89) u118 118),Z3075,Z3075⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4082,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1017,Z5176,Z1017,Z1017⟩,⟨Z1930,Z7135,Z1930,Z1930⟩,⟨Z3134,(R Z7736 u118 118),Z3134,Z3134⟩⟩,⟨⟨Z270,Z4318,Z270,Z270⟩,⟨Z1307,(R (R (R Z6473 u21 21) u85 85) u118 118),Z1307,Z1307⟩,⟨Z2189,Z7393,Z2189,Z2189⟩,Z3372⟩,⟨⟨(R u74 Z501 74),Z4558,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1485,(R Z6837 u89 89),Z1485,Z1485⟩,⟨(R u48 Z2404 48),(R Z7513 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3595⟩,⟨⟨(R Z692 u10 10),Z4923,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1644 96),Z6994,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2839 u115 115),(R (R (R Z7636 u21 21) u85 85) u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4142,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1133,Z5267,Z1133,Z1133⟩,⟨Z1990,Z7294,Z1990,Z1990⟩,⟨Z3191,(R Z7771 u118 118),Z3191,Z3191⟩⟩,⟨⟨Z308,Z4382,Z308,Z308⟩,⟨Z1363,Z6730,Z1363,Z1363⟩,⟨Z2230,(R (R Z7424 u21 21) u85 85),Z2230,Z2230⟩,Z3425⟩,⟨⟨Z533,Z4622,Z533,Z533⟩,⟨(R u32 Z1530 32),Z6891,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2516 113),Z7537,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3656⟩,⟨⟨Z749,Z4942,Z749,Z749⟩,⟨(R u50 Z1728 50),(R Z7057 u89 89),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨Z2959,(R (R (R Z7655 u21 21) u85 85) u118 118),Z2959,Z2959⟩,Z3871⟩⟩,⟨⟨⟨Z167,Z4202,Z167,Z167⟩,⟨(R Z1195 u85 85),Z5394,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z7325,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨Z3255,Z7851,Z3255,Z3255⟩⟩,⟨⟨Z340,Z4446,Z340,Z340⟩,⟨Z1403,Z6775,Z1403,Z1403⟩,⟨(R u48 Z2261 48),Z7445,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3458⟩,⟨⟨Z590,Z4686,Z590,Z590⟩,⟨Z1570,Z6936,Z1570,Z1570⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R (R Z7568 u21 21) u85 85),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3703⟩,⟨⟨Z883,Z4983,Z883,Z883⟩,⟨(R Z1812 u115 115),(R Z7084 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z3018,(R (R (R Z7678 u21 21) u85 85) u118 118),Z3018,Z3018⟩,Z3976⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4258,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),Z6115,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,(R (R Z7348 u89 89) u118 118),Z2110,Z2110⟩,Z3323⟩,⟨⟨Z385,Z4502,Z385,Z385⟩,⟨(R u32 Z1430 32),Z6814,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7492,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3528⟩,⟨⟨Z644,Z4743,Z644,Z644⟩,⟨(R u96 Z1603 96),Z6970,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2795,Z7602,Z2795,Z2795⟩,Z3761⟩,⟨⟨(R Z957 u17 17),Z5033,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R (R (R Z7113 u21 21) u85 85) u118 118),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z3082,(R Z7696 u89 89),Z3082,Z3082⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4092,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 Z1025 116),Z5196,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1941,Z7145,Z1941,Z1941⟩,⟨Z3145,Z7741,Z3145,Z3145⟩⟩,⟨⟨Z277,Z4334,Z277,Z277⟩,⟨Z1316,(R (R Z6483 u21 21) u85 85),Z1316,Z1316⟩,⟨Z2203,Z7403,Z2203,Z2203⟩,Z3384⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4574,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1502,(R Z6851 u118 118),Z1502,Z1502⟩,⟨(R u48 Z2408 48),(R Z7519 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3616⟩,⟨⟨(R Z697 u10 10),Z4927,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1652 96),Z7007,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R Z2866 u40 40) u52 52),(R (R (R Z7641 u21 21) u85 85) u89 89),(R (R Z2866 u40 40) u52 52),(R (R Z2866 u40 40) u52 52)⟩,Z3858⟩⟩,⟨⟨⟨Z141,Z4158,Z141,Z141⟩,⟨(R (R Z1144 u85 85) u118 118),Z5330,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R Z2002 u40 40),(R Z7302 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R (R Z3208 u110 110) u118 118) u128 128),Z7779,(R (R (R Z3208 u110 110) u118 118) u128 128),(R (R (R Z3208 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z315,Z4398,Z315,Z315⟩,⟨Z1371,(R (R Z6736 u21 21) u85 85),Z1371,Z1371⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R (R Z7429 u21 21) u85 85) u118 118),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3434⟩,⟨⟨Z538,Z4638,Z538,Z538⟩,⟨(R u32 Z1534 32),Z6897,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2520 113),Z7542,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3665⟩,⟨⟨Z767,Z4950,Z767,Z767⟩,⟨Z1749,(R Z7063 u118 118),Z1749,Z1749⟩,⟨Z2985,(R (R Z7659 u21 21) u85 85),Z2985,Z2985⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4214,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1200 u85 85),Z5536,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 (R u104 Z2067 104) 112),(R (R Z7333 u21 21) u85 85),(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R Z349 u67 67),Z4462,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1408 u89 89),Z6785,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2312,Z7454,Z2312,Z2312⟩,Z3465⟩,⟨⟨Z618,Z4702,Z618,Z618⟩,⟨(R u32 Z1575 32),Z6952,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2718 113),(R (R Z7575 u21 21) u85 85),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3710⟩,⟨⟨(R u50 Z898 50),Z5002,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1818,Z7093,Z1818,Z1818⟩,⟨Z3032,(R (R Z7682 u21 21) u85 85),Z3032,Z3032⟩,Z3986⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4270,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1238 96),(R (R Z6247 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2135 u73 73),(R Z7352 u89 89),(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3327⟩,⟨⟨(R u104 Z392 104),Z4518,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u96 Z1444 96),(R (R Z6819 u21 21) u85 85),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2349 48),Z7500,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3555⟩,⟨⟨Z652,Z4778,Z652,Z652⟩,⟨(R u96 Z1607 96),(R (R Z6974 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7607 u118 118),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3810⟩,⟨⟨Z967,Z5060,Z967,Z967⟩,⟨Z1871,(R (R Z7117 u21 21) u85 85),Z1871,Z1871⟩,⟨Z3105,(R (R Z7707 u89 89) u118 118),Z3105,Z3105⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4110,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u116 Z1030 116),Z5200,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1950 u40 40),(R Z7153 u118 118),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3156,Z7753,Z3156,Z3156⟩⟩,⟨⟨Z288,Z4350,Z288,Z288⟩,⟨(R u74 Z1347 74),Z6717,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2208,(R Z7412 u89 89),Z2208,Z2208⟩,Z3392⟩,⟨⟨Z518,Z4590,Z518,Z518⟩,⟨(R Z1516 u85 85),Z6860,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2456 48),Z7524,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3620⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4932,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7027 u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2921 113),(R (R Z7645 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3862⟩⟩,⟨⟨⟨Z158,Z4174,Z158,Z158⟩,⟨Z1154,Z5344,Z1154,Z1154⟩,⟨(R u104 Z2009 104),Z7310,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3223,(R Z7808 u118 118),Z3223,Z3223⟩⟩,⟨⟨Z322,Z4414,Z322,Z322⟩,⟨Z1377,Z6744,Z1377,Z1377⟩,⟨(R u48 Z2243 48),(R (R Z7433 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3445⟩,⟨⟨Z557,Z4654,Z557,Z557⟩,⟨(R u96 Z1548 96),Z6922,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z7547 u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,Z3674⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4966,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7070 u21 21) u85 85),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R Z2994 u114 114),(R (R Z7664 u21 21) u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3880⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4226,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1209 32),Z5662,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z359,Z4478,Z359,Z359⟩,⟨Z1413,Z6796,Z1413,Z1413⟩,⟨Z2316,Z7464,Z2316,Z2316⟩,Z3501⟩,⟨⟨Z631,Z4718,Z631,Z631⟩,⟨(R u32 Z1579 32),Z6957,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u50 Z2746 50),(R Z7579 u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩,Z3721⟩,⟨⟨(R Z930 u66 66),Z5014,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R (R Z1843 u40 40) u52 52),Z7099,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R Z3047 u115 115),(R (R Z7686 u21 21) u85 85),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4002⟩⟩,⟨⟨⟨Z257,Z4286,Z257,Z257⟩,⟨(R u96 Z1245 96),(R (R Z6355 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2158 u10 10),Z7359,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3335⟩,⟨⟨(R u1 Z417 1),Z4534,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u96 Z1451 96),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2359 48),(R (R Z7504 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3561⟩,⟨⟨Z659,Z4907,Z659,Z659⟩,⟨(R u32 Z1629 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2821,Z7616,Z2821,Z2821⟩,Z3824⟩,⟨⟨Z989,Z5074,Z989,Z989⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z7123 u89 89) u118 118),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z3121,(R Z7716 u89 89),Z3121,Z3121⟩,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4074,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1014 u52 52),Z5146,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1922,(R Z7132 u118 118),Z1922,Z1922⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7728 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z267,Z4306,Z267,Z267⟩,⟨(R (R Z1278 u17 17) u57 57),(R (R Z6457 u21 21) u85 85),(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u74 Z2172 74),(R Z7388 u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3352⟩,⟨⟨(R u1 Z426 1),Z4550,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1466,(R Z6829 u89 89),Z1466,Z1466⟩,⟨(R u48 Z2364 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3578⟩,⟨⟨(R Z670 u73 73),Z4919,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1639 32),(R (R Z6987 u89 89) u118 118),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2835 u115 115),(R (R (R Z7633 u21 21) u85 85) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,Z5224,Z1114,Z1114⟩,⟨Z1977,Z7167,Z1977,Z1977⟩,⟨Z3181,Z7764,Z3181,Z3181⟩⟩,⟨⟨(R Z298 u66 66),Z4370,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1355 u89 89),Z6724,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2214,Z7421,Z2214,Z2214⟩,Z3399⟩,⟨⟨Z529,Z4610,Z529,Z529⟩,⟨(R u32 Z1521 32),Z6878,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2467 48),Z7532,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3649⟩,⟨⟨Z742,Z4938,Z742,Z742⟩,⟨Z1725,Z7054,Z1725,Z1725⟩,⟨(R u113 Z2936 113),(R (R Z7651 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3868⟩⟩,⟨⟨⟨Z163,Z4194,Z163,Z163⟩,⟨Z1184,Z5375,Z1184,Z1184⟩,⟨Z2019,(R (R Z7320 u21 21) u85 85),Z2019,Z2019⟩,⟨Z3248,(R Z7843 u118 118),Z3248,Z3248⟩⟩,⟨⟨Z329,Z4434,Z329,Z329⟩,⟨Z1385,Z6770,Z1385,Z1385⟩,⟨(R u48 Z2254 48),(R (R Z7439 u89 89) u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3454⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4674,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1559 96),Z6933,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u116 Z2672 116),Z7562,(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3684⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4976,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1788 u33 33) u51 51),Z7078,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z3005,(R (R Z7670 u21 21) u85 85),Z3005,Z3005⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4246,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1218 32),Z6039,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z7343 u89 89),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,Z3320⟩,⟨⟨Z380,Z4492,Z380,Z380⟩,⟨(R u32 Z1424 32),(R Z6807 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2341,(R (R Z7489 u21 21) u85 85),Z2341,Z2341⟩,Z3510⟩,⟨⟨Z639,Z4734,Z639,Z639⟩,⟨(R u96 Z1600 96),Z6963,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2754,Z7598,Z2754,Z2754⟩,Z3758⟩,⟨⟨Z936,Z5020,Z936,Z936⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R Z7108 u21 21) u85 85),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R Z3077 u52 52),(R Z7693 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4084,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1018,Z5193,Z1018,Z1018⟩,⟨Z1931,(R Z7140 u118 118),Z1931,Z1931⟩,⟨Z3135,Z7737,Z3135,Z3135⟩⟩,⟨⟨Z273,Z4322,Z273,Z273⟩,⟨Z1309,(R (R (R Z6475 u21 21) u85 85) u118 118),Z1309,Z1309⟩,⟨Z2191,Z7395,Z2191,Z2191⟩,Z3375⟩,⟨⟨(R u74 Z504 74),Z4562,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1488 u21 21),(R Z6843 u118 118),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2405 48),(R Z7515 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3613⟩,⟨⟨(R Z693 u10 10),Z4924,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1645 96),(R Z6996 u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2840,(R (R (R (R Z7638 u21 21) u85 85) u89 89) u118 118),Z2840,Z2840⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4146,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1138,Z5317,Z1138,Z1138⟩,⟨Z1993,(R (R Z7295 u21 21) u85 85),Z1993,Z1993⟩,⟨(R (R (R Z3205 u110 110) u118 118) u128 128),Z7773,(R (R (R Z3205 u110 110) u118 118) u128 128),(R (R (R Z3205 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z309,Z4386,Z309,Z309⟩,⟨Z1368,Z6732,Z1368,Z1368⟩,⟨Z2231,(R (R Z7425 u21 21) u85 85),Z2231,Z2231⟩,Z3427⟩,⟨⟨Z534,Z4626,Z534,Z534⟩,⟨(R u32 Z1531 32),Z6892,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2517 113),Z7538,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3660⟩,⟨⟨Z761,Z4944,Z761,Z761⟩,⟨(R u50 Z1729 50),Z7058,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2962,(R (R Z7656 u21 21) u85 85),Z2962,Z2962⟩,Z3872⟩⟩,⟨⟨⟨Z184,Z4206,Z184,Z184⟩,⟨(R Z1196 u85 85),Z5432,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z7328,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z346,Z4450,Z346,Z346⟩,⟨Z1405,Z6777,Z1405,Z1405⟩,⟨Z2295,Z7446,Z2295,Z2295⟩,Z3460⟩,⟨⟨(R Z591 u10 10),Z4690,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1572,(R (R Z6947 u21 21) u85 85),Z1572,Z1572⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7569 u21 21) u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3704⟩,⟨⟨Z894,Z4992,Z894,Z894⟩,⟨(R (R Z1814 u67 67) u115 115),Z7085,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7679 u21 21) u85 85) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4260,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1232 96),(R (R Z6121 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2131 u73 73),(R Z7349 u89 89),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3324⟩,⟨⟨(R u104 Z386 104),Z4506,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u32 Z1431 32),Z6815,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7496 u118 118),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3531⟩,⟨⟨Z646,Z4744,Z646,Z646⟩,⟨(R u96 Z1604 96),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2796,Z7603,Z2796,Z2796⟩,Z3762⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z5035,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u104 Z1857 104),(R (R Z7114 u21 21) u85 85),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u116 Z3087 116),(R Z7697 u89 89),(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4098,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,Z5197,Z1027,Z1027⟩,⟨Z1942,(R Z7147 u118 118),Z1942,Z1942⟩,⟨Z3147,(R Z7743 u118 118),Z3147,Z3147⟩⟩,⟨⟨Z281,Z4338,Z281,Z281⟩,⟨(R Z1328 u10 10),(R (R Z6485 u21 21) u85 85),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2204,Z7404,Z2204,Z2204⟩,Z3385⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4578,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1508,Z6852,Z1508,Z1508⟩,⟨(R u48 Z2409 48),(R Z7520 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3617⟩,⟨⟨(R u74 Z702 74),Z4928,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7013,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u116 (R u104 Z2872 104) 116),(R (R (R Z7642 u21 21) u85 85) u89 89),(R u116 (R u104 Z2872 104) 116),(R u116 (R u104 Z2872 104) 116)⟩,Z3859⟩⟩,⟨⟨⟨Z152,Z4162,Z152,Z152⟩,⟨(R (R Z1145 u85 85) u118 118),Z5332,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u104 Z2004 104),Z7305,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R (R Z3210 u110 110) u118 118) u128 128),Z7781,(R (R (R Z3210 u110 110) u118 118) u128 128),(R (R (R Z3210 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z316,Z4402,Z316,Z316⟩,⟨Z1374,Z6738,Z1374,Z1374⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7430 u21 21) u85 85),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3437⟩,⟨⟨Z544,Z4642,Z544,Z544⟩,⟨(R u32 Z1535 32),Z6898,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),Z7543,(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3666⟩,⟨⟨(R Z771 u80 80),Z4952,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1759 u114 114),Z7064,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2988,(R (R Z7660 u21 21) u85 85),Z2988,Z2988⟩,Z3876⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4216,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1201,Z5537,Z1201,Z1201⟩,⟨(R u112 (R u104 Z2070 104) 112),(R (R Z7334 u21 21) u85 85),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨(R Z352 u67 67),Z4466,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1409 u89 89),Z6793,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2313,Z7460,Z2313,Z2313⟩,Z3467⟩,⟨⟨Z621,Z4706,Z621,Z621⟩,⟨(R u32 Z1576 32),(R Z6954 u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2719 113),(R (R Z7576 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3713⟩,⟨⟨(R u50 Z899 50),Z5004,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1820,Z7094,Z1820,Z1820⟩,⟨Z3035,(R (R Z7683 u21 21) u85 85),Z3035,Z3035⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4274,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1241 96),(R (R Z6301 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2136,Z7353,Z2136,Z2136⟩,Z3328⟩,⟨⟨(R u104 Z395 104),Z4522,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u96 Z1445 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3557⟩,⟨⟨Z653,Z4854,Z653,Z653⟩,⟨(R u96 Z1608 96),(R (R Z6975 u21 21) u85 85),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2810 u51 51) u53 53),Z7608,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3820⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z5062,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1873,(R Z7118 u89 89),Z1873,Z1873⟩,⟨Z3108,(R Z7708 u89 89),Z3108,Z3108⟩,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1031 116),Z5201,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u104 Z1951 104),Z7155,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3157,(R Z7759 u118 118),Z3157,Z3157⟩⟩,⟨⟨Z293,Z4354,Z293,Z293⟩,⟨(R u74 Z1349 74),Z6718,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2209,Z7413,Z2209,Z2209⟩,Z3393⟩,⟨⟨Z519,Z4594,Z519,Z519⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6874 u118 118),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2460 48),(R Z7526 u118 118),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3642⟩,⟨⟨Z724,Z4933,Z724,Z724⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7028 u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2924 113),(R (R (R Z7647 u21 21) u85 85) u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3863⟩⟩,⟨⟨⟨Z159,Z4178,Z159,Z159⟩,⟨Z1155,Z5353,Z1155,Z1155⟩,⟨(R u104 Z2010 104),Z7311,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3233,(R Z7809 u118 118),Z3233,Z3233⟩⟩,⟨⟨Z323,Z4418,Z323,Z323⟩,⟨Z1378,Z6745,Z1378,Z1378⟩,⟨(R u48 Z2247 48),(R Z7434 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3446⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4658,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1549 96),Z6924,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7551,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,Z3675⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4967,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1765,Z7072,Z1765,Z1765⟩,⟨(R Z2996 u114 114),(R (R Z7665 u21 21) u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3881⟩⟩,⟨⟨⟨Z194,Z4230,Z194,Z194⟩,⟨(R u32 Z1210 32),Z5663,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R Z7339 u21 21) u85 85),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z374,Z4482,Z374,Z374⟩,⟨(R u32 Z1414 32),(R Z6801 u118 118),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2319,Z7465,Z2319,Z2319⟩,Z3503⟩,⟨⟨Z632,Z4722,Z632,Z632⟩,⟨(R u32 Z1580 32),Z6958,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2748,(R Z7580 u89 89),Z2748,Z2748⟩,Z3733⟩,⟨⟨(R Z931 u114 114),Z5016,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z7102 u118 118),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R Z3049 u115 115),(R (R Z7687 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4006⟩⟩,⟨⟨⟨Z261,Z4290,Z261,Z261⟩,⟨(R u96 Z1247 96),(R (R Z6401 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2159 u10 10),Z7360,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3337⟩,⟨⟨(R u1 Z420 1),Z4536,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u96 Z1452 96),(R (R Z6825 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2360 48),(R (R Z7505 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3563⟩,⟨⟨Z660,Z4910,Z660,Z660⟩,⟨(R u32 Z1630 32),(R (R Z6980 u21 21) u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2822,Z7617,Z2822,Z2822⟩,Z3825⟩,⟨⟨Z990,Z5078,Z990,Z990⟩,⟨Z1899,(R Z7124 u89 89),Z1899,Z1899⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z7723 u89 89) u118 118),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4060⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33861 ok33861)
