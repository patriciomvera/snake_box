import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s33058 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3424567) (lf 286731) (lf 286731)) (node (lf 11611185293) (lf 9297870667660967264284) (lf 11611185293) (lf 11611185293)) (node (lf 50033081294923) (lf 9298140915524447191126) (lf 50033081294923) (lf 50033081294923)) (node (lf 1908841) (lf 7748434229762512535566) (lf 1908841) (lf 1908841))) (node (node (lf 9961593097067841052682) (lf 3342697) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12416622771) (lf 9297996769550045495326) (lf 12416622771) (lf 12416622771)) (node (lf 14027432137) (lf 738678859909857306) (lf 14027432137) (lf 14027432137)) (node (lf 139104664576213) (lf 9224317877447106904090) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 32437673631771) (lf 981870486713819164) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115739) (lf 7527172396562072010796) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901657) (lf 1157562555134066738) (lf 8120901657) (lf 8120901657)) (node (lf 69827243630683) (lf 9002920926362240368678) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 95119098552453) (lf 8855148803294062952464) (lf 95119098552453) (lf 95119098552453)) (node (lf 466993) (lf 8855337977568157040698) (lf 466993) (lf 466993)) (node (lf 1826911) (lf 7305649320498383061004) (lf 1826911) (lf 1826911)) (node (lf 3449251) (lf 137453047332946) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899151889) (lf 3293509) (lf 4899151889) (lf 4899151889)) (node (lf 11745419407) (lf 9371765730346996776988) (lf 11745419407) (lf 11745419407)) (node (lf 119860459299010) (lf 9372081032898448162936) (lf 119860459299010) (lf 119860459299010)) (node (lf 136904835670185) (lf 115458251046926) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 26939175854093) (lf 3277175) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508531) (lf 9372026940224896368670) (lf 65424767508531) (lf 65424767508531)) (node (lf 1089988771796639938) (lf 1157560354500165658) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 69827109511255) (lf 91270471270436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 119857371906203) (lf 981883680853491747) (lf 119857371906203) (lf 119857371906203)) (node (lf 16845856947) (lf 9150512897748741242926) (lf 16845856947) (lf 16845856947)) (node (lf 50033349713947) (lf 1044946172882255946) (lf 50033349713947) (lf 50033349713947)) (node (lf 1144052860663316666) (lf 9076689894855773044786) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 100617059377319) (lf 9150404794865009737744) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105521) (lf 8855419042361449857082) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 7748434228663000907788) (lf 17114587351) (lf 17114587351)) (lf 3375385))) (node (node (node (lf 42332338626571) (lf 3359055) (lf 42332338626571) (lf 42332338626571)) (node (lf 11879702673) (lf 9298140883638609985564) (lf 11879702673) (lf 11879702673)) (node (lf 1695823) (lf 945844441829752844) (lf 1695823) (lf 1695823)) (node (lf 16980222125) (lf 90170288537626) (lf 16980222125) (lf 16980222125))) (node (node (lf 14295670937) (lf 3539325) (lf 14295670937) (lf 14295670937)) (node (lf 12819292339) (lf 9371765736944066543656) (lf 12819292339) (lf 12819292339)) (node (lf 1098999269854716114) (lf 1125990077601628196) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310323383) (lf 9076689887159191650340) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 34636696870927) (lf 981897981551394894) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107357) (lf 9371846808334429126708) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855819) (lf 17248878696) (lf 138003407855819) (lf 138003407855819)) (node (lf 2089087) (lf 7748542346939895201862) (lf 2089087) (lf 2089087))) (node (node (lf 7046766631) (lf 5829873772398985314328) (lf 7046766631) (lf 7046766631)) (node (lf 179225630408775) (lf 8855401035659521736776) (lf 179225630408775) (lf 179225630408775)) (node (lf 1826977) (lf 9003056020057410568204) (lf 1826977) (lf 1826977)) (lf 3178789))) (node (node (node (lf 112711552966797) (lf 3375457) (lf 112711552966797) (lf 112711552966797)) (node (lf 133603213615283) (lf 9150368773764572102686) (lf 133603213615283) (lf 133603213615283)) (node (lf 999913480378695822) (lf 801729253887852558) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16443662547) (lf 97866870046746) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282224775) (lf 900799095143424016) (lf 12282224775) (lf 12282224775)) (node (lf 8120639541) (lf 9150512894450206359592) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 1125991174495322145) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 135250937036836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270361) (lf 9371630615761105649680) (lf 270361) (lf 270361)) (node (lf 8523341871) (lf 9298086854736732602422) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 7305550241306580729868) (lf 8389369941) (lf 8389369941)) (node (lf 2105597) (lf 8560235117180634153034) (lf 2105597) (lf 2105597))) (node (node (lf 1044936280432255140) (lf 9372026936926361485336) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5436416071) (lf 8043744299713359953998) (lf 5436416071) (lf 5436416071)) (node (lf 1892547) (lf 7305649321597894688782) (lf 1892547) (lf 1892547)) (lf 3522861)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 1417357) (lf 8043537106642709839900) (lf 1417357) (lf 1417357)) (node (lf 50032947060747) (lf 9298276023513268551766) (lf 50032947060747) (lf 50032947060747)) (node (lf 66527500509225) (lf 7453376396575170412558) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113809185431687) (lf 3375473) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702859460787) (lf 9150485867354883948574) (lf 134702859460787) (lf 134702859460787)) (node (lf 14027399313) (lf 1157522971104264218) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 9224416956638909235226) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 32437673615371) (lf 878304192522305566) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107379) (lf 7600878309163263246382) (lf 12685107379) (lf 12685107379)) (node (lf 14564384921) (lf 1044943976006484038) (lf 14564384921) (lf 14564384921)) (node (lf 13946306041455445885018) (lf 9224317884044176670758) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 125906229436549) (lf 6641584550441164013584) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564857) (lf 8043699252721969889338) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 90169349013516) (lf 6376087583) (lf 6376087583)) (node (lf 3383707) (lf 9076897090125446414440) (lf 3383707) (lf 3383707)))) (node (node (node (lf 145140366901264) (lf 3260743) (lf 145140366901264) (lf 145140366901264)) (node (lf 3288719405) (lf 8855274910680699322396) (lf 3288719405) (lf 3288719405)) (node (lf 5167996941) (lf 141303619682337) (lf 5167996941) (lf 5167996941)) (node (lf 9150634525732254580904) (lf 9076842997451894620174) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 82209907429036952849072140) (lf 3506553) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 7600842277067709333544) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385299) (lf 1157522971775352868) (lf 5973385299) (lf 5973385299)) (node (lf 1684412239320891446) (lf 7453286336677250744356) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1286173) (lf 1144014369366392867) (lf 1286173) (lf 1286173)) (node (lf 4094124085) (lf 8855401021365870575662) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357895706) (lf 1157559258209747018) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 9002920932959310135346) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 127004935774343) (lf 7527172381168909221904) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663171) (lf 9150666026733141884986) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 7453376395475658784780) (lf 17114587295) (lf 17114587295)) (lf 3490073))) (node (node (node (lf 42333143965709) (lf 3195219) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 9372080982320913285148) (lf 16174686381) (lf 16174686381)) (node (lf 12322848423588720623630) (lf 10805673996) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 138554572898476) (lf 6567788572444494970906) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 14295670917) (lf 3539327) (lf 14295670917) (lf 14295670917)) (node (lf 12819292327) (lf 9150422822457658785832) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003847) (lf 891803996489564198) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 9002920925262728740900) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 86441664369572614550798350) (lf 1080983764853276707) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091061) (lf 9371909858729212428340) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675210) (lf 1157562558757945448) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578889951) (lf 9076707920249398837318) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 97318121824421) (lf 8043483061248158040088) (lf 97318121824421) (lf 97318121824421)) (node (lf 127007486189767) (lf 9150566955237920948296) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810593) (lf 9224479999337111142412) (lf 1810593) (lf 1810593)) (lf 3326245))) (node (node (node (lf 918828892453732493) (lf 3490145) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 133053122248883) (lf 8043591150937750011934) (lf 133053122248883) (lf 133053122248883)) (node (lf 7583965263) (lf 1157533965415399438) (lf 7583965263) (lf 7583965263)) (node (lf 16577880243) (lf 7748524308352129875994) (lf 16577880243) (lf 16577880243))) (node (node (lf 100066162573446) (lf 963877532305375248) (lf 100066162573446) (lf 100066162573446)) (node (lf 12416639157) (lf 8855401018067335692328) (lf 12416639157) (lf 12416639157)) (node (lf 14967038151) (lf 891810593559330866) (lf 14967038151) (lf 14967038151)) (node (lf 136905641107641) (lf 7305712385186817523750) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319065) (lf 7379400270195359711248) (lf 1319065) (lf 1319065)) (node (lf 12819325087) (lf 9150548930943806783542) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 78074720927756) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 127556905664586) (lf 3187075) (lf 3187075))) (node (node (lf 1425580) (lf 6346391615862070296604) (lf 1425580) (lf 1425580)) (node (lf 7047028807) (lf 9371909873022863589454) (lf 7047028807) (lf 7047028807)) (node (lf 16443580645) (lf 90169483231246) (lf 16443580645) (lf 16443580645)) (lf 3457327)))) (node (node (node (node (lf 1351813) (lf 3473729) (lf 1351813) (lf 1351813)) (node (lf 26941189316623) (lf 9297933718055750565916) (lf 26941189316623) (lf 26941189316623)) (node (lf 58829174300683) (lf 9298239996915272777818) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803303) (lf 9002902898769591320590) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113811198828687) (lf 3482023) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416622757) (lf 9150512888952648220702) (lf 12416622757) (lf 12416622757)) (node (lf 1522266157846528083) (lf 945844442769276954) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 134705544077493) (lf 9076897047244492931098) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10404368998033204142090) (lf 900827139132686376) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16845873339) (lf 8043618181331607306286) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 1157559257941311558) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140467) (lf 135251071254566) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1026919682362613892) (lf 7379472327789397770256) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1548473) (lf 9371873833230728282170) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 7305658327697637818380) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 137455463252086) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1812045835) (lf 3195211) (lf 1812045835) (lf 1812045835)) (node (lf 3288703017) (lf 7527172387765978988572) (lf 3288703017) (lf 3288703017)) (node (lf 14027432139) (lf 725164211797442572) (lf 14027432139) (lf 14027432139)) (node (lf 199019792785482) (lf 9076897040647423164430) (lf 199019792785482) (lf 199019792785482))) (node (node (lf 7674638256168252850316) (lf 3244411) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11437512784544570728486) (lf 7822230227550390878248) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 7852499029) (lf 945846092506480676) (lf 7852499029) (lf 7852499029)) (node (lf 140204444672231) (lf 9002812838871671652388) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10478164998020239958028) (lf 981894683016511560) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094074925) (lf 9298276001523035996206) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139083) (lf 14093533217) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227422780) (lf 115460666966066) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1035923583082487942) (lf 9150485859658302554128) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 178126521466952) (lf 9372080998813587701818) (lf 178126521466952) (lf 178126521466952)) (node (lf 729169) (lf 7748542315054057996300) (lf 729169) (lf 729169)) (lf 3391773))) (node (node (node (lf 9887797121270329483274) (lf 3342675) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1466419) (lf 9150341752166807830558) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 1107974028415385612) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161131920359472) (lf 8560036932408750424090) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 116560313385092) (lf 119859854393379) (lf 116560313385092) (lf 116560313385092)) (node (lf 9076653869361651925158) (lf 7896107275837910876200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 945847192018108454) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372058511608756486326) (lf 115459727441956) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14966579355) (lf 1144046259834699888) (lf 14966579355) (lf 14966579355)) (node (lf 4228341815) (lf 8043618185729653817398) (lf 4228341815) (lf 4228341815)) (node (lf 9224362949183415074970) (lf 17249026170) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153061709118423230) (lf 9002956972751445442630) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 128105521160359) (lf 7379409281792660979736) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023109831) (lf 9372026963314640552008) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105553) (lf 7748326143371455447054) (lf 2105553) (lf 2105553)) (lf 3309863))) (node (node (node (lf 25839664226315) (lf 3195235) (lf 25839664226315) (lf 25839664226315)) (node (lf 31339638579237) (lf 9150404802561591132190) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448785) (lf 1157536164438687758) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 9076689881661633511450) (lf 2007157) (lf 2007157))) (node (node (lf 117659959279750) (lf 878288799225069596) (lf 117659959279750) (lf 117659959279750)) (node (lf 12416622761) (lf 9150566937645734903848) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 945853783786012705) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 7453376409769309945894) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 417827) (lf 6420178585559972954128) (lf 417827) (lf 417827)) (node (lf 17114325175) (lf 9150566945342316298294) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 6125012663782550487052) (lf 14832853149) (lf 14832853149)) (node (lf 3252619) (lf 134153975529546) (lf 3252619) (lf 3252619))) (node (node (lf 26941055082509) (lf 6862900449926877265948) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906183) (lf 9150666037728258162766) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 7453232281387094294542) (lf 16443547813) (lf 16443547813)) (lf 3277107)))) (node (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 6862999529118679597084) (lf 11879702695) (lf 11879702695)) (node (lf 12175328519691929477130) (lf 9372081016405773746266) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 128108474212521) (lf 9002920913168100835342) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837191354318991) (lf 3277173) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443154597) (lf 8855419026968287068190) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 10805788698) (lf 120410953392339) (lf 120410953392339)) (node (lf 9150688575524852891828) (lf 7305658340891777351716) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 120407194837147) (lf 963877534184423468) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325083) (lf 9371846805035894243374) (lf 12819325083) (lf 12819325083)) (node (lf 51133398278171) (lf 945866983227408458) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204578660539) (lf 7748524321546269409330) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10846928735012546469922) (lf 9297942718657935556624) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1515697) (lf 8043744288718243676218) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 9002758782482003574796) (lf 14967070927) (lf 14967070927)) (lf 3211535))) (node (node (node (lf 5033385995) (lf 3391821) (lf 5033385995) (lf 5033385995)) (node (lf 7583703081) (lf 8043708243428550230044) (lf 7583703081) (lf 7583703081)) (node (lf 13758980237) (lf 801729253753634828) (lf 13758980237) (lf 13758980237)) (node (lf 16174915757) (lf 7305649328194964455450) (lf 16174915757) (lf 16174915757))) (node (node (lf 12147990681) (lf 3416479) (lf 12147990681) (lf 12147990681)) (node (lf 12416639143) (lf 7896026211044618059816) (lf 12416639143) (lf 12416639143)) (node (lf 14832804051) (lf 17248321572) (lf 14832804051) (lf 14832804051)) (node (lf 136905775308983) (lf 7748524313849688014884) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 121508719730843) (lf 981896874993221667) (lf 121508719730843) (lf 121508719730843)) (node (lf 8389107757) (lf 9371765743541136310324) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356819) (lf 1157559258746617938) (lf 138003676356819) (lf 138003676356819)) (node (lf 16980549853) (lf 134152364916786) (lf 16980549853) (lf 16980549853))) (node (node (lf 26940786663461) (lf 9371873810140984098832) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 9150512912042392404040) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 9224281840953506480140) (lf 1827037) (lf 1827037)) (lf 3522845))) (node (node (node (lf 112710479126669) (lf 3539287) (lf 112710479126669) (lf 112710479126669)) (node (lf 1378133375302656034) (lf 7379481342685233922078) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 122609439662223) (lf 738678859104550926) (lf 122609439662223) (lf 122609439662223)) (node (lf 16174948529) (lf 9224119719063502241818) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429708441) (lf 774698303698001936) (lf 14429708441) (lf 14429708441)) (node (lf 3825655833) (lf 9371846801737359360040) (lf 3825655833) (lf 3825655833)) (node (lf 14564384967) (lf 17248337958) (lf 14564384967) (lf 14564384967)) (node (lf 66528440295513) (lf 127554355527716) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8191210140627843104910) (lf 5756068777307456864272) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309039) (lf 9371846809433940754486) (lf 4228309039) (lf 4228309039)) (node (lf 6241869901) (lf 5682236762817187397644) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 134153707094086) (lf 1056893) (lf 1056893))) (node (node (lf 8560118009301034123428) (lf 9371765728147973521432) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8486430125394151096454) (lf 9371900864724097204300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892581) (lf 9076491716680959082510) (lf 1892581) (lf 1892581)) (lf 3375405))) (node (node (node (lf 43433863553039) (lf 3342691) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299813) (lf 7896044219945569435678) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027448525) (lf 10805690382) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 8560235090792355086362) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1777817) (lf 900827138327379996) (lf 1777817) (lf 1777817)) (node (lf 16711622825) (lf 9372026945722454507560) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 11946696754) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 9224263840848648126502) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315075283132653602) (lf 7379409277394614468624) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 516157) (lf 9298276005921082507318) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 8559982881516640485388) (lf 16980353229) (lf 16980353229)) (node (lf 3318163) (lf 127557442535506) (lf 3318163) (lf 3318163))) (node (node (lf 11879686309) (lf 7895918118056491204636) (lf 11879686309) (lf 11879686309)) (node (lf 127557845983430) (lf 9150566961834990714964) (lf 127557845983430) (lf 127557845983430)) (node (lf 16577781959) (lf 9002758783581515202574) (lf 16577781959) (lf 16577781959)) (lf 3424565))))) (node (node (node (node (node (lf 17314365450) (lf 3473719) (lf 17314365450) (lf 17314365450)) (node (lf 1417381) (lf 9371657643955939688476) (lf 1417381) (lf 1417381)) (node (lf 58829174317131) (lf 9371927891819419615318) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642313) (lf 8560090969007209201678) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961593105863934074890) (lf 3457387) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134702591025331) (lf 9371783745845017919518) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948557) (lf 1157515274522755098) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576181) (lf 127553684439066) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 50029859676187) (lf 981891931620196380) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624193450011) (lf 9372026947921477763116) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384981) (lf 909835981346619425) (lf 14564384981) (lf 14564384981)) (node (lf 69827243630651) (lf 9076707902657212792870) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 125905692598437) (lf 9150296708473952649232) (lf 125905692598437) (lf 125905692598437)) (node (lf 1056825) (lf 9150485882748046737466) (lf 1056825) (lf 1056825)) (node (lf 6376087639) (lf 7453223273088327909388) (lf 6376087639) (lf 6376087639)) (node (lf 3482023) (lf 134155988795496) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4899282961) (lf 3342661) (lf 4899282961) (lf 4899282961)) (node (lf 12819226767) (lf 7379535384781250838556) (lf 12819226767) (lf 12819226767)) (node (lf 119860593516738) (lf 88520082333708) (lf 119860593516738) (lf 119860593516738)) (node (lf 9150666052579048063176) (lf 9002956941965119864846) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3288473615) (lf 3408249) (lf 3288473615) (lf 3288473615)) (node (lf 65424767508519) (lf 9372062969021915398174) (lf 65424767508519) (lf 65424767508519)) (node (lf 1089990970819895490) (lf 1157562553523453978) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 69827109511223) (lf 9002758795676143108132) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981886983952629915) (lf 927841584031383587) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 138001260109979) (lf 9298086850338686091310) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694811) (lf 17248632906) (lf 67626072694811) (lf 67626072694811)) (node (lf 1135045111048782010) (lf 7748542335944778924082) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 96218610196615) (lf 9371765723749927010320) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105505) (lf 9150566947541339553850) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 97865930522636) (lf 14967038111) (lf 14967038111)) (lf 3408153))) (node (node (node (lf 42333143932939) (lf 3457359) (lf 42333143932939) (lf 42333143932939)) (node (lf 16174686383) (lf 9371927859933582409756) (lf 16174686383) (lf 16174686383)) (node (lf 44535523139655) (lf 1157540562351046668) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554573095116) (lf 9002749782979330211866) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 12147990661) (lf 3359103) (lf 12147990661) (lf 12147990661)) (node (lf 12282388647) (lf 7379535391378320605224) (lf 12282388647) (lf 12282388647)) (node (lf 1761367) (lf 1157562554194542628) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 7748542328248197529636) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52228882915343) (lf 981902372551442467) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091067) (lf 9371864822732938641460) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 1099005861085216872) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138711704186634616894) (lf 8560199086184591867974) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3288670245) (lf 6198808653873847435288) (lf 3288670245) (lf 3288670245)) (node (lf 179226167279687) (lf 9150548940839411433544) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810649) (lf 134149814779916) (lf 1810649) (lf 1810649)) (lf 3195173))) (node (node (node (lf 774704907479523460) (lf 3408225) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 133603213631667) (lf 9297942726354516951070) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 1157522970298957838) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 9002812833374113513498) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429708423) (lf 918813493921341456) (lf 14429708423) (lf 14429708423)) (node (lf 3825541145) (lf 9371873823335123632168) (lf 3825541145) (lf 3825541145)) (node (lf 14430134471) (lf 1125991177113255974) (lf 14430134471) (lf 14430134471)) (node (lf 136905775554777) (lf 137449960325156) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 270353) (lf 5829873768000938803216) (lf 270353) (lf 270353)) (node (lf 8523341855) (lf 9150539923744552026166) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 7453124193896525578252) (lf 6241820701) (lf 6241820701)) (node (lf 2105593) (lf 115462277578826) (lf 2105593) (lf 2105593))) (node (node (lf 12550791341) (lf 9372062965723380514840) (lf 12550791341) (lf 12550791341)) (node (lf 5973286983) (lf 8855401038958056620110) (lf 5973286983) (lf 5973286983)) (node (lf 1990851) (lf 7453223274187839537166) (lf 1990851) (lf 1990851)) (lf 3359023)))) (node (node (node (node (lf 13020217476) (lf 3375425) (lf 13020217476) (lf 13020217476)) (node (lf 11611185293) (lf 6862963500321660567580) (lf 11611185293) (lf 11611185293)) (node (lf 58829040082955) (lf 9372062999808240975958) (lf 58829040082955) (lf 58829040082955)) (node (lf 1621361844068098088) (lf 7748524301755060109326) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113811198713999) (lf 3408241) (lf 113811198713999) (lf 113811198713999)) (node (lf 12148170917) (lf 9371846796239801221150) (lf 12148170917) (lf 12148170917)) (node (lf 16174948497) (lf 891801247240732698) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 134150754304026) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029859659787) (lf 927828389891694622) (lf 50029859659787) (lf 50029859659787)) (node (lf 103916399648923) (lf 7896026214343152943150) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 1157552660871446598) (lf 14564368585) (lf 14564368585)) (node (lf 13946306041455445884986) (lf 127554489745446) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 810742502202318980) (lf 7379454313390888255504) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564849) (lf 7896134307331279798330) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 9002749775282748817420) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 9224471042715391262824) (lf 3178761) (lf 3178761)))) (node (node (node (lf 145140367032336) (lf 3293511) (lf 145140367032336) (lf 145140367032336)) (node (lf 3288719401) (lf 9150422815860589019164) (lf 3288719401) (lf 3288719401)) (node (lf 5436448781) (lf 134151224172660) (lf 5436448781) (lf 5436448781)) (node (lf 9150666052579047833768) (lf 134149948997646) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 97316511015053) (lf 3539321) (lf 97316511015053) (lf 97316511015053)) (node (lf 65425170161703) (lf 7895990182247599030312) (lf 65425170161703) (lf 65425170161703)) (node (lf 6241820755) (lf 891802896977936420) (lf 6241820755) (lf 6241820755)) (node (lf 1684415537855774774) (lf 7748434241857140441124) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10478020867438799962124) (lf 1144021519950659638) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124077) (lf 9150548926545760272430) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 1157560357721391178) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 9076707909254282559538) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 127005875364007) (lf 7600959357463881646096) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728707) (lf 9298239979323086733370) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 7748524300655548481548) (lf 778329) (lf 778329)) (lf 3522841))) (node (node (node (lf 42334217707533) (lf 3227987) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 6862945487022662680606) (lf 11879653521) (lf 11879653521)) (node (lf 12322848423588720590862) (lf 9396297740) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 138553767592108) (lf 7305658335394219212826) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 98966516727940) (lf 107212047671312) (lf 98966516727940) (lf 98966516727940)) (node (lf 135802505322663) (lf 9297996775047603634216) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 1157533967026012198) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957968232630) (lf 9076707901557701165092) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10551960982613844549646) (lf 1117012562409111587) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12684992669) (lf 9372026952319524274228) (lf 12684992669) (lf 12684992669)) (node (lf 8191345281055680184474) (lf 17248977012) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578889919) (lf 9224281872839343685702) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 101716168335525) (lf 9371648634557661675544) (lf 101716168335525) (lf 101716168335525)) (node (lf 113812943986823) (lf 9298140907827865796680) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777873) (lf 6051225688587089690638) (lf 1777873) (lf 1777873)) (lf 3162407))) (node (node (node (lf 918828892453707908) (lf 3514795) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 133053390684339) (lf 6863008537417445982238) (lf 133053390684339) (lf 133053390684339)) (node (lf 5436465169) (lf 909805195020738574) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 8560181047596826542106) (lf 16846315731) (lf 16846315731))) (node (node (lf 117658348617862) (lf 981863889644052496) (lf 117658348617862) (lf 117658348617862)) (node (lf 12416639145) (lf 9150548923247225389096) (lf 12416639145) (lf 12416639145)) (node (lf 16577650887) (lf 891810591411847218) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 7453286337776762372134) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319057) (lf 8043483056850111528976) (lf 1319057) (lf 1319057)) (node (lf 17114325179) (lf 9298122883533751631926) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 9002650696090946486284) (lf 14832853205) (lf 14832853205)) (node (lf 3195139) (lf 9003056054142271029322) (lf 3195139) (lf 3195139))) (node (node (lf 1523884) (lf 6420178592157042720796) (lf 1523884) (lf 1523884)) (node (lf 7047094345) (lf 9150566958536455831630) (lf 7047094345) (lf 7047094345)) (node (lf 15638241445) (lf 9002749776382260445198) (lf 15638241445) (lf 15638241445)) (lf 3506479)))) (node (node (node (node (lf 1171591) (lf 3506497) (lf 1171591) (lf 1171591)) (node (lf 34637770711055) (lf 6862972507520915324956) (lf 34637770711055) (lf 34637770711055)) (node (lf 58829979607051) (lf 9372026973210245202010) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789404841) (lf 7748542316153569624078) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 783713206245908614) (lf 3506545) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702591025317) (lf 9371873817837565493278) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823237144659) (lf 1157540563290570778) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298276040563618513108) (lf 9224470999834437779482) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10404369013426366930954) (lf 981877083783626787) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 138001394393243) (lf 7600959373956556062766) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564270233) (lf 1126008769299300422) (lf 14564270233) (lf 14564270233)) (node (lf 140204713140411) (lf 137450094542886) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1026919682631049348) (lf 7379481334988652527632) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1548465) (lf 8043735281518988918842) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 7453232280287582666764) (lf 6375989279) (lf 6375989279)) (lf 3178765))) (node (node (node (lf 5033271307) (lf 3244363) (lf 5033271307) (lf 5033271307)) (node (lf 3288702993) (lf 8043681221830785957916) (lf 3288702993) (lf 3288702993)) (node (lf 114912724082829) (lf 738678858970333196) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517093) (lf 9224470993237368012814) (lf 16980517093) (lf 16980517093))) (node (node (lf 936845490254913678) (lf 3277179) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 101717107957927) (lf 8855247895680004816936) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262711230546) (lf 1157540563961659428) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204444672215) (lf 9076599815166644076580) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10537361549) (lf 1117002666804314147) (lf 10537361549) (lf 10537361549)) (node (lf 4094074909) (lf 9372062977818008420398) (lf 4094074909) (lf 4094074909)) (node (lf 121510733373595) (lf 14094180434) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025498824769596) (lf 127555295051826) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1035927981128999046) (lf 9371846788543219826704) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 21743894600) (lf 9150503904843137646664) (lf 21743894600) (lf 21743894600)) (node (lf 1056857) (lf 8560199054298754662412) (lf 1056857) (lf 1056857)) (lf 3440925))) (node (node (node (lf 86321394720901) (lf 3391829) (lf 86321394720901) (lf 86321394720901)) (node (lf 32439284441139) (lf 6862963501421172195358) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439695047) (lf 1157560353560641548) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161131920359472) (lf 91269800181786) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 116560313417860) (lf 684626310546522128) (lf 116560313417860) (lf 116560313417860)) (node (lf 1515577) (lf 8043681228427855724584) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 1157540564095877158) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 9002956954059747770404) (lf 2039929) (lf 2039929))) (node (node (lf 122606218076303) (lf 1144050657881211000) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 9297996782744185028662) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956382669815962) (lf 1157560360539963508) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153061708849987774) (lf 9076743949046417866822) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 128104984289445) (lf 8043492068447412797464) (lf 128104984289445) (lf 128104984289445)) (node (lf 127007486173319) (lf 9298276015816687157320) (lf 127007486173319) (lf 127007486173319)) (node (lf 1712289) (lf 8559982882616152113166) (lf 1712289) (lf 1712289)) (lf 3326247))) (node (node (node (lf 43431850270731) (lf 3228003) (lf 43431850270731) (lf 43431850270731)) (node (lf 33538661834789) (lf 7379535385880762466334) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965257) (lf 945844441963970574) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 9224263834251578359834) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 774704900767768604) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 9298140890235679752232) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 945853786940391474) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 7748524314949199642662) (lf 2056315) (lf 2056315))) (node (node (lf 1351717) (lf 6641539514444890226704) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 9298140897932261146678) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 6567734521552385032204) (lf 14832804045) (lf 14832804045)) (node (lf 3260675) (lf 135253487173706) (lf 3260675) (lf 3260675))) (node (node (lf 11068316686594672459788) (lf 7379409283991684235292) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1044953874766045382) (lf 9372026966613175435342) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577798375) (lf 7748380186566983991310) (lf 16577798375) (lf 16577798375)) (lf 3309875)))) (node (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 11879702671) (lf 8043591149838238384156) (lf 11879702671) (lf 11879702671)) (node (lf 12175328519692063694858) (lf 9298276037806919712880) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 136905372803273) (lf 9076707889463073259534) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837191354310790) (lf 3309941) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 9002857885867424759972) (lf 9150566932148176764958) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 133605092925651) (lf 10335821850) (lf 133605092925651) (lf 133605092925651)) (node (lf 9298262528114529304756) (lf 7453232293481722200100) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 120409073885339) (lf 981879282806915107) (lf 120409073885339) (lf 120409073885339)) (node (lf 16845889723) (lf 7896134300734210031662) (lf 16845889723) (lf 16845889723)) (node (lf 52232909905947) (lf 945866981079924810) (lf 52232909905947) (lf 52232909905947)) (node (lf 138005018534075) (lf 8560181060790966075442) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1324083581899038754) (lf 9371729694952907980816) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1515681) (lf 9150548933142830039098) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 9224119711366920847372) (lf 17114587355) (lf 17114587355)) (lf 3375377))) (node (node (node (lf 1155085) (lf 3457357) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 8043735265026314502172) (lf 7583703057) (lf 7583703057)) (node (lf 14027432077) (lf 1157522970164740108) (lf 14027432077) (lf 14027432077)) (node (lf 16980418765) (lf 7453223280784909303834) (lf 16980418765) (lf 16980418765))) (node (node (lf 14295474329) (lf 3441021) (lf 14295474329) (lf 14295474329)) (node (lf 135802102669479) (lf 8043600163634562908200) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416787) (lf 1098968479837356068) (lf 16443416787) (lf 16443416787)) (node (lf 140204310421719) (lf 8560181053094384680996) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12684861581) (lf 1144026463994478627) (lf 12684861581) (lf 12684861581)) (node (lf 8389107741) (lf 8043618184630142189620) (lf 8389107741) (lf 8389107741)) (node (lf 122610245066907) (lf 1157560358258262098) (lf 122610245066907) (lf 122610245066907)) (node (lf 16980549821) (lf 135251876560946) (lf 16980549821) (lf 16980549821))) (node (node (lf 31338833174565) (lf 9372026932528314974224) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834058006599) (lf 9150539933640156676168) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827033) (lf 8560235083095773691916) (lf 1827033) (lf 1827033)) (lf 3359007))) (node (node (node (lf 112711552868493) (lf 3391835) (lf 112711552868493) (lf 112711552868493)) (node (lf 1378133375436873762) (lf 7895990176750040891422) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 999913480378728646) (lf 1157515273717448718) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1153054011328954544) (lf 7305712378589747757082) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 12282175623) (lf 783705503086960656) (lf 12282175623) (lf 12282175623)) (node (lf 8120639543) (lf 7896134297435675148328) (lf 8120639543) (lf 8120639543)) (node (lf 16577667287) (lf 1157559255793827878) (lf 16577667287) (lf 16577667287)) (node (lf 113643749955258445950812216) (lf 9003056033251550101540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1318945) (lf 5829855753602429288464) (lf 1318945) (lf 1318945)) (node (lf 4228309023) (lf 7822347328837284118582) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 6051171644292049518604) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 135253218738246) (lf 1056889) (lf 1056889))) (node (node (lf 1044931881915957412) (lf 8043618169236979400728) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8486466154191170060422) (lf 9372026965513663807564) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990885) (lf 9224065669270903930894) (lf 1990885) (lf 1990885)) (lf 3391789))) (node (node (node (lf 25840603750411) (lf 3178857) (lf 25840603750411) (lf 25840603750411)) (node (lf 11363464596172608782372) (lf 8043618172535514284062) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448521) (lf 17248141326) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768820) (lf 115459056353306) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 14564139161) (lf 918820090991108124) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 9372062974519473537064) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 17248436274) (lf 5973385241) (lf 5973385241)) (node (lf 68727732002907) (lf 7748542329347709157414) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1315079681179164706) (lf 7600770206279531741200) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 516153) (lf 9372062982216054931510) (lf 516153) (lf 516153)) (node (lf 14832738461) (lf 84671790792716) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 9003056058540317540434) (lf 3326211) (lf 3326211))) (node (node (lf 11879686285) (lf 8043492070646436053020) (lf 11879686285) (lf 11879686285)) (node (lf 1044953874766045382) (lf 9372026969911710318676) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577781927) (lf 9224119712466432475150) (lf 16577781927) (lf 16577781927)) (lf 3506485))))) (node (node (node (node (node (lf 1106053) (lf 3522871) (lf 1106053) (lf 1106053)) (node (lf 12684992653) (lf 6862945485923151052828) (lf 12684992653) (lf 12684992653)) (node (lf 43435877294091) (lf 9150666042126304673878) (lf 43435877294091) (lf 43435877294091)) (node (lf 66528037642281) (lf 97866064740366) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87420906365063) (lf 3506539) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915996995749) (lf 7600959365160463040542) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432081) (lf 747686059164614682) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 9003056027753991962650) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 50029725442059) (lf 1135014318951071772) (lf 50029725442059) (lf 50029725442059)) (node (lf 67623924949019) (lf 9372062976718496792620) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384969) (lf 909835985037639750) (lf 14564384969) (lf 14564384969)) (node (lf 69827243499579) (lf 9224281855247157641254) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 99517145063557) (lf 9297870661063897497616) (lf 99517145063557) (lf 99517145063557)) (node (lf 96718788214909369626001440) (lf 9298059835337991585850) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 7748371178268217606156) (lf 6376087631) (lf 6376087631)) (node (lf 3514795) (lf 135255500439656) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4899282969) (lf 3162439) (lf 4899282969) (lf 4899282969)) (node (lf 855780697969049742) (lf 7527109337371195686940) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1679437) (lf 141302814277665) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 127552879132686) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5435957263) (lf 3424633) (lf 5435957263) (lf 5435957263)) (node (lf 34638307680295) (lf 9372080983420424912926) (lf 34638307680295) (lf 34638307680295)) (node (lf 1089990970954113218) (lf 747687708901818404) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440148023) (lf 9224119724561060380708) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 119859250954395) (lf 981884780365135907) (lf 119859250954395) (lf 119859250954395)) (node (lf 16845856923) (lf 9371873826633658515502) (lf 16845856923) (lf 16845856923)) (node (lf 67626072629275) (lf 1098989367538040865) (lf 67626072629275) (lf 67626072629275)) (node (lf 1144052310303523002) (lf 8560199075189475590194) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 127005338443943) (lf 7379535378184181071888) (lf 127005338443943) (lf 127005338443943)) (node (lf 9445588753034933305504) (lf 9298140900131284402234) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 9076599801972504543244) (lf 17114587343) (lf 17114587343)) (lf 3424537))) (node (node (node (lf 42334217674763) (lf 3490127) (lf 42334217674763) (lf 42334217674763)) (node (lf 11879686313) (lf 9372026939125384740892) (lf 11879686313) (lf 11879686313)) (node (lf 44535523106831) (lf 1044923633632083980) (lf 44535523106831) (lf 44535523106831)) (node (lf 138554573095084) (lf 9076536759274302636058) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14295474309) (lf 3383707) (lf 14295474309) (lf 14295474309)) (node (lf 135801968418983) (lf 8043618178033072422952) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587207) (lf 801732003941990438) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805189939383) (lf 8560199067492894195748) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 52231030431771) (lf 981902379597906006) (lf 52231030431771) (lf 52231030431771)) (node (lf 12685058221) (lf 9150512901047276126260) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855771) (lf 1157559260223012968) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889002893577273406) (lf 111063962566726) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 7046766629) (lf 6862891440528599253016) (lf 7046766629) (lf 7046766629)) (node (lf 179226167328839) (lf 9371909869724328706120) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810641) (lf 135249326424076) (lf 1810641) (lf 1810641)) (lf 3260709))) (node (node (node (lf 918820095555379332) (lf 3440993) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102266796671155) (lf 9371729702649489375262) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465229) (lf 891801246435426318) (lf 5436465229) (lf 5436465229)) (node (lf 16846348531) (lf 9076599809669085937690) (lf 16846348531) (lf 16846348531))) (node (node (lf 14429905055) (lf 927820693310300176) (lf 14429905055) (lf 14429905055)) (node (lf 8120639529) (lf 9150539916047970631720) (lf 8120639529) (lf 8120639529)) (node (lf 16577650899) (lf 1125991174965772326) (lf 16577650899) (lf 16577650899)) (node (lf 136905775554745) (lf 9224471005331995918372) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319071) (lf 6198808649475800924176) (lf 1319071) (lf 1319071)) (node (lf 12819325111) (lf 9371900852629469298742) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 7748272099076415275020) (lf 8389369933) (lf 8389369933)) (node (lf 2105585) (lf 9002956974950468698186) (lf 2105585) (lf 2105585))) (node (node (lf 12483674284) (lf 9372080980121890029592) (lf 12483674284) (lf 12483674284)) (node (lf 7047028807) (lf 9150548944137946316878) (lf 7047028807) (lf 7047028807)) (node (lf 133056343867586) (lf 7748371179367729233934) (lf 133056343867586) (lf 133056343867586)) (lf 3408175)))) (node (node (node (node (lf 1155205) (lf 3408193) (lf 1155205) (lf 1155205)) (node (lf 12684992653) (lf 7379472334386467536924) (lf 12684992653) (lf 12684992653)) (node (lf 58829979639883) (lf 9372081014206750490710) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621357445551554600) (lf 8560181040999756775438) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113810124955783) (lf 3441009) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573477) (lf 8043699237328807100446) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 909815645750247450) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 135250265948186) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 50031738740763) (lf 981871586225446942) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393267) (lf 9150404811357684154414) (lf 138001394393267) (lf 138001394393267)) (node (lf 16711885013) (lf 13288874054) (lf 16711885013) (lf 16711885013)) (node (lf 13946297033705294348346) (lf 9003056034351061729318) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1026919682631073957) (lf 8043537100045640073232) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1564833) (lf 8043708259921224646714) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 9076536751577721241612) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 135256305746036) (lf 3211529) (lf 3211529)))) (node (node (node (lf 145140367032344) (lf 3342663) (lf 145140367032344) (lf 145140367032344)) (node (lf 3288719377) (lf 9297996768450533867548) (lf 3288719377) (lf 3288719377)) (node (lf 6241755149) (lf 725157614727577612) (lf 6241755149) (lf 6241755149)) (node (lf 9150666052578913616040) (lf 135249460641806) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 114908697059469) (lf 3187075) (lf 114908697059469) (lf 114908697059469)) (node (lf 11437260579666835947558) (lf 8855220874082240544808) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 7852433491) (lf 909817295487451172) (lf 7852433491) (lf 7852433491)) (node (lf 136905775538391) (lf 8560090981101837107236) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10478164982626875817996) (lf 981886979388424227) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4094124061) (lf 9371909855430677545006) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 1157562556744679498) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227619388) (lf 9224281861844227407922) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 127005338427527) (lf 7822320286348798918672) (lf 127005338427527) (lf 127005338427527)) (node (lf 5704884297) (lf 9298276008120105762874) (lf 5704884297) (lf 5704884297)) (node (lf 761945) (lf 108861046964236) (lf 761945) (lf 761945)) (lf 3244315))) (node (node (node (lf 42334217805837) (lf 3277139) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 7379454321087469649950) (lf 16174686377) (lf 16174686377)) (node (lf 114912858300615) (lf 17248124940) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 7453232287984164061210) (lf 1974385) (lf 1974385))) (node (node (lf 116558702772356) (lf 107212852977692) (lf 116558702772356) (lf 116558702772356)) (node (lf 16577454263) (lf 9371783751342576058408) (lf 16577454263) (lf 16577454263)) (node (lf 12617996333166656897094) (lf 909818389160312865) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9150697582724241866934) (lf 9224281854147646013476) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10671579279) (lf 1135026961187029027) (lf 10671579279) (lf 10671579279)) (node (lf 16980091053) (lf 9372062981116543303732) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675162) (lf 16510099574) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061709118619838) (lf 8560235114981610897478) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 128104447402149) (lf 6198817661073102192664) (lf 128104447402149) (lf 128104447402149)) (node (lf 127008023060679) (lf 9371927884122838220872) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105561) (lf 6125012664882062114830) (lf 2105561) (lf 2105561)) (lf 3211559))) (node (node (node (lf 1171471) (lf 3539297) (lf 1171471) (lf 1171471)) (node (lf 133053390700723) (lf 7379517371482252951582) (lf 133053390700723) (lf 133053390700723)) (node (lf 5436448841) (lf 909815644944941070) (lf 5436448841) (lf 5436448841)) (node (lf 16846315699) (lf 108861986488346) (lf 16846315699) (lf 16846315699))) (node (node (lf 117659959279768) (lf 1135014318145765392) (lf 117659959279768) (lf 117659959279768)) (node (lf 12416639129) (lf 9371909852132142661672) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 1157533967831318578) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 8560090982201348735014) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 303139) (lf 9371648630159615164432) (lf 303139) (lf 303139)) (node (lf 12819292335) (lf 9371909859828724056118) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 9224011624975863758860) (lf 14832853197) (lf 14832853197)) (node (lf 3219847) (lf 9076843030437243453514) (lf 3219847) (lf 3219847))) (node (node (lf 1523886) (lf 6641539521041959993372) (lf 1523886) (lf 1523886)) (node (lf 860233) (lf 9298140911126400680014) (lf 860233) (lf 860233)) (node (lf 2007269) (lf 6567788565847425204238) (lf 2007269) (lf 2007269)) (lf 3162419)))) (node (node (node (node (lf 11208351879) (lf 3522881) (lf 11208351879) (lf 11208351879)) (node (lf 11142112670088899641358) (lf 7379481341585722294300) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12175256455500821782538) (lf 9298276025712291807322) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 128108608430249) (lf 8560199055398266290190) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394321764486) (lf 3539313) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443187381) (lf 8043735266125826129950) (lf 16443187381) (lf 16443187381)) (node (lf 185823505580115) (lf 1157552657918656538) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298276040563618513076) (lf 9224480007033692536858) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10404369013426501148682) (lf 1135014319756378152) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325107) (lf 8855337970971087274030) (lf 12819325107) (lf 12819325107)) (node (lf 16711884953) (lf 1157562556476244038) (lf 16711884953) (lf 16711884953)) (node (lf 139105067229371) (lf 9224471006431507546150) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1368103) (lf 7895990169053459496976) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 9150539925943575281722) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 7748380185467472363532) (lf 8523603999) (lf 8523603999)) (lf 3244301))) (node (node (node (lf 1812062219) (lf 3293515) (lf 1812062219) (lf 1812062219)) (node (lf 7583703085) (lf 9371846795140289593372) (lf 7583703085) (lf 7583703085)) (node (lf 14832738507) (lf 1157515273583230988) (lf 14832738507) (lf 14832738507)) (node (lf 16980517069) (lf 6125057707475405668378) (lf 16980517069) (lf 16980517069))) (node (node (lf 936845490254913676) (lf 3375485) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12416639155) (lf 9150395800859894513704) (lf 12416639155) (lf 12416639155)) (node (lf 134704738771155) (lf 1157552658589745188) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672183) (lf 9224173767756588924964) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12684861595) (lf 1135017070347386952) (lf 12684861595) (lf 12684861595)) (node (lf 8389107765) (lf 9372080992216517935150) (lf 8389107765) (lf 8389107765)) (node (lf 138003542139035) (lf 14093918290) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980599029) (lf 9003056040948131495986) (lf 16980599029) (lf 16980599029))) (node (node (lf 1035927981531652230) (lf 7896134284241535614992) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 21743960136) (lf 9371864833728054919240) (lf 21743960136) (lf 21743960136)) (node (lf 1056849) (lf 111060070252556) (lf 1056849) (lf 1056849)) (lf 3473693))) (node (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (node (lf 11289668611578937106466) (lf 8043555122140730982430) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 113813078204559) (lf 1157562552583929868) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175145169) (lf 9002758790178584969242) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671562887) (lf 702640709056036880) (lf 10671562887) (lf 10671562887)) (node (lf 3825655861) (lf 9150485872852442087464) (lf 3825655861) (lf 3825655861)) (node (lf 14564384979) (lf 1157552658723962918) (lf 14564384979) (lf 14564384979)) (node (lf 66528440393833) (lf 9076743930354720194596) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12819095695) (lf 1144052852273938467) (lf 12819095695) (lf 12819095695)) (node (lf 4228341791) (lf 8855337975369133785142) (lf 4228341791) (lf 4228341791)) (node (lf 1810525) (lf 1157562559563251828) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 127556637229126) (lf 2105473) (lf 2105473))) (node (node (lf 128105521160357) (lf 8043537104443686584344) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466157489772093634) (lf 9372062992111659581512) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 9445732885817342951584) (lf 84671925010446) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3424553))) (node (node (node (lf 25840603766799) (lf 3260771) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987412517) (lf 7527109338470707314718) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 1157540562485264398) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 111061009776666) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1261056277933719577) (lf 878296495806578716) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 16711622837) (lf 9371927866530652176424) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 1157540564901183538) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979499) (lf 108862791794726) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 29140078370853) (lf 6715326490739862650896) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 9150666024534118629430) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 7305604284502109274124) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 137452510462026) (lf 3285391) (lf 3285391))) (node (node (lf 1351112876781576228) (lf 7526983236581629083676) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 118761216090310) (lf 9372062995410194464846) (lf 118761216090310) (lf 118761216090310)) (node (lf 15638257863) (lf 8560036925811680657422) (lf 15638257863) (lf 15638257863)) (lf 3326259)))) (node (node (node (node (lf 13356032135) (lf 3227973) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 6863008536317934354460) (lf 97318524477583) (lf 97318524477583)) (node (lf 120410416455883) (lf 9372063014101892137072) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803241) (lf 9224281842053018107918) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 3342709) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 9298140884738121613342) (lf 1499191) (lf 1499191)) (node (lf 133605361377491) (lf 17248239642) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040562678857908) (lf 7748380198661611896868) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120409073901723) (lf 927837185984806947) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001528610971) (lf 8043708253324154880046) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909840411) (lf 1157540566511796298) (lf 52232909840411) (lf 52232909840411)) (node (lf 1144052860663513306) (lf 108863597101106) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1324087979945549858) (lf 7379508356586416799760) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 2105529) (lf 9298122885732774887482) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 7305712370893166362636) (lf 14967070879) (lf 14967070879)) (lf 3457297))) (node (node (node (lf 15944059559947) (lf 3490125) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879702701) (lf 8855419025868775440412) (lf 11879702701) (lf 11879702701)) (node (lf 14832738445) (lf 891801246301208588) (lf 14832738445) (lf 14832738445)) (node (lf 16980418733) (lf 7748371185964799000602) (lf 16980418733) (lf 16980418733))) (node (node (lf 12147957893) (lf 3473789) (lf 12147957893) (lf 12147957893)) (node (lf 16577405111) (lf 8855256902879259574312) (lf 16577405111) (lf 16577405111)) (node (lf 16443449557) (lf 1157559255659610148) (lf 16443449557) (lf 16443449557)) (node (lf 135805995245751) (lf 108862657576996) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8117414157133615939724) (lf 963883575726948387) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107381) (lf 7822320306140008218676) (lf 12685107381) (lf 12685107381)) (node (lf 138003676356811) (lf 1126015366369067090) (lf 138003676356811) (lf 138003676356811)) (node (lf 139104664395965) (lf 137450899849266) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 2751782949) (lf 9372062961325334003728) (lf 2751782949) (lf 2751782949)) (node (lf 1468220762757857351) (lf 9298113886230101524552) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827025) (lf 115458116829196) (lf 1827025) (lf 1827025)) (lf 3408159))) (node (node (node (lf 112710479093893) (lf 3539291) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816619602099) (lf 8043564129339985739806) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191291231262545068174) (lf 747686058359308302) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 7748434236359582302234) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429659271) (lf 810727101253836816) (lf 14429659271) (lf 14429659271)) (node (lf 3825639465) (lf 8043708250025619996712) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631495) (lf 1107976778603741222) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955258445145505848) (lf 9076843009546522525732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270367) (lf 6862873421732043227152) (lf 270367) (lf 270367)) (node (lf 8523341879) (lf 7896134305132256542774) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 6124958620587021942796) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 137452242026566) (lf 1056881) (lf 1056881))) (node (node (lf 1044936279962468516) (lf 8043681219631762702360) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8486466157489704943750) (lf 9372062994310682837068) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876163) (lf 6125057700878335901710) (lf 1876163) (lf 1876163)) (lf 3440941))) (node (node (node (lf 43433863536651) (lf 3211625) (lf 43433863536651) (lf 43433863536651)) (node (lf 11363716799950966136882) (lf 8855274911780210950174) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948559) (lf 1157559254183215118) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 9002956948562189631514) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1269787) (lf 954870333855924252) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9372080988917983051816) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 1157559256599134258) (lf 8120901705) (lf 8120901705)) (node (lf 68727732002875) (lf 8560199068592405823526) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1315079681447600162) (lf 7895918111459421437968) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 516145) (lf 9372080996614564446262) (lf 516145) (lf 516145)) (node (lf 16980353181) (lf 6125057699778824273932) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 9076843034835289964626) (lf 3350935) (lf 3350935))) (node (node (lf 1450157) (lf 8855148809891132719132) (lf 1450157) (lf 1450157)) (node (lf 127557846040777) (lf 9372081013107238862932) (lf 127557846040777) (lf 127557846040777)) (node (lf 15503777959) (lf 7305712371992677990414) (lf 15503777959) (lf 15503777959)) (lf 3359031))))) (node (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (node (lf 1548461) (lf 7379454319987958022172) (lf 1548461) (lf 1548461)) (node (lf 58829979623499) (lf 9372026971011221946454) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129453998121) (lf 9076599803072016171022) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 96216999387271) (lf 3285391) (lf 96216999387271) (lf 96216999387271)) (node (lf 12685058227) (lf 8043681222930297585694) (lf 12685058227) (lf 12685058227)) (node (lf 16174948553) (lf 1157516374034399258) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 9076843004048964386842) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 50031738724379) (lf 783713199668355102) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455804051482) (lf 7600869301964008489006) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885015) (lf 945864784204152902) (lf 16711885015) (lf 16711885015)) (node (lf 67627146502203) (lf 115459861659686) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 125906229502117) (lf 9371657637358869921808) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564861) (lf 9371846811632964010042) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 8560027917512914272268) (lf 8523604059) (lf 8523604059)) (node (lf 3547567) (lf 137454523727976) (lf 3547567) (lf 3547567)))) (node (node (node (lf 145138219417616) (lf 3211591) (lf 145138219417616) (lf 145138219417616)) (node (lf 1450033) (lf 8043618171436002656284) (lf 1450033) (lf 1450033)) (node (lf 5436448843) (lf 2105377) (lf 5436448843) (lf 5436448843)) (node (lf 8855486620552901755048) (lf 9003056021156922195982) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436219409) (lf 3449251) (lf 5436219409) (lf 5436219409)) (node (lf 65425170161715) (lf 7379481348182792060968) (lf 65425170161715) (lf 65425170161715)) (node (lf 1744981) (lf 801730904430362660) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 7305712384087305895972) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 119859250970779) (lf 981891933365026870) (lf 119859250970779) (lf 119859250970779)) (node (lf 9224227824150620029082) (lf 9371900848231422787630) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104575551798932480008470554) (lf 1098989368410800202) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2072701) (lf 111062620389426) (lf 2072701) (lf 2072701))) (node (node (lf 127005875314855) (lf 8043618164838932889616) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630403) (lf 9371927876426256826426) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 9224173754562449391628) (lf 14966972575) (lf 14966972575)) (lf 3473689))) (node (node (node (lf 24740957921293) (lf 3162451) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 9372062967922403770396) (lf 11879686289) (lf 11879686289)) (node (lf 43435743043599) (lf 9395511308) (lf 43435743043599) (lf 43435743043599)) (node (lf 131956697825452) (lf 9224110711864247484442) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 14295670941) (lf 3473791) (lf 14295670941) (lf 14295670941)) (node (lf 16577388723) (lf 8855274917277769089064) (lf 16577388723) (lf 16577388723)) (node (lf 65426915254343) (lf 1157522971909570598) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372063017957968363734) (lf 111061680865316) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10551960982613844549658) (lf 1135024766928781398) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 12685058205) (lf 9150539922645040398388) (lf 12685058205) (lf 12685058205)) (node (lf 138003407790235) (lf 1157560359734657128) (lf 138003407790235) (lf 138003407790235)) (node (lf 14093889002893308837950) (lf 9002920943954426413126) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 89464347826477860678582308) (lf 7379400274593406222360) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 118211393167559) (lf 8855419050058031251528) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 137448349712396) (lf 2105565) (lf 2105565)) (lf 3309861))) (node (node (node (lf 918828891648401540) (lf 3473761) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1089973376620331187) (lf 6862999530218191224862) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436465225) (lf 891790800202547214) (lf 5436465225) (lf 5436465225)) (node (lf 16577880275) (lf 9224173762259030786074) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905031) (lf 963849490866135056) (lf 14429905031) (lf 14429905031)) (node (lf 8120639513) (lf 9298113868637915480104) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 1157562554328760358) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641238713) (lf 9224480012531250675748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1319069) (lf 6862891436130552741904) (lf 1319069) (lf 1319069)) (node (lf 12819325103) (lf 8855401025763917086774) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 8559928838321111941132) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 9076743951245441122378) (lf 3162371) (lf 3162371))) (node (node (lf 12483674284) (lf 6198817663272125448220) (lf 12483674284) (lf 12483674284)) (node (lf 598087) (lf 9298122896727891165262) (lf 598087) (lf 598087)) (node (lf 1908965) (lf 8560027918612425900046) (lf 1908965) (lf 1908965)) (lf 3440943)))) (node (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 8043555121041219354652) (lf 1433647) (lf 1433647)) (node (lf 50033081278475) (lf 9150666044325327929434) (lf 50033081278475) (lf 50033081278475)) (node (lf 1621361843598065704) (lf 108861181181966) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198697607) (lf 3457393) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443154611) (lf 7896134291938117009438) (lf 16443154611) (lf 16443154611)) (node (lf 50033618231379) (lf 1157536165243994138) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664461493) (lf 137449289236506) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 50031738707979) (lf 981891931754414110) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107355) (lf 7600896323561772761134) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 17248600134) (lf 14564368537) (lf 14564368537)) (node (lf 13946306040904549089338) (lf 134151559610406) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1026915284316102788) (lf 9150341744470226436112) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105535) (lf 9298086856935755857978) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 6567788564747913576460) (lf 6376054815) (lf 6376054815)) (node (lf 3293449) (lf 137455329034356) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006739467) (lf 3162443) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 9371783744745506291740) (lf 7583703087) (lf 7583703087)) (node (lf 12249052440094493458444) (lf 1157503178955145228) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 8255266891) (lf 137448483930126) (lf 8255266891) (lf 8255266891))) (node (node (lf 792721505079378060) (lf 3219847) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 93696104730989123407855654) (lf 9150368779262130241576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852466261) (lf 1157536165915082788) (lf 7852466261) (lf 7852466261)) (node (lf 136905775538359) (lf 97867541135396) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10478164998020239958042) (lf 981891933633462330) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8389107771) (lf 9150666020136072118318) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 1157552661676752978) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 8560235103986494619698) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 819750800968704134) (lf 8043681215233716191248) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 178126521466952) (lf 9372062984415078187066) (lf 178126521466952) (lf 178126521466952)) (node (lf 761937) (lf 9002902897670079692812) (lf 761937) (lf 761937)) (lf 3277083))) (node (node (node (lf 9887797112474236461066) (lf 3293523) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16174686353) (lf 8043537107742221467678) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 1157559254048997388) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395039200477232) (lf 7748380193164053757978) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 116560313417880) (lf 112163272884259) (lf 116560313417880) (lf 116560313417880)) (node (lf 16577388711) (lf 7600959370658021179432) (lf 16577388711) (lf 16577388711)) (node (lf 12618104422856315822150) (lf 909818392851595302) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9372063017957162926262) (lf 8560235096289913225252) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12819095707) (lf 1144034160575987747) (lf 12819095707) (lf 12819095707)) (node (lf 16980091037) (lf 9372080995515052818484) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029609626) (lf 17248993398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099733975230) (lf 115462009143366) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128104984289447) (lf 6862900447727854010392) (lf 128104984289447) (lf 128104984289447)) (node (lf 127007083520135) (lf 9298239987019668127816) (lf 127007083520135) (lf 127007083520135)) (node (lf 1777825) (lf 6567734522651896659982) (lf 1777825) (lf 1777825)) (lf 3260711))) (node (node (node (lf 17043571204107) (lf 3162467) (lf 17043571204107) (lf 17043571204107)) (node (lf 1482805) (lf 8043600158137004769310) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 909805198712061966) (lf 7583965261) (lf 7583965261)) (node (lf 16309182643) (lf 9002902905366661087258) (lf 16309182643) (lf 16309182643))) (node (node (lf 117659959230598) (lf 981868287690563608) (lf 117659959230598) (lf 117659959230598)) (node (lf 16711622839) (lf 8855419032465845207080) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 909824992068845618) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302006923448) (lf 97867675353126) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 319523) (lf 6198817656675055681552) (lf 319523) (lf 319523)) (node (lf 12819292319) (lf 8855419040162426601526) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 6051225687487578062860) (lf 16980353243) (lf 16980353243)) (node (lf 3227907) (lf 9224416983027188301898) (lf 3227907) (lf 3227907))) (node (node (lf 1417261) (lf 6715326497336932417564) (lf 1417261) (lf 1417261)) (node (lf 128107132035271) (lf 9371927887421373104206) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876133) (lf 7305658328797149446158) (lf 1876133) (lf 1876133)) (lf 3195187)))) (node (node (node (node (lf 13355835527) (lf 3547567) (lf 13355835527) (lf 13355835527)) (node (lf 1360121175547961382) (lf 8043564128240474112028) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 12175328513094859710474) (lf 9372063002007264231514) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 136904835899561) (lf 111060204470286) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 927837190414786694) (lf 3178869) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12685058213) (lf 8043744273325080887326) (lf 12685058213) (lf 12685058213)) (node (lf 185823505596499) (lf 10335035418) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298276040563618382004) (lf 6567788577942053109796) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 102815008792731) (lf 918828887084204067) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911276699) (lf 9150485876150976970798) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 945866977925742625) (lf 1794139) (lf 1794139)) (node (lf 139105067032763) (lf 7453376416366379712562) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 30239724216359) (lf 9150368766067990708240) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105533) (lf 9298113878533520130106) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 91268860657676) (lf 14967070935) (lf 14967070935)) (lf 3293453))) (node (node (node (lf 5033287691) (lf 3342667) (lf 5033287691) (lf 5033287691)) (node (lf 3288670225) (lf 8043699236229295472668) (lf 3288670225) (lf 3288670225)) (node (lf 121509793849485) (lf 747686058225090572) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980517037) (lf 6567779565245240213530) (lf 16980517037) (lf 16980517037))) (node (node (lf 10537345157) (lf 3391869) (lf 10537345157) (lf 10537345157)) (node (lf 135802102669491) (lf 7379517376979811090472) (lf 135802102669491) (lf 135802102669491)) (node (lf 14564368595) (lf 11007172644) (lf 14564368595) (lf 14564368595)) (node (lf 136905775440055) (lf 7453376408669798318116) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14832345243) (lf 1144024269602144328) (lf 14832345243) (lf 14832345243)) (node (lf 4094009373) (lf 7379517383576880857140) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066955) (lf 17248698450) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245789) (lf 9076843017243103920178) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1384489) (lf 9150512881256066826256) (lf 1384489) (lf 1384489)) (node (lf 21743960140) (lf 8855365006862502707272) (lf 21743960140) (lf 21743960140)) (node (lf 106390194915959185433296928) (lf 9002920912068589207564) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490077))) (node (node (node (lf 112709673787525) (lf 3359063) (lf 112709673787525) (lf 112709673787525)) (node (lf 1378131176279400482) (lf 6862972508620426952734) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 122609439694991) (lf 725164211931660302) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175145137) (lf 9076545766473557393434) (lf 16175145137) (lf 16175145137))) (node (node (lf 12282224793) (lf 711647908310794256) (lf 12282224793) (lf 12282224793)) (node (lf 3825655849) (lf 9298059825442386935848) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 11141390374) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 9224317882944665042980) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14966579343) (lf 1144052856904466556) (lf 14966579343) (lf 14966579343)) (node (lf 8523341883) (lf 9150485880549023481910) (lf 8523341883) (lf 8523341883)) (node (lf 6241869909) (lf 1157562559697469558) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 9003056051943247773766) (lf 1056895) (lf 1056895))) (node (node (lf 828759099802173604) (lf 7600842268271616311320) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7896134315035445444742) (lf 9372081006510169096264) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 23757406242) (lf 9002704740385986658318) (lf 23757406242) (lf 23757406242)) (lf 3457321))) (node (node (node (lf 43432789811215) (lf 3309923) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864357) (lf 7600896314765679738910) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965201) (lf 1044923633766301710) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 9076707896060143026202) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1515673) (lf 878304192388087836) (lf 1515673) (lf 1515673)) (node (lf 12416524441) (lf 9298239969427482083368) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 1157552659529269298) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979483) (lf 9002902911963730853926) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10773132750418941878306) (lf 6862900443329807499280) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 17114325151) (lf 9372026953419035902006) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 7748326142271943819276) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 9076897073632771997770) (lf 3293443) (lf 3293443))) (node (node (lf 1351112876781576204) (lf 7600770212876601507868) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 127557309112518) (lf 9372081009808703979598) (lf 127557309112518) (lf 127557309112518)) (node (lf 15638257831) (lf 91268994875406) (lf 15638257831) (lf 15638257831)) (lf 3391797)))) (node (node (node (node (lf 2751668241) (lf 3260741) (lf 2751668241) (lf 2751668241)) (node (lf 12819226791) (lf 8043600157037493141532) (lf 12819226791) (lf 12819226791)) (node (lf 113263389532354) (lf 9372081028500401651824) (lf 113263389532354) (lf 113263389532354)) (node (lf 132506789159081) (lf 8560235084195285319694) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1140973581) (lf 3252619) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796967) (lf 9371927861033094037534) (lf 31339772796967) (lf 31339772796967)) (node (lf 981902380739748034) (lf 1107974029354909722) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 102265185861787) (lf 981880382318559267) (lf 102265185861787) (lf 102265185861787)) (node (lf 12550824091) (lf 8855364992568851546158) (lf 12550824091) (lf 12550824091)) (node (lf 67626072694859) (lf 1044946171204288545) (lf 67626072694859) (lf 67626072694859)) (node (lf 1144052860663513274) (lf 9002902918560800620594) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1324087980348203042) (lf 7379517363785671557136) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1450145) (lf 9371909862027747311674) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 7453286323483111211020) (lf 14967038159) (lf 14967038159)) (lf 3490065))) (node (node (node (lf 24740152582155) (lf 3539277) (lf 24740152582155) (lf 24740152582155)) (node (lf 11879702697) (lf 9150566931048665137180) (lf 11879702697) (lf 11879702697)) (node (lf 990906280989769868) (lf 909815644810723340) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15369609389) (lf 8560027925209495666714) (lf 15369609389) (lf 15369609389))) (node (node (lf 14295441541) (lf 3506557) (lf 14295441541) (lf 14295441541)) (node (lf 105015642841255) (lf 9150404808059149271080) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443482325) (lf 1157560355171254308) (lf 16443482325) (lf 16443482325)) (node (lf 140204310323415) (lf 9002902910864219226148) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1302559) (lf 981897974504865827) (lf 1302559) (lf 1302559)) (node (lf 12685107373) (lf 9150485879449511854132) (lf 12685107373) (lf 12685107373)) (node (lf 122610245001371) (lf 1157562557281550418) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445872513900345000124) (lf 9076897060438632464434) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57727112241189) (lf 9372080975723843518480) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468220762757857351) (lf 9371900862525073948744) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105567) (lf 127552744914956) (lf 2105567) (lf 2105567)) (lf 3490079))) (node (node (node (lf 112711552835717) (lf 3318163) (lf 112711552835717) (lf 112711552835717)) (node (lf 133602945179827) (lf 8855220868584682405918) (lf 133602945179827) (lf 133602945179827)) (node (lf 999913480378728590) (lf 747675612126429198) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846332147) (lf 8560090975604278968346) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429905049) (lf 837748699420712976) (lf 14429905049) (lf 14429905049)) (node (lf 3825639449) (lf 8855364989270316662824) (lf 3825639449) (lf 3825639449)) (node (lf 14967038163) (lf 1157560355305472038) (lf 14967038163) (lf 14967038163)) (node (lf 113643749955257345633878072) (lf 134151425392676) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270365) (lf 8043465042451602014224) (lf 270365) (lf 270365)) (node (lf 4228243487) (lf 9150512902146787754038) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 6567680478356856487948) (lf 6241820749) (lf 6241820749)) (node (lf 2105599) (lf 9076897071433748742214) (lf 2105599) (lf 2105599))) (node (node (lf 1044936280432255142) (lf 9371846792941266337816) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 6567779558648170446862) (lf 1990887) (lf 1990887)) (lf 3457325))) (node (node (node (lf 43433863667727) (lf 3309929) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 9150422816960100646942) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448465) (lf 1125988427059118094) (lf 14027448465) (lf 14027448465)) (node (lf 1675407238955171892) (lf 9076743924857162055706) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 17044376608779) (lf 963877533110681628) (lf 17044376608779) (lf 17044376608779)) (node (lf 33539064487963) (lf 8043618180232095678508) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973286937) (lf 1157560356110778418) (lf 5973286937) (lf 5973286937)) (node (lf 68727731871803) (lf 111061815083046) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 99517413531813) (lf 8043492064049366286352) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 8043681238323460374586) (lf 499769) (lf 499769)) (node (lf 9298154428528259072156) (lf 6567779557548658819084) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3416479) (lf 134154512400466) (lf 3416479) (lf 3416479))) (node (node (lf 12684992677) (lf 9150296715071022415900) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 9150566962934502342742) (lf 1663051) (lf 1663051)) (node (lf 1108013067185733798) (lf 7453286324582622838798) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p33058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xea42115037864207b21eac3a707a91d1e3ab85910e8d40d63ac8569070a04c440688b90f6140ce3ae90318ca240be1c2888f11222042816c8b9111522c644f88b0a057082403150298402018a813c6690bc9409646288569fdf3f440cd4cfd90e2175a564c52319f92b1e0ca87610ebe0e841ce8173037e076456c86f515ad1c1e2e883a30742016c05846fb8ec21d7c37d86fd0e061c1c60c4ac38eca1d8c5648ac30c062b1a380c6671fdd1bee3b0875f0e022e9c37d8bb08e031c0437a8ba4a047217c415476f8ede000a810c29d01e1407e7ec87ca976710a45d94c058eca1d8c602477d8efa208a3bcc0030eef1de43bb501d8efa1f4a80dc7d3078a405e3be882c8f3322bc3cc500f8382066a7f6c4e3003603c27f5c16f1fd6067a7f2c16f05523f9459e476d8fde1db43e6901696eb1d943b186070c122dd2602c6070c1230127f0c3e9078133f62648c3b878a125c573c827115e2122419c89f10651c6e0b787650ec21d7c38d87210e3a176c2ef865f0cca19ac3368ae719fa33d464484ad0c8619142128209187600c47efc3b71f7320643b487678ece000a573c2fd15ce3f7a5b1c20103252b9e17e816f0eca1d8c3b086430c8a3ec421281ef16c62b9c65e87ed0ed21f040bc81b70c4a3ee25b1c16f1fc23f547ed8b629fc332fc7f68b3d103222b43f64b6382de2d8a7efc16f0eca1d8469c8d3b167a1fb43b487c10c8a3ec40f78cb316c709d40be4b3d82de3f7a573c16f1fc233f243acd371a961d8c3af85cd0b8e1304256849316c61a845b2471b8ec21d7c59b871b167a176c38f832110e92b9669b819502de1d8c3b085cd0b8e0e841ce85ed0bde179c2608d4b197207646a084ad037e2b9c57284950cea21440bd8ab18efa1f2243ac5ed15611dd60df87630ec2175c43788750ed21dd43e0884d02f6125413784a70d2d2ac667a81950ec61d842e685c707420e741cb84c119fa12b42f785e719520a6c67b81d9037e2ac4573867515c92cf659e871b0b8e16fc59b854b0752145c3b287610bca197c3368cf519fa12b424a88470ed22064321900b884a0eda7fcc66d19db0c8438f4b3d8ec21d7c2ef871f06422cf25dec5f30bea354c2648d1097773ed44234b3d8e36171c2df8b370a96145c67a900b19fa2cf424b88470ed220642ec8ff8967b406c0ca8cf5201e130c80e85f919da33dc67e8cf50ec61d842e885cd0b8e13041f984ad07ca2ef45dd8675167940761d485d10b9a16fc1d1839d071e0b442ff801b01e205641fe845507ad406e2ec839d072e3ec414d500f8be617d467f84c919d93ec63b287611f61402e2e385bf166e152c3b085df071e1c6c64485d9075206540b7876307421a4c34a826f05320324654800b0026089463181e9006a07bc7d3c0031f4e05f238dcb370a2e05bc3b0875f0e3617642ef871f05fa403c80550198192002a80bc1c10339405626187f0a0171d8c3b08d371a961a4c34a84a704de402a807c517201d404e2618496a02313247fb500f9a6e12b42ec8495108e1da440c8ff8a01b19d4339900b84b240267fa8494a00f217c4275003a006175a802c5d7092a400e43a9001910e21327ffc1e30c893ff600881929f63080c32247f187d20f0a38dcb371f62197c332871b0fe234da7fdc41d0c851fc66a58b97032a09441c7839d05a21fc27fcc7650ec2190c2128fed895a0eda3f8c16f0a2e1fc43ba87cf03da083c0cf47f18ec61d843f8884d04ae3fb424a4fd18bae1f344578870972f0aa46a74b958ec61d845ca8675172d3ec659b85c70b7e152c1d4851702de1d8c3b0875f0e3e0bf42f28fd1053a0aa43648d3b1f6212542f685ef109e354c65f87790fe63f527fbc49704b63fd6427885f0fe53f460b787630ebe096c3f687f30ed21de43e0884f1fea125c7e884c30d8d3fd60b785ed0bde179c69c8cb31a5e09d40df817a9fa305bc12d87f30ef2213c24a8497032a09441c7839d05a23ec40ca87630ebe0e841ce85ed0bde179c0ec84ad1f722afc3508ac09f6317b42568d52966f06543b0875f073a0e3c1d5866b0e3e0c847e885e51fde0b4467d8fb1166d3fce0df819c966f06541c7839d05a217442e683971a9e343c2f685ef0bce0aa46a5829b07e632e46a0827507ca2cda7f8c16f05523f2e2eb8fcb04b53fbe3b1875f09ca1b1a7e8c5411fa13fb633b867916f13fae3e6876d0fde096a7f4c5d90eca1d8c2e885cd0bea0fd43164fe78022002a7f2c19f1fc73e6c3f74fe19aa63f7e154825a9fbb21d42eb4fdb8fda3f6645687c09faf3f547e585d69fab09d412c4fd19faa3f423c9c8ad0f253f562ec87650ec217442e386451fa7082421f4fd18bb23f3e3b287610c853f363b1876109761a4a7e5c8751f93221c3f84fc78be6353a599c6a716653f163528bf49f871d8c3b0828d0d293f063b8841a906b217c41a4fbf8ee210627dec76d0f9a066a7ddc01700153ee665e81bf1a891dc63b888329f6f20bc7dac8ad10313ece3b1875f09c21b1a7d8c01b09c612847d7c0ef1f5b02fc0054fab8026002a7d4c28f0d293e9e3e088ad0ecd3e962eb83c51f4721c47d0c8af104d3e7e64e8d230a4234da3b8c77110e721cc2eb4b078ec61d845838b210cea2c8a7cec4e309493e6e45787cc9f3305bc0cf4f978bf61b2212ac17104a93e560b882569f270e841ce81a103b1) (ReplayFast.packedGroup 6 0x17b47d486930cbe1984193854d175e041c60b50df8ec61d7c86480b9169a19e486ecd110ba217341fa87630ebe0f9c5ea4c298ec61d7c0af8161148e278c86480b9185219e45a650db918a1eea86cc75f0ec61d9460e85d10b7e11a423b8bf5137a022422e50d7a1b242940c3875f0ba217341d0839d1f9e17bc2f383f321ae19cc6a283ad0c0a078456c50d9830e1d943af85d10b9a0eb45e883f30bce3f3a86bc7630ebe17442e683ad07e62f5286ac3051f9532a60b681711951434e3b1875f21a51dce3b98002a1a713ac36350bd87da42f2853c5cd0ba20fd43b287630ec217a431586230fee177c85350d18d2a40643494fa98ec61d847d450cf817a002a866c60915f1432e3028ad8a1931d8c3b080bb01721a5a863c5d10b9a0ff43b287630ebe27844f190bf13bd43163b0875f0ba217341fe802117ad430e3b187610ebe30843528c0ca1831d8c3b08695018e1a4a85fc603217b0f9c68550bb8ec617342e883f50ebe2f544f1802515f542c63b2875f13c22be40128bd08fef1d943b185d10b9a0e841ce81d707ea17dc31143358cea0cd413e86df0fee22e4451505d876e20840bd4fa98cc63ea27d1c22103612f7e0de8cd4877b0ef47d185d68fb740b43ed4bdd8ba217341d0839d20b92f6e2f882991ff92f662e883a3074202d25dac5eb0eca1d8c2fb81cd0c492d0e128839d071e17dc2f98cdb1aa60b44154849a927721bc2eb4187a14a2d0c13787610eca19240f7875f12761d8c5ee8bdf17b617442e685c7030e19cc5ec90bb1f9e17642ed85e7098242c436a8603176a0fcc7d990b3197d42c68588cb4a1771d843b282030c91061e5a187610eca19243af893b0ec62f745ed90bb030e190a5a1c7610eca19243af893b0ec62f745ef8bdb1686429433a820321771d843b2864903de32f47e785e71a8a180c30290b9876642b64108178a14b1d943b085ed0c851a763d888b90f4518b63c1888e8c5718b42ec862a8d2f1a742ed869696f7003c0054b7787422d961ce81de96b31d943b1818702fe18b259cc7650ec61d842f486930bbe188a510c01b0015276600c800a93470ed42d8cfb51049126e3af876116fa1d8c5bd849b0bce42b42f68d450ce62d9433a8b390b9a03044ec85ef0ba20e841ce90a4893742b43af876316f61d945bb876116fa1d542e685c70c8a190c24d8b590b5a16c427c850116ca276426086710176288419d8733116e1dfc495888b134608ec3294b5989361d843af876316f62df42e685c716b219c433984c116c942de2928d1c96b342b43af876316f61d945bb876116fa1d542e883a307422d64510815f0ad20cec5608733070222dc45f877f0f0a222c3db8653026211dc01d80b513452d663b287610c861914856875f0ec62dec5bb875516b21b7c4528781111a24ac4d190b5847611dc3294b6d866a1cca5acc2e705c2276405c8b3895830cec2b486df0e66228c3bec8b9116d126e3af876316f61df456082e5091a1d943b086430c8a42b45be875510a62d9485b849b0dbe19d459c892b1346007c06089d8925717441d183a12169126e3aa87610ebe2df43b18b7b215a12343be8ac105ca214c5b2892b0ba2173427984fd16da2d6424d85e5079a0fd285bc75f0eca2ddc11c87610c86191485687550ba20e8c1d088a50f0222343298477134642d602d80b490a719cc27c85610dbe12cc42988a2a16342c41db50b3875e42c64118ab102f91df63be89298cc23f32410c7c70f93217c410477d8ebe1d8c5bd8765036e1d8432184250c8a07bc856892916fa24ac1ce90b11672412c0bf866f0bca352c33990b3196a05dc3e4877d076d42ce3b087650c8a0e742fb9082a1631d7c3b18b7b0ec22df433a8d4aa15f3ec40f050ad8ebe1d945bb876316f6180c5ac90ab8c0242a62e885cd07f91eae3c387aaa14f0a6434a50a587fa07845ac80251581428e2eb8819214322b4437509f8ad20cec097909d8f6e1e1445f8732a1370e5c1c7871b064d2cde3358b36864719b4191826ca13300dc20b50978be23f0e3318fc2a12b125c849c003109a221c3b95091829a0482847c02b0f961e2e456878aa11b3f440cf4b378ec21d7c59b871ca02f1f4c80b83c2a117138c83f5089803641fa843c75f0b4a1752842c61d0de1420e122817f03ad2846841832f06562842841ca0b067228b2840c75b09e6160c2db507f874e0f7283ec48107e941968328130a0f716fc2305079871e16fc0ac507782ce0d041b283a496272c4c2a550758ae610fa839c80d07092c4e24f84a10cd6153a542ca8500f201dc52c4a85950a01d4589507183ae07842fb81b4a0df05fc0f046cf8cba1b22365c6cb0bbe1b3a836c66904d541ae2f1800aa0d31e1c43650678f022292832c5b70f6222e4431506391721f6a830c1670af6018409e48539172214a434c78510d216da41ec86b1079230e46288c29daf3b5c2908ecca0bf22e43fb505d83be00741fd505b8a221bba82cc36506ce410600e90408f5b227c3d65057843e07b282ac66d04d9414e31086f0986b30d461983a4a0a30d940f64cc39982330c1d247f9914e1fe2827c6650bc9413632f85e4a09705fc1a2829aa093179c2f25047868a09141d250458b3a152a821c29103960642820c5fd036940fe14580caa07b19b42f2484b9066212a81dc20303d540d619d9034a073)) (q (ReplayFast.packedGroup 6 0x171c21f40db830e02943bf87b10ec21d7c3b28c1f0ad2057c02c85d107460e844de804901b51e8e2f78fb089e70b1c365447382be04c2052c75f0eca057c3b18c1d0f4602944f0850105ce03d2052c0590ebe1d942e883a30742029406dc0b5137502963af87630eca30742398c0709e6218c3de8761183e15a40af875501b60dec16d849b01ae2a842c785b7014a052a06dc8a30ebe1d944d98b4b0ec630742398c0709e625443aa8787017a1b6c352849b01b6002a239c75f0eca26cc5a588a3101a1d8460f833b02be01643b18c1d0eaa17441d183a101b2037c550849b05b60d6c1c28787018202d45fd89bb09f208dc11986df15f22c0c300847293671ef43d1875f0eca057c02c8763183a17441d183a11366278454585ab09e6301c06c80df1542126c1ad814b00da02c45a089ba968703740054b418ebe1d943b18c1d151613cc60385ab0f4626cc4f082e1101a1ef43b08c1f0676057c3aa80d901be2a8424d835b070a028c0a54a8b8ebe1d8c3b28c1d05c21d8460f86750eaa228c36f86010ebe1d8c3b28c1d12a20e841ce90a912a6077c0f080191fcd26ce170815f0a0203d2407c7630ebe17ec16286690d911f5e44887d6900b0034100818e8f530cec23446cf8ec61d7c3674561914e1e92063c80f070901663af8765001a20143af87630eca30744d989e105ce14043b08c1f0eaa2a2c2b485610aca29145fd8187018e01645a589bb0cea1e1436f86010042007c5e88bdd15f11e160b088a90f0a1ea407a4b1997f6031c5a54ad98bda3f32545c75f0ec61d9460e89b313c20b9c280816100761d8460f87550ba216fc1d18013003603d43d187a50efe1e043d88865137a2914099907915422a2c2db859308c22fca545c75f0eca17441d083a3016626ec2e6847507ea2f424d9c03b0ec21d7c3b28c1f0ec630743aa85d107460e844d980d501b6037400987f71542126c60380b3148a057416d835b09e6163c4dd8569067640d40539064936700343b2875f100b254400547878ec21d7c3b28c1f0ec63074339867517f603045a542b191560ac43c38804926f23143fe47f78ec21d7c3b28c1f0ec6307405d90c917f619cc3af87630eca307406d80dd09361b2c60386a51aa511a63aa88b70e650cd645482e590d61ea2043c7650ec617442e683f5010e179c315846904061fda043c5cd0ba20fd417283350eca1d8c3af83a3074242f449b8bd117aa2efc5a18c251a8a19d45a080c70182032451a90c705ce2d6456c8239003e26cc05a80b3007640d40058085010e2a2c1af8b1896b342f42e685d107ea1d7c3b18bd505ca2d0c6a2867516821d943b083a1073a07842398b498bde19125a1c2e50b9a1d7c2e883f5217a1d8c5ea89370eca1d841d0839d12a607840ef80110bde190c322892b08e6082c4d98b410cea313c04f8aa318f92ce62b485b69547005400549bd867604c222ec67516d90b963b1875f0ba217341fa90a7217a2f5485385ed066a0e841ce90af0ebe17342e883f5177e12ec85390a5084a19c43aa895315b2342c69782e5076220643b48847092613cc2648ac11a8e28d432e90c0866b1d8c3b0875f0ba217342df84a708ba19cc19a83f5137a17b434b8693214e217432e866108e613b44a98d0b1a8e34bc1f384c9178926f62e685d107ea1d943af83a1073a34441f38bd1137a2a8c56c81e1160b179c3fb4aa38eca1d8c0db86050c5635124dec75f126e3f9a19ac45d0ce617442e683a1073a0fd419a846910ba35144a9801903bd21763b2876110a717b432243358ba20e841d18013016617341fa845d09f219cc86b84a70ebe1d541ce863f10ba006406e80db09360b6c19a81df10a602e44a98d0b15820f9c51a49538eca1d7c4a986032199254e3b2875f21962f42429c39d0742077c2e685d107ea00143b187610ebe1a5c0c88d451a22336c65e81bd07ca2b6219ac4f90ce6129c3b287630ebe1d541ce86011672188c315885316862ef48418335169121762e685d107ea00143b2876301a221743158b590fed21762e685d107ea1d7c8638473216242fc4d9801f15b111ce1d0839d20dd11a63b2876118d1117686b8561094e1d943b1875f183a30a423989e309f6217400280cd01a211a44a9803b0872018402c8133160a26f411a90bb0ec61d7c3aa85d10b7e0e8c83c845d15462fd42c9807720f716dc054852710cd254e23487630ebe254c3aa85d10b8e0e8c1d08397087e04f407e90bb20f602c42118bf5137a046408d8aa3175e164c03b83550b6e052486d8860a0f7174483d50bb8eca1d841ce801521762ddc8418c698bce1912234c75f0ec61d9460e85d107460e84234847721b22fd44de8439011202c25a6c7a5114e219242ec75f0ec6278c2e885cd07460e841fa8bd510ba02d401089bc90bb1d8c3af89530f070034005447398521d8c3af895321ae158486f8a470676437433c8b4d017a11cc00545278f061e72239c7630ebe291c3b28c1d0eaa17442e680d515460fd45ea80dd09ee11cc605858f20ca00ec2e885c7087e0ffc3b1875f01aa2a8c6348bf5083a305c0818589025e12b43dc85270f0e2172634c7630ebe17442e683a307420fd405a8bd5137a0374009807718160eec63450dd8ec61d7c86f8a47067630a42b084a70ec21d542e385bf072e0e3c39988bf0f0a1edc09780fd21ba) (ReplayFast.packedGroup 6 0xa6c5a78fad07461d7c3b085d1074202cc4df80d500b61d8c610895717fa19dc04f8783189d04ae3d1839d07421d7c3b089e50ba20e8c05989bf099a007c57e81d7032a016c1cb85c70b9a13043cf829b04a2027c3b18c210a020b9c0b180d50b7e0e3c16180f516fa03a43d087a502b2231445380fd0ffa1ecc156837906a204ac5d88117149113363b0875f0ec630844f2850105ce1a443ce85d107420e8c05989bf02c617d41dc80d50b7e0e3c24684e3211603d460680eb0f4205644628857099a160c60c854308bd1e7e3af8761169e27943ce86010ec630843aa8bfd0cee0cd23cec7610ebe1d8c61080590f3a181457e87a307420e740f0479d8f461d843af83a1073a32d40f0879d17be2bf23cec7a30f3a1a4406a83a1073a17f416181e103651e7602d8d45196a1d843af839d072e0a6c67b8275169d0f2e3b0875f17ae1e8c34880d500b6255c1d185d10b9a171c1d0839d016626fc04f802315fa07842fa83db09c613045fe83cb189e12b4621479b8cde17923c0c4c1095a2ff23b4c6671f651a460a4875f0ec217441d083a3016626fc00886858b9a17441fa87650ec61da4582862a879703543b0875f12ae1e0a0a4c0d50ec21d7c4ab800a81ab006c06a875f0ec217441d083a3016626fc0a487650ec616fc1c7862b08c21a140d1822481ab1d7c3b080d5029305243af8761079626fc1d0838f00320894342c7610ebe2fdc59a807918f5164e449846990d61e7a1e5c3a30ba20e8405941498ba216fc1e58460825b08ec23b80a880b7217402d801b0ec21d7c2e885cd214e0fd406ad0bd17ad016e3b0875f12ae002c3b0875f00b642940968469017e0352096c05b08d21d8c3b08697214a1d7c4ab90cf01ab279406a892b137d035685390c480b71d843af8957001a016c00540618cba17a42f985e480b742940a4875f0ec2016c4df80611492003401d89570d0a0ffc02c847702c61d843af876318420354552859317ee107460c855d020604b43dc881710da420406e8c0c8b27016423b823b02c601dc2c980a90f36231442084488d0b279406580cd0d221a1400f8021218a2bf45eb820b8c2a17920a4c0590ebe1d84852805b137e11dc11d80611492003401d86710ec630844ab875504161ea407e87830f021804009879d17ee052455280d5066a27923cec5d10b7e117a0a4c16300ee164c054879b0f3a231444887bb0f6a05241bc812a8f531ea43b0875f10de30644ab83a30b7e0e3c300800b0f6e2a94009815890df171c2df854f0a96197c56c47b780b211dc11d81630eaa1574081812d0f6e21ac44986508f531d843af895700161e0600d87698ec21d7c2e885cd07420e740f083fb15fa008c5eb46538ad242744de44b389c603aa234c76901fa19c41d387630ec21d7c3aa85d10b9a0e8c1d0800b096602d43c0865307fa18042348161066a308484f8a46866b0584173850101ea0cd436f465380b21d8c3af865308d2278c30189de8f031d8c3b080bf017a1a5a329c0590ec61d843af875502c21e0484f8c21137e194c5eb478180b21d8c3af8755148e28d44b6865385ce180c32990b48eff21ac3db465382c21d8c3b0875f111622343bf87810f4a03d42d6850118421ea4523446980b21d843af875512c2272c4f28477047615a419d8653205a11a21eec3a70ba217341ee83d710ab17d41fe480d8eca1d8c2fa86248ed30e9c1cb838f0ed2203419386630fee17647d4480d8cbe1d8c3b085ed0d261a541d390188fef17b42f247698b8e0e5c1d1813d0ebe20343fb88550bb6177c33181eb03de4294212886f023232240b882030ed1046608c8a43145e0434501486f8ba2171c1d190790f7a10fa3b4c7650ec6328c6418769192a189431181b707be42e23b4c6fb00b21d8c3b0875f0bae21bc3b487c102f206dc302878718421bfc60b411982322a0c0818ba690ab20343fb83a707420e3c0f685ed0bca17f411287bd0b8e174421f90a4901b1d843af865f0e3d1fde2f685c70b7e24a42a647bd874e115421147b1874e19847ce47898ec21d7c390478780b21d8c3af8baf0c0a2b3208cc10702022a7a046c3051fed021e66a8d47055233da02cc78900b2021c08c8c4e810f1d7c3b2808d148a12cc4a88a210eca1d7c3b08087183d12ce3b187610186031434b411989661d7c3b285d107420e8c02c80b513761e242e38397011a291409e89510b9a027c63e878713c200845e887b1000a10fc1fa84550846046404a47b18ebe1d944a88faa8f0f1d7c3b2808d148a25443c344b38ebe1d942e883a10746016405a89bb011a29144a884b315f2007c4f08787816e1fdc00544b380b21d7c3b290a50f12313c3b08c1f09662f443c380868f131d7c3b2808d148a1d8460f8763183a19cc33a8b188f0f1d7c3b285d107420e8c02c80b51376023452289510042027c4f08c7d016e3eea259c5d10b9a0ff430c8fce81b722ec052c78110aa12ca046c7610ebe1d9460f833b0ad2057c3b18c1d0eaa17342e380a50efe22dc06d87330ce219cc5fd878713c2140417380f50f421e2442b87bd09821234046841d09322fcc603858b099a0ee4043408d81b61d843af8765183e0cec052877f116e15a43aa8763183a11745a587330ce62fec0af87b1025e1ef4064895101fa002c1d18c130846040c550808d20f11ef602c81878ba2))) (q (q (ReplayFast.packedGroup 6 0x2aee3b2876316e22dbc3028aba80b31d8c3af8059182e181457a4b298eca1d8c35386a317fe303c57883cd1633181c5e4488d911a21bc58ac7610936223437c8b72959f1d943b0805918221be45d0425784ae1d7c2ef876114071c7c192871b19b1095e12b8c7b159e2c5418f82c714052c5612b8c7b162a2b3c27284f2962f1e8c65c4b159a1e16fc2e3854d159e17842ec87650ec213cc26186c51406004c0058fff0bc207a458690390842017c2208cd9193a31340b7803113c52c361d185d10b7e0e8422d809700aa02d2279c7630ebe13ca585d01b1f312c163b0875f17ce2fa437b8be091771d843af88bb10de2e7c37b8b9c96070c7c4524afd9a6e2b2464e4ae195d22f243038af093c33e6c40d49bf8c5e00e4292841a91771d843af88bb1731030606080ec84af31ec57080130bc21d8c3af8257029a002c4df86cb01d60a7405b89df023e1e0417e820f13c2336257dc1711f9527867f58cfa93bf00345ec49bf8bc2004c005814d0bb21d943b086c5137e03a405b8fff023d095e4ef85f30ec61d7c2e385bf072e0e3c193854d03da083c12b829d0d96130c6a88cd90df62bec64489e119e92bee5778d4093c3148c4f04af982de3e92577c16f0eca1d8c64e8d37060a148c24b8ba1174621243028fbc95db1e8c0ec4ae98eca1d8c5e38c0f0c122bba12bc397071e0c9c0f6820f0b7e171c2a682570df62be46638ae9190d095e1cb838f064e07b410785df0bb21d8c3b083a1073a095a4efc7630ebe2bb44ef8abc95171d943b18a8a93bf17442df86c51492053422d89de95db17cc5764af982de423257bc30519291dde0b78031033e000c3bb87d095db0e5c1c783271aa2350467d8c9d060a1d8c5bb88931586228c3038aeb8c0a2e0a574c17121a92b865678c7a948f004c5234adf871e0e7416887611aa233646a78cfb1a6e05bc15484c909362dac37c8ad98dee3fda567c5ff0bc20e841ce80131fd23f9c0eb425799ce34040b7819f0f9a22bc3f7825704de1a546aa82750f46330a566c5d700061ddc43b4abf9aa233646a78cfb193a0aa41828fea937f17841d185d10742004c0a6800b137e024a4f0c16f13c12af627286ca95731be45bc4ab7841e3faa4b0c76512c12ab616180f0954b178400a800b0bbe0e841ce82c3154a09a2555c6a31fed228e4a987650ec6228c37c8ac3175218245c048a38eca1d8c3b088a292c32ba46028bc092a71d8c3af805912a625843038bd4948b1d8c6878d411a9e34dc4dd84c9148a1a8c5758c0517852a960d7818520e128d63b2876314692a863028607162d2a2e5978aad0c122c52524c5e10bbe150c2524a47829a03c2522c7630ebe0164605860515d9290e0a680130016047c05b80ea946b2cac5558605165128be3518fca9407177c13649e589863e924f1c3c50006209c457876a8dfb1bf4381805a93c3400c24b49df8bc2272e1d185d10742004c0058095137f003405a49bb8eca1d8c4dd8b7516aa18145ab484f90be213c24b49bd99aa021c7f58cf693771d943b18abd157e180c55b49b39fa206724d5cb67157218145b4496d95be2b843018ace92c31d8c3af895315f5255e05b80e88f671d8c3af87b312ae1a8c3508b0a92af1d7c3b187b309361a9459649558026053404d49518c062baa495c2a919e922ee60086f9180522962f085df114922de43c85d6914b09ac061c013029a002c061811e9147306c57b8609179d224e2e885cd07f522363b0849b16a21bdc5a9486f8e0a1bfc02d4857829a049a420c84117de1be45f648418ec21d7c5c68b910dee2e3a406cc9d0a4a35423fec16f1fdd1a3654289aa8d031a0434685e48f77166c3a947b78b4213b23d9cb0d16662caa1fcc48b049e02ca1fbc3f70b960fe23d4c4810ada17523d2c75d0ca11e7e3b082f50d121bb23cec33b0e611e0600980928d0b13d407a413182c601242b3813089f3057c19b804702610f2e0af87591671036633083ab0976128a06ac2e70a0216dc5a680f480b71d843af876318420e8c2e883a1079602d44df816300b6279417385010f3a229c3d280f480b717442e6805b07fa180406a80130ebe1d841d083a3079602d44df87631842255c02c8755219e2d3c00582e1017e2ff427c86770dbe2294453878080b70354009875f0ec217441d083a3079602d44df805b0ec630844ab80590eca0e745eb86030f3e27948678b4f0016004405f868517fa19dc6a280130c56075c2fa822107b60364049479f8ec21d7c2e883a107460f2c05a8021137d1e763af87610ba20e841d183cb016a26fc862860100b21d543c0c88d21690f2e3b0875f12ae00341e547698cca1c7a1e5c3cb00151a4680b819c8797004c06a4149844207b206ac7610ebe0e8c2e883a101aa02cc4df412b8bf21da206ac12b0292129c3d180d518b61d843af8955001a02fc0628c2f13ca2924010801f008e42b41da412b80b6035463e87a302561a443b0875f0ec630844ab839d072e2ff433b8b4f053619bc27184a08257035402d8c7d0ec21d7c2e685c70f0231d206ac0d50ec21d7c4ab8763074617441d080b3137e04ac1e580d901ae2df436590c3013e1e0c62943cb8f461a443ce839d07420f2c0eb84cd8bce20321e5c7610ebe2a941e586910ba20e841d180b3137e01dc5fb83c70f460e7409580d501e2016c4ab83970586) (ReplayFast.packedGroup 6 0x1d7c528c5410e3928d641388af0fde2cf2450c887114105f60b6817c9167221c45949ab801602fc07549a1931e065c53880751341263e5288075131d26561d185d10742015405847758eca1d8c5548b210c0a2c7a279c7630ebe2c943508b20879b13cc2fe83a10bea0e740ef84f30eea0f3c4ca83cd09860f724cac0d700da13cc2fe838f074208940f485f50bc20e741e483d30eea07640c0800a8eeb035c03684f30bfa0e3c1d0822503da0f342fc85f50ec60e746a78d371a82254c35086a713760b445a9831f0eea354464e852315c122962a3871a879b13cc2fe83a10bea0e740ef899508820f344d5477589e617f45a988a4879b13cc1e685f90bfa17d41ce838f1a9e33646a0877505a233ec15489ba8eeb13cc69b85fd19b216fc06b806d071e0e8411281ed0b8e2d4c18f8d510a9a327481c85231a4618bc3ba49ab932a035c03684f30bfa0e3c1d082250bf217d41ce8d4f19b2350451a807f15920b4467d82a913552b262798d3701ae01b42fe838f074208940f683a30b8e16fc5a9831f1aa2153483c8c9d0a462a5a4cac4f30bfa0e842fa839d15da13cc2fa893d132a0f342fe85f519b23504547c1c112d926563b2876315b62f8c5f286051a8124f62fa83c907a225446a044f389e617ec2e685bf09da1d7c2ef8761127a1c7c19285c70e3a152c1d180d700da41e455285e10b7e174406b806d08c2107c2ec87650ec23ffc06b806d03d22654383897d136b2a3c03a89b4927b13cc49e81ed034a06ac2e685bf0bf613b42fb8893148924f627985fb127a2a964b08d4e927b17643b287611ffe2a941cb838f064e0bf42e685bf09e617ec27685d101ae01b423085e103d224f4557841f08461c1c08e899512fb01e403f897c927b1d8c3b0875f17d224f45f28be71a9e33ec69b8d510d462b62552c4f30bbe2a945a985bf09e617ec2e880d700da11842e3831f0a9a40e455785bf0b8e15342e684ed0ec61d7c5758ac916562fac5f786a11a9d2bae5828d5095bf1b2c3b6c29d1fd513ce57585f309e61d7c3b18adf09861b2c14e80d700da0e3c1d0822503da0bf466c816f19f635043b6825a95bf035c036838f074208940f684f315be035c036838f07422bac11281ed09e617cc1cb832711262ddc57e8d4115171d8c5454afd81ae01b41c783a1044a07b40f485f319b22bc46a086c512a12bc62df85d101ae01b423085f30bc235044dd819712da2abc03c807f083e108c383811d12dd25b63b2876312d92bae2798ad301ae01b41c783a1044a07b42798adf864a2b7684d8cd895a716fc2e684ed15be343a4d5c7650ec626aa568c76315d62b0a564cd15169e355a55dcad119bd2a9e10481ea95431d8c5694a5b8b7e174406b806d08c217843b0875f08462abc5928b23163a2c1c37b8d54932b01b41d185d107422c6c52d807701662652279c0d700da0e3c1d08af1044a16fc2e884610be6171c5a981ed063e153481c8aaf09e61b145bb8aa1154d13ce2798af0955f2b246874aa78b7e171c2a687650ec62c7c5908b1d15522cac3028d48954316fc2e3854d19b216fc2e8806d08c2343c6a08f9f1a462aec223819715b92a2e5458aa1155e180c5534af195fa353a569cae915e2180c5694b55863e09b2582c7610ebe171c2df8be917ce2c1437c854d063e2e2a568cccb0992334a4a8c76312a22b425a9c5df0ec21d7c6764afd8742035c036838f044a2bf25a7c4c91a7d2c362df85d100da11846a88d0f1a4625842238b0492c3343c2648d3692a31d8c4b08c0512a12bf62df85c7206e07b418f854d01ae01b42e884611aa2343c81c8afd1593111c6914a039a16352464a8ac91a5d035e06b8c7a84af006407840d78ebe177c3b08a030e3a095c2fe85e1044200540f4800b01ae150458640d78bc2095c00a800b0022035a59cccfb02e22d4a06bcb4f073a095c501875f0bbe1d8438f8321044200542f0800b0b9a2ce406b83250bb21d8c1d185c7072e4344006829b098204f40674b539a9e343c67d90111a6d2d3e12b85e1002a002c11081e90bee0e841ce8b15035d2d360b8825a9407280c1cb838f04ae31ec11081ed064e17845a5c01500162d060a68b3993be024a58ac18103c1280e5018c7a95a325845e1860515a11f060be85d721421f0257ac16d20b92a960f681ab04d9280e12b82211549095e2ef87610ebe280c12b85f90bc2177c2e385bf073a0e3c57a82d118f6005c58a84e3094a2ca41eb8455148e153a594c3c907b92c562f080170016171c2df8b1508aa108c2a6814d16512c562f08017001617d45bb85f9071e0e741688b15148e05341e88b2993be025258ac5c70b7e15242fc85f50ec60e5c1c78327162a355c6a38cff19422cac5678305174618145624b15872e0e3c19385c70b7e15242fc839d05a217d458a8ce71a92328c69f8d2d1a0214841548aba962b17e41c7839d05a217d45958b15010e2ca402c4b0384de1a5257ac25715ea22942e385bf18f6005c581854f08aa2cd627183dc914b171c2df83a1071e153418f81ed114a089257ac2570bc2177c7ce825715ea40e422a8c7a96670c7c596c1ed10ae0892595cb2b216e324a595c5230a3e323a57ac2571aa233646918d370c5e147c3bac16f1a6e17d46a085f90bbe2bd484b877519712bd669b8d411a9e1d8c2e685c71a961b5426084ad17f1)) (q (ReplayFast.packedGroup 6 0x209c3e683c50ce63e621eec3250e410f3666f817119961d843af85cd0b7e13b46698abb078a209c45787ef1092125c2498517079a096417e886f0e42339a1e6c4a70ec61d84137869719b61b5433c8c0887971d843af8325114a1c8219ac4c912550b866a486d719ed0aae0f18648835319a40cfc2c70d91035e3b0875f1ff1016e06b839d0bfa016c1d085f515d9035e06b805b034a06a42fb85e107420e740f48185962a002a06bc185079a035c03685e10ba216fc1d0838f08c208940f6819f155e3364151909a833f035c036838f074208940f681e90b7e1744230805b079a17842ef839d066a0aac6878fc7033e047425280e309e5067e06b838f030a0e742f982d100da0e84112805b036e1d8c3af83a30ba2067c1e783c51056217c3e880b3127a20c43518923033a3362155c38f030a035c03683a1044a2b740f6418580b617842ef83a1073a0aac2fb81a9034e002c134818503c10aae02d83a1073a0aac2fa81de855716fc2e880d700da11841c783a1044a17841d1839716a607a40f6831f20f20aac1708aaf083e1c1c83083dd01ae01b41c783a1044a33640b7805b036e066c3e9880910f21d843af869f0bfe180430a83cb00ee266c4cc8d510dea175a1e5c763088a1d943b0875f0eaa25c45328a5f14c629644f584770476164427e83cb0ca218b4433444594c201dc4cb42e185c20f767e3833587422d9402d42e185562d4c06b806d071e0e84112869f066a18042ff42ab8746035c036838f074208940f6831f20f207a42df85d108c2016c2f085d90eca1d8c3b0875f073a0e5c1558aaf19b201e403f841f042608446138d0f0e0e4184222898512c626044c3898306760b847e381d91f8605fc6a5867512e50b8634f86a30bfe25d4300825d20660b844b942ab8742016c1ce82ab1a9e17cc0ef42ab8746035c036838f074208940f6831f20f207a45a985bf0ba211841e685e10ec61d7c2e383970f66153c20f870720c20f7412e8831127a1a8415589b4927b2a4c03a89b890632a4403a89b68f67035c036838f074208940f483cd00b617842ef839d094a0f7407384f3801606040eb43dd81ae01b41c783a1044a07a402d85df073a420c13443cf8ec61d7c1e78fc509350f3e35086a716bd0cd62df85d101ae01b4230876316421d540cf83cf09e60f7458d825d01be2c1c19a89d687bb1d843af8b2516462c3c27986f919ce2c2c68a41ad8ec61d845e986f7179106ae26180f080b7016c2fb8d4100b617ec6a7805b106206ac0d685fd0b7e174406b806d08c20f342f0876307460e5c1c787b312a6065c4dd8aaf0d46107c53882a3064e41e40f5870707ba0f9468747b38f66016a418c05b0f6620c20d6c05b0bee350402d83cd0f6617f42df85d101ae01b423085e10bbe0e8c0cb8aaf054641e441881ab035a09a486780e890630e8c06b806d0bc20f3402d85fd0b7e17442308197155e0a8c83c841f0eca07a4545870700f201fc4c089790c0e25ba3d9c5fd0bee224a02dc0d700da0e841c7822500b51dd645189530ec61d841ee8ad10c0a1be456b46d795ee26f2354c6d50d510f7654480771361065e3b2896d032e18243028bb6832f1d943b18bf10c0e2ee202dc05b032e17e46a7419799b20f7402d81ed079a035c03685e10ba216fc0cb909b08c20a8c55787751f8e3502339c4c3053a1b2a0cbc05b1f8e065a1eeccd900b607b40f483cd01ae01b42e885bf1f8e065c84d85ff08c235041ee86c5112629245578a8e87bb17fc84d889315e1065e0cb82c70bfd065e1e687630ebe2af42ff405b832e016c36b869f073a0e3c16883cd09c6006c0f680d700da0e8c18f90790ce60f7236bc3cd09c61eca339c3cd0bc2177c1e883d31356128202dccd9032e1a7c0f683cd01ae01b42f085d10b7e0e741c7805b05a2426c230819f155e0a8e2a1842280b70f3459b80d7032e07b403685e10bbe17643b287630ec217442e385bf063e2aa4300862b08c20f7c02d825d0d2a296c2a782a3083d0aae06f8499019d0a8e2e6907c833f0f3c584405b8f66130c2df85d101ae01b423083cd166e05bc2f085df0bb21d8c3b0875f184e343c6a883c3104e20ac457885f10621f444c7819f0336108c15582a309321a4c6a583cf088a1b5c351805b0ce62c9a36bc7650ec61d845978b31047226521e7c7630ebe2c943518b20832f07b41e7819719b21a7c1c7839d05a21d8c3b2862b07be17d417e909b1a1e33ec15486d7098628d41e146d789360f342df85d101ae01b4230876314922abc5ae86a116bd065e66c83a301ae01b40f6831f20f20f345a987630eca0f3c31583df0bea16fc2e884610c0207a42f085df0bb21d841cb8c271a1e354449e84c30786209c4578831131e107c211870720c212643498d4b032e097406f80ce832f084410987650ec61d844d086d7032e01e403f8445130a26044cac7292065065e3b0875f032e2d843398b5a832f065c3518ae2931f327401a8d51155e348c406862f083524f606b806d079a2d4c2df85d108c217842ef85cd0b8e12942a7907d083d0f3e554893d19b21a7c1c7839d05a20f342718d4119f60aa44dd83cf165124f666c83a301ae01b40f6831f20f20f3455481e91a8224f400d8b34927b035c03685e10ec60f241e9893d12a6002c35089950382263a554c69f0bfd29c61e685df0ec2) (q (ReplayFast.packedGroup 6 0xc9c64e880d060a2e9c5178ba28df7348c24d85d10b7e116c67d8171066a31ec557803713ca353c67d81710ee2106c28b83ab13b233ec1d58763073a0e5c25286611a96004436a8cb905361b5e13a8b448313095c02d83ab0cde17940438cd907420e7400c82c3001606cc134818903c119d61108b4a866b08844aa4257866a17342df84ed0de6021c66c8d3719f6353c55281710cea095c45d81ed03d6145c110849718f608244268c4d110e00bc3b94257875233ec0b885d10b7e0e5c1c782fd064e095c14e8ff70032145c005903908c208845a042578752016c2e885bf07961184211811d04ad19d60b88d370de61d8c3af85c70b7e152469188bb0a3e0bf45ff8aab1805017e02f800a8797088400a81b4866b17342df84ed010e33646a08d4f154a0f2c36a8d4b0cc617b402d833509e70ea42f243cb8de61d8c3b0875f0b8e16fc6048c0b0df21bdc5cd8bff063e153219acd370de6016c2e385bf0a92348c45d8b0d0a3e31ec4a280b7844200542f282630369021e05b80871082354205bc087016e2cdc6a8419f87961c6a05bc195016e021c0cf86d715a60b8619281ec833f1c6c6a840b7810e023606b8d50810f343c05b805b010e1c046a0808d10de2b92046c763016e176c02d875f010e1b2414e808d02de33ec44984f31f95021e0468087032a067c0f6820f05c20cd43cd8d40866b1bcc37d8543157d0b8636b82e0833f0234043909b0cea150c19a408d8ec602dc2ed805b0ebe067c6a0808d0986224c0b784f30fa7175c43887b3915e209c3f844f38f4632e41f28ac6811b065405b8b77011a17742ed84a1112625444a987631a9e1a8427983bb0ce7070456a44f3894e11161f283cf93460f0219ac087016e17742ed90390842128c2528441084a129c26183c5104a039e4568819076d023605b85dd032a17342df83a1071e13b4046831f0f6502362df80870de602dc2ee85c70a9a40e42108441084a0234061c3e51fc216c41d9408d9406351a043cd0f0de602dc2ed819502de016c3b1875f0b8e16fc04386c90d8e0a7426180c30e02152407388311a6e33ec691880d011a3272073c5db0ec61d7c02d86c70d921c0407280e70b8e16fc379854909860a7424d85d108b617740b783a307420bf484d812100160cd455784f3012a014c05a433580b6176c3b1875f0ce5030e05b85db0ec61d7c02d819f010f030c043816f0936030c2eb8871115e209c0ca838f073a0b442e885bf08b60cd41e283cf1a9d0cd62e885bf08b62abc6a08c7b0f36083c4aa40c3816e17742ed819507420e3c222826b066a07b40618224866b1bcc0ca8334893718bc69144458de6065418f8335912635042e385bf0a9e1d8c691880d16ee2a845748605163102de19a805b09360ea42f286651aa2343c19a805b09360ea42f28665032a1c042e385bf07420e3c05b81ed044a1114211854d029a272a222c1ed041e05bc2208445115e21c42eb86bd8eca1d847fd86fa816f065419a805b0fa61c0484d849b0752179432e816f07420e3c69b8cfb1a82352c05b8441084604744e5822503d20aae0f783a90882107c21287a319720f9413a84ad216502de19a805b09360ea42f28d41032a1f4c84d80b716ee224c0cb40b787521d943b085d10b7e1184009814d00161af405b89df0242024c20e82aa8d7b03a435e80ea90831c6c415c3250ed1126e24d833510561da46a8483187420e3c59647698ec21d7c3b4482b89361f4c84d83251aa113ce6388c7518c6147c7fb449b866a1f4c6a0805b0e0234dc691851f19f6171c2df86f30a92174422d882b09362abc63d81ed041e215c3b1875f193a2bbc18284f29057016c3808d371a46147c67d85c70b7e1bcc2a485d108b605bc3b28761072e0e3c17e832710562abc63d8fff12a920ae02d87630ec225045f68beb0bca403432e8d4a8fa70cd40d4c05b0ec61d7c0d447cd87561792339c6c709862be224dc7610ebe210219ac3350ce60eac0ca805b0ba216fc1ce838f0bca19bc168849b0546150c2308013029a002c4ab812089370cd459b8d51032a0cd402d83ab0bca19bc1c7839d05a219843b187611a82353c6a587550f9a1b5455c849a8f9b19bc67d8d4f1a4618bc7f846738ce6426c0ca871b03da083c55f479b83821ff2043c71b1aa2171c38d85bf0a9e065484d838f073a0b440b786fb111a021c2eb8871115e1f343cd820f201d1e6e84d81ec8eab2e5c67d4673866a0eac02d879a866b06542e885cd066a0fcc3aa86730dae17342e883f3032a1d5433a81ec8daf06541c7839d05a217342df84ed07421b5a339c71b0ce51d561d485c70b7e0e841c780d70a922ccc339cd0f0b8e16fc1d485490ba2116c2e684ed1aa22cac49889410776251219ac5cd0b7e13b40ca83a1073a0e3c339875505a20b8436b81ec85c306542e685bf09da1c6c68781ed041e0b846a885bf0b8e1c6c2a68195071e0e7416887650ec61bec45d888d066a328469d8cff060a148c5d18ba10c0a1ff23aac7550ce617342df84ed032a0e841c787b383da290c11247558ce6035c2df85c70a9a17342768d51154a22ea339c6730ce91b5e52382248ceb065484d832515a519ce02d85e504c606545bb85cd0b7e13b42e883fb1489194602d870089fb199c18f84fc8c2b0c7c2c8c66909fb0b1c13644f389862b7a222c7630ebe) (ReplayFast.packedGroup 6 0x1df63be907295530a740d94aa585520672550c4c31527129c2504a918a8a265a547c5a702b12a2e1d5800a95130d1411e83a494e3310c62083a494cb324c64883a494c71b543074a61895a19fa52fc2a91f2929162fb8a4494b703a428484ec94a313241e14a4988fa0f62522c1cd0361290e2618492946b124c517c3df09860f6a501c2d101d127ae2fa83d893cb007400b8df293af138c3f183db08f6275a4efc7c9076d275e1ed899707e2266a4e5c76f130a20cc43e49bd8e461c7c1b887ba93770bbc37649b9876626de4108178898f0f8c26383c2936b083c7cc49b189860f0a4d1c1c10339268625c84a290fb0f7c43e499b8a5a14e42ea49999fb225824cbc66b04ad02ae0558062932b0a5434c498f83a206c24c3c3df07b1260e2fb8982930b3ee41d9498383a20ae40d948af803a22ba4c0d023078525d67e48b4c8c571bb431549738cbe17a42f24971894e12524b6cfb7076525860de817892af400424b48439086209a4a9c6270c460be428386ec92a3145c24b49459f6e105a4a0c2751f2924f636a867c90f721ec2eb4931878624ae573849292471fcc7ca431d829a1e02189c3130639231624280b2863b0c741d248bb8a2a034214bc297032522e638885e4915f0e9c3c148ad909a1fb2453c09f00a12296137825891470f9c1e1487d90fa0f6244fc1c502f12266261844120fd225e80387c69127124c7fa8f948e6f197c39b87229123027c3b7879500a1223e13a888d9f2a221e7ed817c910b12b42494883826601aa43ec441082d21ee803849290f30e9c51048778a42125a438c64f0c5a209a355c6ab092e1d0428b87248f8305b43e0486d80b61fda06ac16101a9194e0af865290d71d64560486782be427a432c15f20691a160b086848f3b1d643ce445d8eb6117242fc763210921161789046902f1d8c82946df8eb61b7a36ec75b0db904be0af812e8e871d5c3a147458eae1d1236dc75b0db51cb63ac872c82f305b40bc417b82da05ea0bbc16d02ed02a60b180a881eb058407a472f8eb21cba399c7590e651cae3ac872a8e631d64398464f8eba193a3f0c8170fc11ee640b87b8901321ac42247bf90d61efa001c80900051fd640487f48f2320243c8479790be1e5a3c7c85f0f1d20c6448883090872244421483b912220ea3f4c8910fd11f7e44887de9003229c400485b9172216a41cc8b91071201e45c880690c7221c44c47af910e1eba3cac89f0f292186457887c8f1b22bc3c6484d915a225a420c8ad10f518c644286309063220c31845d790ee175a2dbc86d0b6d209e43385b6903321942db481390c616da408c8610b6d0e1640983848ef720441c240038ef6000a3b5c76b0005051e0ae8146902b05c47ea425982e209620cec16f033906660b78198833705bc0cd414b82ba052a3ddc75f0f7520363b1905a825b058c096480b8eba42d23f1c01b21151f5602d90d28f67142c83e477585e2420a3b8c48120e91da600790288ea70bc482547518022410a05ac16b016902be0b580ae816705ac05940b182d602c209ec1670279107e1d4841e8cb71d9432d44a18756128224fc3ab093d0f6e1d383da87af0e9c1eb43d9874e0f62251c3ab094510861d484208de31d8c378474f8ebe1d4a377c7630ddd1bb63b186ec8dd71d8c375415982ca05623a6c75f0ea11cfe3af874e8e371d7c3a647078ec21cfa1fcc16b07f11c0645387d48df70e142db906910291b5e40583848d9f0e1440b88148d23053404a4675802e41fa328c16f1fe50e8e26483a28c0f19ac82444a58cde412224ec8c50fc5126e1e084239f421f0a1eec16f0d210aae23b85b710ce224444790b4810f021c02d87650ec60aac1e6c5e70c450aae2e885cd07e9021e0438d0e84b70bf40d4c1ef03d502360b8902104b5021e04386510119062611080150135060e18f81ec810f0234043805b0ec61d843af81a9030619943b4871d0d921b1c17e8517053a130c1678cc719a606160b88ff6830706142df85d10306118404681a900b61d8c3af8d411aa233ec69b8c7b0312130c16786c90d9e176c2f18d4b079a0aac28b8422855734dc0b887650ec230ec1558644879b2abc69183a38a3e30ea0c4c7630ebe0b3c3654183811a016c0c282cf079502363b0875f030602340c4866b14a106260c48d50811b060c1d4808d0846145c6a08d37154a125c3d98848830b021c66c408d83060ea42df85d108c21104046822100b607a400a81b107420e740c2408d811a021c66a83cd198d02360c4808c84af0eac2524183810e062466c85d10b7e116c02d8763073a0e5c6a08d511a9e035c67d8257075619ac2f2818318f62abc3d185ed1972352c14d86d50dad060e02d83a1073a088400a81e90362060c0f042579a9e035c3b0875f12c234dc12b8c7b155e30ec28b83dd1f3d095e2e885bf08b6016c11083cb066a07b414e8f9f05fa2ce20cbc0191559062612b83ab0de6021c02d85d10b7e0e5c1c78cd91a82062424d8675064e07b40f5822108c2108c20f8197093a18fc2f24197810e336412b8d410312126c3798397071e19d419381ed044207ac1d585bf0ba2118420f87070746056463d8cfb193a0c1400c80f10342224c56188a3032e181c3ba4675875617442df82a30cea118224dccfb02e2353c37987630ebe171c2df8397071e126c69186fb0a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x110458541ada012096206bc1ad0dfa035a1ced01f03350e5e80e8880835b06b46a840d7835a035c69f8397101e35521cbc1ad01ae355c36a8d3f07561d54300819f0302021c8548397001a1bd21cbc7630ba2171c62a843f1765035e300876307420e741cb886f1a76217469c86d50f46035c659829b19ea09d40f081c5156921760c087610ebe197c42e889183c61c7a437c80f1a9619ac1d5875f0ec21c7c17e805b15b62bb406b8425197233ec1d9882310db1fd440a480f8bda24a23aac19f035a34b4695805b0dfa34741d5866b15b632bc2f285ed1a521d543e483b3084a2bb23c3c29d04de09a23aac6d510fe071430746fd891a067c2e885c70b7e2bb43c4843f0a961af61928aa680b31af402c41ada15606b237acaf7001501663c3886f00b11af63b287630ec21af443786f717562eb43028aca8d7b1d8456786bd0c0a2bcc37c8ac48d7b1d8c3b08c150df22e8a0d6c6bd033e06043b287630ec21d7c0d68d2b0daa24cc5e98bd50df21bd45c185d703c61f244ab8648835b18bc35e86710de6067c0c087650ec61d843af85c70b7e0e741cb87a30dfa1b544998bd317aa175c37c81ad0f922e0c2a781e3063e192414d8425167e19e41d746fd8f461d943b08cbf02da175c3e483b3084a10a4324820918a51af6300819f0d7a34a431786fd02da22dc49d8ab11f6a1d943b083b3084a2b0432481ef02f11af604383a70bda1bcc0cf818100b61d843af85c70b7e21742f281e30cc215243aa886f0d791d563b0875f16fe2f3437c8bca8dfb1e8c65e46bd970e1bdc5c245cd82da2b72266cfb50769067e0cf8086871f254481c419f83022bdc0cf805b11220e3c1ec907f083e40e41ef84c3084a145c1d9881f2002133469b438f8b8e17340cf86711122130435e85ef0bce060457b838f03de18fc0f18aed0842145c02d86fd15e22b0c69b46fd80b634dc2568ac30f8e32e40be8b950dfa21b21c7c3a1071e060422a82250b8e17340cf86711122130435e85ef0bb6179c3b287630ec219240f5841d0f121d54407831f1a6e12b46a08d4f1aa2327436a852317f12bc62eb816d19711d563ea839d0ce20e5c14d87631972350469b8d4f0eaa33ea448c6bd0bce060457b8890930f138c12b489180b62242436c89f1a911af63b287610c8a07bc3218425033e060457b83a900b621b43d18cb903c605b42f2866b0cde354467d827502fa1f1c7ec87c912760ecc35e898690db1d843b286430c8a10940cf86710752060402d85cd0b8e130469b84ad076e208c40f87c91562400443685e50cda35443d181ef1972078c0b6817d0bae1bf45ca486d9a6e1d843b286430872313432281ef084a060457b805b19f605c424984c320fe11544364aef88aa2b220cfc19f1a96021c57887610eca17b4321843915de1984379818115ee2bf457c8c4c95fb17442e385bf074240e42a6814d016a025257ccaef0cc633ec0b887610eca17b4321842510ba07bc4364af787420e3c00b801d04492bc63b087650bda190c21c842515de198c42e81ef010e1e8c22a8ca9189a21b60c38c7a833f067c1d4886d1aa12bbe2f683a900b61792436c65f10d9067e0cf8d5492af10941d9419f80b6021c0cf8cdb003a1e24576841d07b20f7c4ab4aed83021d943b0875f0c92190c0f185db0e3d1e260c087650ec21d7c38e87890bb63ffa4abc087033e336c00e805b083e40e483f84250a2e150426183b31a72255c40f470f91661c3a575c0350ef12b0e80387c9095a133451783b4899b12b42484181810e0e9c0c0805b0bca07a40f785e710da1e8c65c8d411a9613340bc87c30f8e21843e48ac31a6e12b4574c3ed07692b0e0958ac31a9d2b963e48ae387da0eca570c20903d12b7e26080ce95bb428c1da4adb8bde1792266c087036e07142664053823e014c0494ad9945e183a55dc51f092d1ca639486fa914f05bc4394891a152223e27183da90eb00bc453475584ea1b542568b46830f00bc4484181810e176c3b087650c8619140c38d230eaa2aec0c0819519f607bc212839d071e2b746a782d110ea34dc3308d4b0eca1d842ed864503de223c58b48758ec61d8443a84a7095a352c34b829904de2b6a43ac48d076e2b6440f8d512002197c43a418199f6109402d8cd9003a06c40c08d4f15bb04ac332865d1a6e35446a584ad15b1060667d81ef084a1d8c3b081811a96197c3308d511a6e2b64253869704de05fc56dc88d19712b661db8823103e1fd48008b4d10de12520c0c1b719b200740f78425074e016c56c8d370fc6138c20e849f0016129c0c08cb904ea2bd256cc1b719b212b41db888f103632e44308bb51a822b0e1f68a629577021c02d8ac319b20b0c55d4ac38cc6352c2ed87610eca190c212866f1a6e12b41db8823156219140f78087040632e40bc81b7037e13362668d408eab176c3b087650c8619140f78425010e016c14e8abb0eaa198c3378d4b1a6e12b41db88231562080c65c8ac302f11d5666c829d0ec61d7c3aa84eb0d95061e2ed87610eca1914104818695af1f0c56acf9b0339061e1ff87650ec2176c0c3864295a721843074ad18f2220b2564c439083d2b1e1d985b107812b0e65c81bd19b12b060e28d44957f0bbc3774341868204f255ec56b0a9d2aee00e81b495730dcc0ac4aaf8cd615142514aad8022063a555c2410169) (ReplayFast.packedGroup 6 0x17dc3134bb5847a0e925d9c5fb209d0b2600c82c903692ec62cc8460975f04cc08f4bad83660db4174805896db1d441d2491d87fa0f6a485c3770b520562483c4a701a1239623f80b491b7072c17982ed031606340028b6c91af236c485890711ad236e48e88db00fe239248ec075120e24725d5c13d019d2c2610c81e316112e5e0f581ed03fe07e45bac21f07492c260e685eb03d207ac5ba8b09043e0ba45cb4805840220125d4c56f0c852e9e2f9904e900b07a40f58afd10092e2e1f283b296df12b41724aad8df21c144a648df91be080c5b788df009a17bc5c58b9515592e7e1b69050973b0dd45b24505883e40e41ec907f0b2e14125cdc2eb03192e6621483b2971f080c2f7864a96f3168c55c490780f201dc4834805801e08044028b79171e064a5cbc33d07492e4600281eb03d2063c0c98b87067a2e425c7c33d171d2e560f581e917230d9c5c7c23f07492e2e46f8011170f064c178818e96f30804007880505e2064a5b7c8df03fe2de45b78296966300745984b85813e00aa5c1c4870cb52e065b3802a96fb00440c54b798bde237a5bbc4eb01dd2dd60e685f7031e00140d94b73803a41fa5b8c1ff03d52dbe00888de96db17640d94b6b88f2117a5b4c5a50e992d9e3c888228c2f0be430b81e096cb16943a747a9803a17f483f84e90f512d8617b80e896bf1b54599860e968f147c5a34b5d8b32167c12b4b5b87ca0ed25acc5f712e50cfe0f6833f03d12d5e10381ea96a70c3c09a811e81632b8405847a9a072007420f8b310a0b14143d44b478836212e4258496961b19843fb46af85de2afc37886af0fed245e10388f3862207aa42ec20910b9238e2fe801d11c5239e0f4836505d62352471c1b105d607b41b288dd91ba07b2470c20503d5237e0b681711d5d23760f488d5848a0cfc1d248d385d60e92467d051035d232e0fc81e8834700540d1480f82ca05a4407404d82ca05a40b6816f009a232c5a38ca5168a001440748cd82ca059c18f811e919701340b38169002203323fdc16b02ca068a028c0190f0501361cd816b02ce0e541cf838d02da01340288c35025f0034815405182d6059c0b8842d0ed230e2026c04d025e080c028442d8022059c0b4903e85cb2d2c1db412f807605ac0b385d30b920ea446588cd087e0124467405191c201340f784a700a223cc5a385c102d605940b385c902d205b40b888e311ae23544698429085a32b4210901911ba0ccc16f827b0ff60b943bf8685025e239c07e81010932237c47dc3210a9923860b6816f194a173c0b585d3002a007462c8cab07ea0f9c04f88e080a305b40b78ca5000210941db881d0f2a01444798015013e3162479c16d02de32940b58165013e31640d1c2210125013601d816d009a068c65b48d98bf22c320d1c5c90ba610fc1d4817102de00442f781930516068c662404d82d6059c026891711b20124479404d82d623ec026804711c523ee0b5816711f6012c46a41a3802217bc80c81e90346063a5a7c00d00c52d2e5dd8494933306f40cd89990f952d1e0b8816d194d2d160b3816901992d0633784a0967f19143238349167315e43834b3788fa090c32d4b3587ca18341e08b33a04621fa598c5fd07b12cbe2ec864b165b1914595c4830cb52ca62818b278b3e1752592c66d04d52c8e7cd8fa107861a940ce4b218cda09a258fc0b5048207a258ec2ef13761bc435786b720912c6e28386ee9633139433384a0902f0be440b4b17a0c607da58ac2350c9d28365068049009a2642506ca0d009625a21cbc1c10c1e0e5c0ce46198a0a144c077420b8c32082a587c00d01952c3600d84eb20fd1a7634e80f4961714543784b098bd60632583c5e10bba1892582c54108412bf60f4836703d52be62b6857309452bde0358065048e02ca544c1d1057606ca02cc0591511275e02c89d6933701644cd431380b20c4a3d4c0590f51211602c884495e7016483b45d580b217521d2c05907492bc632d824315db07f40f44acf80b207a40d881b503fa0bac1d2484f8986213a565c4251587110420f4ac185fa07b2437c86f153928b60818a2c94ab00bc3bc4897912e1252529c3b5104320840bd4a4194820eda51bca37151a04045c449e993d229540838a52956b12642a54a83864a07aa520c16d214526ce0b789b2936f07040cd495780220642499c7c9076924a627582d090df2e940808a4090bb0034033482b8f32020a407c2c301d11f5629084948f470f7c1da4789895a0ed23b2c01d03651d8e7ee87619f923e523afc00d0bba28823aac9b707691bf610781e88deb09bc350c00d0266034a2e8c0190361171e18f81268b7f150c21043cd8dee2a0a1dec4bb0941067e35083bc830300741ed412b8cd6179202dc2a91615016602d83ed00b1035e0df819a80b7350402c83df00b61d943b183cc80b3067c3b287610ba2171c02c85e70c8a3f4c321405980b23502043d001092901660cf818100b61d943b187610ebe17442e3860101ae021c3d1812b0b7e1e2437a8aa70dfa10fc32185db0d8e1b242618f9300b234b469f8c55095a10a41d98bbb09251bf637a8aa7033e035c2df87890f4617442e3843f0c02060402d87650ec61d843af8643214a176c6aa86c91f26016237ac0d7010e06043b2876103c619142ed87d48b7f021c09585c70b7e1524415854a8743)) (q (ReplayFast.packedGroup 6 0x9ac174826c90ab16ec2de907f10aa0f5a538c17d13bb096c12c49ad85fa07aa4d2c5ef172101f623c866b15f219ac4cb8b29094501c61d98403078100f625b84d5093d000600085c90b8200f4246854b0a92059c0b28325023d000601e816b02ca059c0b4851700e2107403e8001094e2774538802f134a26b45f488cd18c2032c137811f05fa06b2043c087105126960388517007a059c0b5841d13ba00144d689a494e3129c2208ae702ca05a426184c901da314414e82cf058e30dc61c8495109221447cd8a158fea2fb24d2c16502ce05a45f488cd023e269417e8a14800300044d6c07d00e2110401e816502d2145c538800513590006038841d02d6059c4ee800097df05940b4800501d52b9e1e28ae7092129c61d48faa935b29c461d400180e201f4220803d0a2e05940b48001053a03b42618c3a80032fa40b38165023e0bf446689a502d200047fb84c301d6023e00280cc80fb00f404789ad17de2fa446689a500fa00740b2816702d2145c08f82fd17e2033c253849510a21fd45f58b4c97e32fa40b38165023e0bf446689a502d209bc12c87f3200e29c424b4bef82d605940d149ad80e210744d6408f811e01c420e8bbd135a2fa44668928811f01c420e89ad199201c40b5816502ce01f461e803119162334674811f05fa1e040b28169041e023c5f58fea92530e6c0b2838d02d2006c074892901d52fa65f4802f006a30c25f4cc2d0062315a038c97500e22fa463b802f159231125f6cf99169a2b061078ac097d3107c212803d02ca059c0b4851715922fb40178035186223344d283ed17d20eca5f6c41f084a30b40188c57119a2694571816502ce05a45f4c823103e1fd48008495094e033c08f826f05fa096203dc5d30b9e00ec1fe83ed00dd01c603d8ac900e129c626180ea94b303a4076801b09d901c60b5816513a200f428b807118f200bc01a8c511862233461c816502ce05a408f82fd1fca30dc00c8a1581d203ac14e84c3030901ee1d480610be6412428b803d0cd217242e0848d0cca153403d848d0b9e17240b5816709820e541cd81690ed225ee14d80ce80f7236403d86ad82ca05a400c82cf01d101f661e802f18c901ee0b5816500f630f401789d118c901ee0b5816500f630dc01789d118b901ee0b2816712ea01ec17e811e80f71ab4038cc7902d6059403d807d00e225ea356c669134a05940b486ad1fd60a7407649a5987200bc63046ad8bb617cc26186ad092e21247d08f9b0786066c1ef81b70c5125d60b5816513a100f60b5816514b227444ba8c49134a107401889a514b22f9c2e785d307ea285401e4a59934a2964018802f14e129664ba89a5185a00d452c40438cce412201ec16b02ce010c4d4803d14612f9e0b581651703005c22a809494e331cc2a18c5692eb25d44d24a6da03e05e252cc39b072a0e7c1c68a710a8630c250aca150a860f9c6834a1587ce322a4d2c9a502d605940b38a1518da00bc01a8c3f191a1da4656811f119a0bf4677800d02d6059c0b4806303de221c13780ca910f221c12c4a15934a00dc0198c2d025f05ac0b3812e93bb003403249d1802602524d6c16b10b926960b58165002602542e085d308b6269401c89ad096617042e48c910d7a15224d6c03307360e541cf838d096629c24d2cd19096705940b484b2933f1b8434a499d8cce1792037c00d00dd158607a80c78ac2031a4c8c37906f6271a4bac16b12d310e442e41998cc609a2037c16b02ca01bc4bc8199142a29b44ba801f149a068452c8005012630b4038839b072a0e7c1c68011186a01340b38169133901be4ba896903322fb44c8801f071a0e7c1cd8395002230d4026816702d201bc4cec77900061f1c4118be6932325a450a801112ea001c002816b133e26944c8899d203226b42b184fb13a2097461c49d1871a0e7c1cd8395186a09543f787ed0f1a3f64015817d05c60cdc4e3c69d08e526460cc8011000a059c0b4826f019e129c4c88b81076926461c6839f07360e5461a816b036e071462285f7036205d40f1899092eb05a40b389c702ca27445f68a1517d230e44ee8517000a03ac26181851882138c61e83c312ea20a25f6c16502ce0bf4080811f18612fa60cc8005101d2856002816502d22faa037c06f185a00143fd4199800a0e6c0b58165072a0e7c1c68169186e281c0088c35037a262c5268a1517d206645f5c29d01d12fa60b381690fa21f2c3e48fd917cf0ed40bd84a717cb09bc0674a15800a05ac0b28a1493bb05a40b289d102ce04844ee8103186128561078075012630b2503c39b073e2f9a4b4c39b02d6059c1cf816912d2271c00f8a07142a2f940d08be78022075a5f2c16902ca00140744a1582ce05944f9816b12d200140498a1500ea30b2021c16b02ce0104021896897c710e4324871708412f8617681b297bf0bc417481b297bb176c1a283490c952f661f686d5076a2efc3074b63801e2d8a14bc1ff052d2ad62b5859715692f5e291849697ab111c4f14b07847e090c5834bd3874e0ea423e845a97a30bac11f81a103bd2f3e17386da979b19bc5e6826d17970da40ac84df17952f36337836f01ca05645e5c59d04ad2f261d48782978f142c28183da978b16e42e2845e9787124c5e0cbbb07692efe3e4887e977b115420f4b839706292432d4bb984862cdc5c18b30976f) (ReplayFast.packedGroup 6 0x26ba1c1c5cf072a17243cf868918021c1a199c16b02ca31240a2810112fe0cb44e9815b0ef641cc31680210666007c6248145020205945278a870ba60e7c3278a3d0703187c32d433382d605946248145020225fc196816708e211dc51b8a3d0c7227a40238b16828b31240b5816502b6059c2e9839f02d229ec4ed89a706660e041c184f9147e1d6c280814517fa1cb408c83630ac2149c5d0414582d2276c27c8a3f0a021d6c1c1833302d6269c0b28a7b125e31240ad8167072a17242b38ba1028a15845d2836306be0d6c383811916222874388801f00422b145bf820b17a1159e0b28a7b125e31242e081670ba60e7c1c6856706c6046432d874d0e9e16ce2f985698cca41222b3c16913b613e451f850107060e04199816b134e056c2e9839f0a4f149c300865a8a4f1d6c43586df174a22ac31b86cf04662bfa27cc38307020ccc0b589a702d2276c62485cf0736056c61c84f918561bc430088390a4e2e8227ccc4918720e0c1c0833302d6269c0b489db02ca056c0b38bfd0e5a04643ab873f174208ec2b086cf0b5a13ec4608b930e661a1c5d2438387020ccc0b589a702d2276c0b28a7b1892056c0b3838305b20b9c16f8a1d147e2cec61381190b2a13e4344868b10de2e4c2b484fb0e66194c45f8047009221a457f8a3708ee18e45d044f982d2276c1738a3f05b2287449785cf16390e060b489db125e173c338838105b20b9c50e8b1d147d0e060b589a707022bfc119833302d2276c624815b0ace16cc2d6850109f228fc3bf8c390709159e1ca85c90ce2159c5d2870702d6269c0b489db125e173c2e9802116fe1a0c2b18b93003e2b141fe84c10cd6082a341c16b134e05a44ed838115fe1a7427c456782d6269c1c08aff008e08cc0b489db0ad2159c51f850105ce264443245678ce205ac4d3838115fe08cc44a8ba102d2276c2e7839b0a4f2e8c37843818ce20ccc0b589a702d2276c2e7839b0ace21bc2b48527070208dc11d8ac51742217c31c8a3f1712140402489c68a4f159c437856902d6269c0b28a7b0b82174c44a8ba10c722e2423880490f6a149c41d80a9085e01b403b86828f6b05ac4d3856710de22545d0863917120ccc3da8130912b15a43ac833302d6269c0b489db02ca29ec62485cf0736056c0b3814508ee28fc3788c390c02202c44a862d0d9e007c16c8ac5143a205c6138b7f023213fc2ca88268acf0ccc0b589a70c6e19045d08b890092159c47b87b508e523de0b589a708ee08ec316864e8d070ffc22f8b8c866731240b28a7b01fe05ac4d3816913b624bc1cd83950b920e7c19b833306762bfc59d8ba5003e00843418ac516fe19c40bf87530e0e0784336820a8d072bfc59d816b134e05a44ed892f009a0e6c1cf801f00422b145bf877902fe1f1c0f0817704161a0c65d4839847611dc818472d8b820e343a6472b88e201244098839085d1ac6624872d17fa19c40b2816702d223dc3588119184205940b389f106c616240b58967138a173c1cd8a2d0dee156c39588b5117a230c31687430d3e1bbc300880b14521874629c01f14091cb65fe86711892173c1cd816b02ca059c0b48107021a258c47889c10d620464382858706ae2a64500832f0e5a22d445e88c30c5a1d0c34f86ef0c02202c4fe861d18a3007c4f34a9982d2059c6104a3d82ca059c51e8101153126be62485cf07361bbc4e9816b0c3a186c627801f004a26ba627c16502ce28240808a4e8e7f1cfc2e7839b0dde05ac4d3816913b62e8e30e801f15891cfe2e9839f0dc2196a358c5c1071a1cfc3588c02947f312451f8ba290df31240b2816710dd2d467f1819c83cf080c0f34a6b8202286a51fc16502ce28fa50ecc4902ca059c5a88a6b0206287245cc01901d518ee31d88b896cb17ec2f247218e461c843328b64989b11047e04c4982ca059c0918c989887199c2708256988308ec3274871847611dc4384c3f8872108254fc663051e09aa425c5e90dc2188a312c5e90dc2189237fc84b08310f361e686ff0df22a7a1e6c3cd14f5116e2e085d308b6138468c4561847615820a2c23b0a020b9c19d8c3f028a158261fc56908ee035261cc16514f6059c1b1835b0232309c5a84c2f8b9e059417182df149e29a43458816984b173c1cd8165119223043a1869f0dda19c43438c24985b17041c686b30e9d30a60b2810102d625fc19685cf07361e7c37789bb183a2a7430086710e5e22f4316880a984f17041c686b50e9d307e3a78c1f0e9930963978a9c98431a2434380ce983f19943914a3b8d1628ea54dc16b02ca25dc11d8a7c945705940b38a7f020628aa516c16502ce28b24e2c16502ce05a44e28103139d28fe51f81011535307608085691539274e0b2816702d2274c08089c8950305940b387050df221ba37bc16502ce1bdc516ca2d1501306e00c81b29833301c41683c0982f2f1c2ea4c1586ea08942fd874e8e6f15b439b4c1387fa121c240864898230c240f5491d980a2472607c57102793036278858b0b6d302e12380b4981300d40014c0782de000a602c3db08f641fa601c65d0fed3006332872497ff108423c903897fb197c39a872297f721843e14bf988fa196a5fbc8370835234e18f80110516099413585db030607ac0c8823d06da07fc4694bf5863e07aa5f9c4ad12790a8e1d482a297e3088c10d83a49653))) (q (q (ReplayFast.packedGroup 6 0x354081810b138a05142ac816702d60b7c4b3414582d6059c0248c4901aa040c4b381451452162408489c50a021d6c0ad887084170124624810b02122714173804d07360e7c0ef8bd10ef2065450e87f304b20ab20a2c1670092312406a8103138a0514502816b02ce259c2e785d30042288c30f83fc828b3124024810302ce05ac4b3801f138903566248049138a05ac0b2897701aa0512098c605101503560b2890902d625dc62481670ba60e7c0988a9b046627a431c8a7508e20354171865a826301240b2816713e215740b58977021231244e282e70a021d6c0ad81310232161c0108a7304160c0c06a847108ee11ac53a8a7d14ee18e431a8b3713d228b452b83370e620d843be40d5989201240b281670232161c4f8855d021227143ad80d486070e542e486f30e0e1bda105c16502d625dc0ad86010c3e0c0a098c04902ca059c4f8855d121205ac4bb810918922714280875b02b604c4105860105c60c0e1558a7c85c717041c686130e9e15a43a6420b82ca24242e0839b073e0e343a7874d0cca077c0f085fb15b504c60b28909189201242e0838d0a3a146c2c2858314ee29e43a7874d08b61aec35f82e30e4504260248c490b9e05ac0b281690212040c0838977139e29fc1058131102e00845394131841601246248109020605940838a7f0ba60e7c0988a9b0c3a196a098c6710212312402481070206059453f8a99145a0cec2ae8733117a18b445a88c302ce2ff439681190dee161c105816b12ee173c1cd830306f61d0c34f86ef0c02187409887a514f90c0e338810918920124083810302ca29fc54c8a2d0676157439988c102ce2ff439681190eae082c0ad86cf06060d7450e430382ca24240b489cf02d625dc2e7839b004229cc31086ef0d6e1aba105c049189204240818165020e05a44e7816b12ee051600f8a4a826311dc23a8a7d0c3629ca084c0491892042409889c502d6059c629896682630124624816b02ca059c0b4810d12c631444e041099892012408485cf0d62205c098816b02ce27144b38021144504c60248c4902d605940b38169021a258c4e0802113e504260b28167145604344ff4049809204246248167144e05ac4b5823b147a059c0b5896b046e28240b489c90ba60e7c0108381146504260b28167009227ec0b489c902d625ac513890302620ccc036807500ee285c51c830304160dfc1948a1b070628fc28080f502ce01244818131066601b40b289fb02d625ac03a8a1700ee28e41818a2704160ca450d8383147e31241958a0f0c6e28f408c8109028605141aa87a10f4e230c31683850f4a181462743038b82174c1cf838d182a1d3422f82e38c761082105c10902ce01240b289fb02d625ac1998075142e31240a1806d0262289c1aa81691392240c2e0839b02b60e7c00f8021141228cc1718a3f0eb60b9c36b88c306060e1408c8711182a082c56d81e0870b059c1cf838d0e861a8c50f81a1044904260b3804902ca27ec6248a27021201341c2433382ce01245138c4902ca27ec084804d06660e16379872d02321c0c566433382ce01245138c4902ca27ec0848169139205ac4b5804d003e28243bc87c706660cac1948a0f02f2286c3ba817f02923162199c16902ce01244e4813102d625ac00f8a09004228cc1718a3f05ce1d6c513816513f60d5448185cf0736056c2e9839f070a1b5c3df88c306060ccc388820b07f6077c0f085fd15b50cce0b38049144e05944fd8355189204642ca814a8607059c0248a2702ca27ec1aa8c490e5a04642ca874485c705a40b385cf1842205a098c1670092289c624816513f6042443781310aca05a40b389c902d625ac16fc04d00422612098c86f05be1bcc2e0838d02ca059c624886f009204c451342df82ce0124513832f0eb205140b289fb06aa05a44e48c490b9e0e6c0ad8731116a22fc46088c30d9e0b6417382df143e28fc50d8c27023216543a188690d3e13ec51d86ec828b059c0248a2702ca27ec1aa8169139205ac4b58c4902b60e7c2da85af08e211dc2358a37147a28e431c863510de28440a2873111821b3c17182e7141228fc30e8bf8828b31242e0816502ce0e3437981318df21d3408c404998920514080816502d625fc4e9813100920ccc18183cd183a21bc3ce8021150e22f4316835314ba0d44537801f149e2f44300861f101628f21e6cc49028a274c080813100920ccc0b2816706ae04641a98a5d06a229bc0b5897f065a0f3451e84f513d218f40b2890f0b820e3427cc74d0e9e1b0482744f588ee011c0fb906311161e9400f860117a2293a1e6c165121e17042e9839f071a18cc32d874d174e1d3a024c16b02ca31240a2810112fe059c3ae8759147a2a7431a8637151a01a40248c22826305ac0b28c49028a04044bf85c102ce0e34119823b13d228f431b8c1f02d605946248145020225fc11d8a3d02ce08cc4f48639151a18dc60e886f065a0f343ce88bf0efe04c2199c16518920514080832d13a6056c0b383950b920ccc2d585ad09ea13ec28084ff152e2a5451f8a87185a30bc08c86cf184a1bcc54086870e0d0cce0b28c49028a04044e9816706660b6417382df14de28fc5348c2702320e0c4378c1d15021e7445f88b5118613e42c68a970d7226bc6148a3c89f305ac0b28c49028a04044bf815b10d211dc3a18a3d0d3e) (ReplayFast.packedGroup 6 0x17740068540888b03cc01643e189aa12821c7c5e70d62389a16fc3c508820e3a073c5e7088a0b7c26483e101ce0cae1f2832a81cf039c70a42df8bb638c470d8e29037e18cc16f8275053a09a470344458bce10e45648733088213242228e2886f70c841bd4401876a16c41e140e782da124c34380e7108d0f86264816d1fba175c5209001204612442638a51078a15641f084010b0a11246378c6b10851cce210841f0a2e11045734731837a25840cd86fd83de1bf22d7c16d0b5d1cb62718a928e571f24574471187ca0cca2a0cb4301a101f62a08b0500fa40e2382c56b0ba91c0e7ec87ed10291be629080391f7d1bde20484948dbf0c7c13546c189d61afe00d83da8d770c9439246b1837e0f9435886b7841e2b82358c7fd03361f4481187c900e11abe0bd86770c1d1a8e4f083b48d3b129c58c468b980e22da344cdf11bda373413a852103591a1e203840b0b111a0e10780d68ca709d4319463d9be237ec6fa862f0c770f9456e46358a3e18bc8024633837e0f94529462d8bce2b246f384411fc1189680e8afb0c3f2b047cc461d89860a7436986cc8c272bf4193460387ce06f452945b7840a23ca0c2c3050a46061221bc4370ba916d62a680488b5f401452085ad8a2e109421045ab87be26122c9c4ad0b2516961908aa68b27124c42488471f423ed41db8acb0789162684984948b0f05c43b1456782e242522b2c03717a915860b68fd680a70014029455d8bea275a181c5ef060503561a880d4833f08cc0cf455b88ce30322a9c17118110cee0b6877884770cec329415b8476056a2a8c21f119d149e6058b1e8a3b238c82044ff8432232a27cc75910cd11de23b8c4089eb17cc42544b38be6189223ac0151f450776337825683b707741cc81da88e3080c4d2445d801a220a22dc5f315110f361ba874e8263006409843c9803612ca1c2c5fd16e50e0e2d28bd2830317f40c0438185f62c2a1bfc66f04d90df600c898286f719bc135437987ca0d5e591860e866712b4195ca51099224aa181c203031a0b8e0f48bd104d10b7e0b783e5033a1f447cd90230f9233f41e08403075d0aae0d981b5039607245ba420b874e17f42f241d986122fc20bfc55f085d056e23b80a90b2631020a2c5530b721542098c5fb059e06d208cc669058e09a2085c56f0e0d04261a187150e0d035619482d50ef5029e2e0838d0be61d3a024c5c102ca059c1c68c490216046460f816502ce312408581190092029c0868107021203542c189f9026223c439687110bca18f40f541318b820e3435f874e82131bcc39640d582ca059c624810b0232042402480a7020e05a408689c10a0205ac4b1875b0b82056c1c6813106f20d444f7814501aa280439888bf10d211ac4fb87210e990356084875b189201240538107021a05940b48167138214040988379021604641a889ef028a03543f0837d02d6258c47885c1071a05fc4fa819f13d218f427c419f809607da0bfc64103d505160b2816711e2156c2ac8a0113ea17041c6874d0e9e1b0431d413182ca059c624810b0232042402480a7020e05a408689c105ce14040b5896311e21d6c2e785c102b6174c1c68131028a27a419580d50ab6156450089f50c6a27f441c86010c0627cc3a6874f0c7617e41f940d5918205940ad81670b6e1cc406a8a00828b059c0b5816512c6056c0a285b708e211dc4fa863913f905160b28167028904c60848c490092029c083816502d2059c08689c105ce05ac4b1875b02b6067c4f48131028b156c2ac8a010c8227d2098cc4902ce059402480a7021a056c084875b020e05ac4b1816913820b9c0cf89e90216046428088f10b820e6c1cf838d028a280406a88270c5a18dc31e89fd04760aac09886fb0c02279c194874d0e9e27b4388817f0bca17ec0ec419f865608cc36741458212312402480a7020e05940b48167021a2704173850102d6258c3ad815b065e1cc436788bf047608cc43489fd13d211c431c89f4821704246248049014e041c0b2816902ce04344e082e70a0205ac4b1875b02b61c142c38357021628042ad832f0e6222fc46088690d9e11c423b823313ea27f431c89e88217029c1ab80490b0e1c140848c49020e05940b48167021a2704173816b12c61d6c0ad810b0ab227d431a864113fa27a411d832b0d9e23243a2410b989201240538107021a03541ab85870e0a04240b2816902ce2704280875b02b62044461874481ab059c0b5816512c611c423b89f50c6a27f2053c049189205ac0b289c5014e040c4bb8021009205940b38c4901aa17b45fe80a70206242439681190b0e05ac4bb855d0ce204244e285010eb601340ad8a73021611c439588690a4a14842008407115234f453b8bcf0cc2067c2f283c91a25042e0248c49014e04140268984814f312402489c5009a05ac0b2816712ce27c40858021014e15644c240a7809231240b2816713e201340b58967138a042c3bc8021003e03545fe872d02320d8c2c4867102120b9c280875b02b6029c0a288a9115621a4367847108ee289451486390c6a28420a2c87f05ce14043ad815b0dbe21c430640a782ce05ac4b38c49009227140108a23003e28140b289f101aa2ff4396811906c6162408485010eb6056c11d8233045a029c5148a0b14262044434861f0c6e24dc45f8a2d08ba082a06ac0491892)) (q (ReplayFast.packedGroup 6 0xeda4fcc16d159927de2a3842093eb09d446249f38252033a4e7c5ed1e011aee5ce85470d7524264e7890893e300c46b149ef8fa206724f6c16f02da3a624f4c1e913cf0bf455b49db88aa2f9c28249d990a2208c4e949d78f92401c4e9ca350769273e3e490070b5b16b41db49c98072111c6048bf6881f103c24b49c79076209a206c40d092d27162f785ed0bce3b6a4e0c5ed0bce3c324dcc5ed0bce3dea4dac5e70bda3daa4d7c4ad0fa9269e80e8a14934b00d46bb49918bda179c79a49898bda179c6e049838bce17b4742497f805e372a4bbc1bf14da035a4b5c0310005259e3e887f317d9258e018877881031e6404046258c4a22da484c27512111a2613a868892a3151c81c4937a1462e2a497cad702f524ae1f38ac6921f109456183c092131f1c3f98a7091ef0f94416882307822b2c5c548f38da6183a478c1bf0f8e1f44473c1790dfa035a471c42512a21082467c82d10a20b7a464c7fb0bb208841e5847511ce0522462cab10fea29c2461c2210261217e0d881b505d60782421cead03823a5a3dac22115c11abe0e286ae8f3b12b4421477d87da07144dc4733859e06ca396c3e70781162619081ea8893148401c858882b71f2422440e7a072107c28b842505c901ee0fd81ea80d3039c034807b02b510f621e85d48c5b166455e407b803a01ea304c4c3070901ee2f385d917be1774304807b00151826553833d10be0a6a219c3df08822cc20adc0690bb6056c39680e700d2056c13788c5086606f452983ed0bce3892219c16d0bce09bc62e8df91bea10cc3048df10fda24ec3178dfb154e0bf419082591bd910ce5648c3f0a561ccc22984b70865056e07385e704de18b43ce87b5118606fc0bd87c30f1a21842f388c307da056a316c0e70efa179c13788c50c5a05b42f3826f037a294c57a817b0f8e3f64803893b1192101c1f685e7092a387a464c3ed1c2918b60b68df91be637c46fa8609127618bc3168dfa918b179c6ee8de703820fb4574881b0f1a21840adc02b02b61832461ce1f095a389a460c133019910ce21985d5089a107a45fc5db062a09b41b681ec912f0c241a281ea911740e420f85970ada15323dacdf9095a37ca035c063118a01aa034c7b500d11bc617a86f090db0fb40e28a528ec7059c0b5806289bb0d1c1a284dd07260d1c1a280b300c518f63c787c683530bf40d4817c878b107c2cc854c871f0ba419e829a810f0d1419e81ea80d3039c043838f078a129c0348209154e2b8457e85b706420a6c1cc822480d3176c25084a30b2e0824553833d021601a42a7811b063e0a6c00682f3019901a657c85710c920fe403443c584de37a41e28def0bce38340df817b0ec61f0a1e2c5db094e12842618de904de179c56484411bee0f144128fd902f606fc712438f81ce09bc1c78de11bde179c70681bf07da294a1c7c0e704de1d146f485e7071e180c0b68df50c7a0f9455383b505fa0c84411886d1bd9021e073826f010e1e74445816d0bce225c2208ac9071e12b46f98e1f1c2606fc1f2817b0f861f1c7ec8fa10f9201c449d438f871e37e244bc8bf095a37cc44b8e1e917f37e47138897837e0f9424d817a8d133e5444687ef03de3e6c4da81e8810f039c13785e7010e1a246f08def1c163824706816d037e2bd40bd87c71fb2401c49d840709291a2604385e704de37a43448df30c66387a344c5e704de180c0b68df90c7a18b61048aa715060bf41908688810f179c1378c3f0a2e021c3168df31c3e18cc705462d84de18b46f78e0d037e225c0bd462d87ce210a043cc3f0a2e37946f080870c5922f67fa8492916b0db402c48ad87ce294a455c82d104601c2454c82d07852256006813b040a018a445ce11095a382a441c21f03691376035848500c510de1b283a4886710cc21b44d188a6137442a410d8bb617642684107910604344f6810714d104360868a6a9107286459d810314cd21ee38b887a89a313445e384a080f701ec63b487b86861c1a438c1c517b1217e18a885e90df40e45ff8b2690d7006415c8b61036521a641183b490cf05a40b380ca8f8b0904059476182f61d843e2486586ea1d3242fc30910ca08641d2420d841a217a432c30903d2217e0fd83a490972ac43fa880a908f09d440540e78f6a039a421cb4b076920e617e8aa68c133f647da884d02f60ed4304867c8b5b16b424a467f915a19fa40bc7c70fe6202e0bd81b715523e523dac00d0f4f17744ec475f858609a2224c5ad076d039e07384490ebd1cce2ed87328f4b05b43cf4449894e11223cfc03915991e766f584ad1bc91ac60b688b715621ac23afce2b095a3882341c68315c11ac60de89610dfa1ff2073c0e70efa37a46fb8e171c561ac43178e2f04122b8457e837b0bce08947028e25048608fc1208275037e2acc0ad89888d6338ac0b685db0bce38940df88b7156205ec13a8e0504d20a7435840e79bee37a4710875f01cd1dfe264887a81cf38ac70785e701ce389408c863304ea38121edc01b07e213641ed477d8e8a179c564844d187e10e4553820915c22bc457e82250c922f8c1c9810a8ec72b847cd86828e8b10e45648c3f0b32118423f885c8e871b4c33e473f8ad615cc210473389c61282358d01d037a06722d8c01b0f05161613a8a5e8a83135425b84a0871f0e3c70c44c7801a0342224c5db0942) (q (ReplayFast.packedGroup 6 0xc7c1848315074a056416982b50b4e249449f82ad00f2200c3f4821483e7237c1b0835306be253c496890d063e242a054c91f02de02a410b412d80962bda058d03711bd02a624e8889009602a405840e182020cb418340a988c6122c32789488097234446f816d02de089c1c981f3123e012c475824704962e34070890d1726242c0a585a7129e40e449f83611dfe37dc7508217088e02a477a800f1441038646f8b8d123e05bc1af821715c202a648d816d0fca418c0548901066e07d2054c91b02da04f42be894d067207d2025c1f3123e0e4c11388df02de03844898245049a246c5c689490152243403a835f042a1fac234812d0076011c0258901127215ec09e40e1836e07cc48f822711be05b40b7814b05ba37740fc891b171a02a44868c5f01c10b760f9891f11be01d448681830151052e00c82c3035d03860a5801f100a23ba054c1f3123e0e2c46f8bcd121605644a785810b4e168c070893f128602a4480414b82c605bc03a835f042a007c3f5849d11de1efc36b814b05ae163c49280df128507ce1c588df047a112c0f9894f0b121d320f9c38b089608f4120823f1226090c4a4875d0b720564486859506c623ac0b1891b044e05b400f88ef100a1d1c49082dd0dae1dec86d87df0296027c0f947479236089c475801f11de20143a3859506c6058c46f816d008e07cc3ec906321b641cc0a382d70202249412e892c900b0cc419b89210e8f02e448045b997ea237a225c805048223ac11f8913047a086446888df08962d3c070890d0f06003403385b90516062a2dcc42502da05bc6ee8077003627b40118ac6889716e448d839311be05b40b7813d1202011c6be828b16f903862dc839301c204f2054c46b044e05b40b7807906c2085c3f587e908d2202446380a908961d1c02384c9123607e46f2480591be0134469818302da05bc10c8ea081c3168c4a188df03ba16a44a785a711a205b40b78805173a1a9c49282c301c2002c007885517123a72402c8df009a05b40b78669058e1b442ec85fb100a3a825cec1fb02de07a410c8f1097270e2c120824702b22e3618f81e4971313244f64af7891602c2044c06508fe022457b463b82da18ea5bfc5df16eb108425182570ae622ee281886e8d3322ec34c4419806610a420c47098a3e18bc3844b7385d20bbc34a4a49895a2f0a410c8210765188e1f78a490c451d0e3a1862896db083c0c14b23847a2c8a5b2c4ad0b591aee35d895096c304cc0354b59840627a25a5cdad005e383a5a1c5f91db92cee1f381bd07b901a601d80688abb006c2ae4a998bda2a6252fc5db14bd2cbe1d4904e964f0ea481e423b8eb208ea4cfc5e9133d29fe2f48a7e82570eac09543db8bea0f6a360c5f90d81203e00c880e9647049c1b98224963f17e46014b1d81e6241a58bc3a900152c461d38fba8417197c2f6820a9617300c7c549e18e6a1c724d1c9a313c22ba2582c5ed20992bfe1f681c517092b9e0df8a28935b26b45a64a15801e2852464c01511912b760f782fd03c92b5e56583b2839b17ac0e64a13803a284a562c3a916b11fee00a85f70ff51bf637e8960958317ac2f24909895a242255bc01d095a09d442589d88c3b12b413a867d092618747ca45ad90a2208c2d6488d9f2a22343f981ef15671f24805864a9553080c0f586470c8a10d40844aa3874e018254ec3a9154519d622a867493b7005c4ed499f8cba267a54dc7350c95243e811890e95331cd4104864a8f6b1ed46c44a97895a24c2087c10f092d1fee3fd8221029211d40f4831b03a223524d3c4c90552269c4674a958bae1bdc5664a8d84322bb245ec7d113451d5e26488bd16791c2e3ab87590e152a261f28933926623c2543c3ad07761052540c0390a42159a52fca5f154e30fc2b7810894bf082452f41cd8bee073253fc65d0dc21a4a508cfc911660964508870c94fb19745b24a7b8cd217cc27948e7a03a239a35dc6bb05c129e639a864294ef18bc7474a7583de29a2539c73514d129c60b7816d1c6929be01b802f1b3d29b63178f3c94d7081c18781ea94d307a410d8b2e94cf07bc4f4c9e903d5297e21c864a94bb08245538c3f08721c5c3254a57954e2b8417e820f1fc9187e30f8b3c94a70ddc3a74a4f841210e43234a178e6a285c5fe4a4b8e6a1a6a14bc29716d929162568bd89483080c5ed4a378bae401c43b8521007228da51fc039006a384a51ec7f513b128ee22684530a661752479c26f11e61a624e9c4ad13a528e681284ce946f130c626907e946b12b4802479d8a461e72519c4ad178226ba2dac38d0b920e5419385b4945b081c3254533886a14cc2104a2b8a423c12514cad702f1289e2c4903712ef07bc107897691cf06fc47345a18b421d32512c4ab09521bea511c0370066357250ec65d1439287e01880351ad128763708698943708045ed46c78dc21b1a312c16f0c49073652281cd03222eb40c74a1997be016250bc71d06d61d3a50ac80504021d8a509c7fb04421472508c72704de1a6a507c5e71e85282e2f38f4c9413176c2ec84eb0d9928161ba8b6892f705a42e4839502ce0e6c2e784c112f5280656d8a0093cf2b844f38aa6940317b476f443d87da261221dc43b087927fe2f685e71c4d25164a283b293fb17b42f38f5693f7116422885d490fb1f2441a887d07651bde3e490070dee) (ReplayFast.packedGroup 6 0x237a142c8df0172237c0268b4903d2090c1d2831503d507260e48f091c9e149477d41c98392148c28f8e4c839328ac72c41a18cde128a070c66f16e902be39f88ba803f237c00f81a1063e0c840e480e1015e09ec5c780e111be068418a8309009a0a141d281f90642007c0858b95045d0a1607081c911be06841908309063e007c13f82850ade042c2a685f104062e6c096428591be038400f81a1063e0c840e480af171e09ee2b6841d0a9d02be07081c911be0684190831506120c7c00f804d028a09ec1d2827f025a0bac05788df03420c54184804d04f60e9400f831f064207240a280e104fe04b417681e90402303c065801101c109ee14288df034203840fc801f06420c2413d42859196038213dc23f048608bc0858b48845f0a342f8818c83e70b1c36840c19632139416380c1023105160f9814481c308bc070423991be0c5402682f103b22372117c1c911be068418a831f009a08bc0ac82c3044201d41e585df03d221143af422f91be068418a8309009a08bc11bc219074a0286159801910d607d4050422f91be068418a8309009a0b0c00c80e902960bdc11c41c991be007c2ce8597032e068400f85990b3a08bc07088df0516237c18a8309009a05bc096820316fa0bac1d2823f0496026446b81c91bed08be1178203045e09ec46f81a104fe08dc134822f009a237c0d08321063e007c0a283a90bb62e447f3427b8342237c1178237062a0c2402683a503f22e541458204846f237c18a8309009a097411b82eb047323545ca42378bde255a025c8df062a0c2402684ff074a0acc46f83150612013427f83a504fe028446f83150612013415580050096176c1308b910322078c0e588dc8097013446f8309062a09a413f804a845f237c00f859d0b2e065c070421785ea09a20d0c1ed0342085c070422b80b2162210bc8df02e307b410f8170842b237c13f82b30151068646f821504ca0db40f581f90341085614588de83eb0ad417980e883e715342b6841e838f0ad414082648343237c0268b71074a09fc15a826482e301341618019043209b413285df17be0682025c4ff0749007e025801f11a2004c7f340af83c62df2025c0e111be0b0c00f88df015e012c05083ca8097012c070412d8cde09a2070c16d02de3a82057c12d015e007c46f804d112e2fc206ac31503d902be025801f015e0bc446f804d03da0c5446e40af924a247c1ac806d11be05b40b8816f122608ac16b82150fce1c0440081c7055e01d414088df051e1a7c300816d02de1bac75186d5129501d600a81ae8097237c1458925003e01b446f804d015e02a418a804b01aa23bc07087e700ea247c5f881e305ee081203ac04d02de085403a82270749038649280a9009620040708925015205c449082d50ff2237c18a80af009a05b41d281f903e5035649280a90096237c18a892105aa02bc00f806d009a05bc0b080d517e20e9448f822703f2085448d8205093a0cc412686d70eba252206ac9250152012c49082d5003e01b40b6817101aa200c3ff87e920be01d448f81e303e707cc48d4075873205bc10a822b045e08b4489894911d60754245865a8097237c190831506ba0d6c4a7890d0b521d3200fc8df003e07d40258285015d012e00f88df051607d4054804b009a237c18a83a5003e01d40f1827f0bde3ff2102c18d0bb609a20fac04b00ea0db402688df003e02e40f2c2b5074902e61848b70815f0c2413240a984ca237a050c5df04d1007e46f80af058602bc05480a100ea012c46f804d02da05c449280b9121a0d6c0f2830903c60e9448d82d301c2200c3ff87d720be007c49081f3866209ea00fc2d302da05bc17982f505e223bc4a58913038e007c30288eb07f225220f2c0af0172243446f85c70152012c49688df009a05b413682650cd219b438d894f025a0e941a3834912022ab40808e46817302a402588df009a02e4132812d03430a1c1d2412d8502237a05cc8df0152249403a804b009a05b418f830916f2242c1d280191286253c07786a705f61b2c77040af815201d40258224815301d446f816d02de0e1c18a837306da087c1ba892d0b8e2434538894f0202240482a82bf155a3a92050c07502da05bc05788eb0466246c05c80a9043e377405082091af902a605788eb046e244c03a82331236078c05c80a90096237c026816d02de21141d2820504ca06846ee80a11af902a646f82f1015102e605788eb0466080c48d40af80960fe44a482350472246c48980b9040202ba05cc07503c6237c02680b90342087c4228264817301d40f1804b11be075c3ba80a985d6099203ac91f00ea08bc1168949025a23aa03ac91f03e6012c46f804d02de02a447581f5121a01d410a87e7100202e41848315074a038449282eb05da244c00f88ee81c30b4c06ac17102de0ab205cc91f02de07cc05488eb03ea243403a82150fca201c24e88df0b8e058c025804d02e224b4070890101aa0afc4a68759065e1b5c16980b9074903561a581e4817305c448f81f303ea24340b780a911d601d410a87e5100e24b407089010fd2127446f85c702c60e1c10b8925125a0afc4a68759065e035436b892105b202e447742bf8afa2a9c09e4217923e07cc05488eb03ea243403a88df02da05bc15f81e71bb907d648f81f3015223ac0f681f30096237c026817102de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa741678761037a3322064c68b053232ac3388d330b9e17040b285d302d2129c0648867000a2fbc07484c309da0fd436286b917860b3c16b83ed140e27f431440c9894e05ac0b3826f01921a9c00c8013199231940de8af502f610943e380650b8e30f2353c16502d203a4075829d0986224a346c00310a11a2e12885cf0b9213040b38169019a00444bd45b58b8216d2343c0031151193e2e0816502ce1724024811f0a9518de0b281690c6d18fe00e816502d213ac075463990660dba31bc2c701d10e5e36a83968743083c1d0463582ca059c090462b8782000c41642dd8e6a18dc16e4605888e0f022f8c0eb0baf126406645498b8205940b385c90242047c192854883ff0d2c3e3401f803e07fa2e3c01f14a916e600f877e8b57007c54a4595803e25aa2c0c01f12c515f600f868a8af3007c51b4577803e18d22bac01f0f3d10f600f843c8acb007c51a454f803e2722294c01f126d149600f8fa68a13007c575449d803e3022245c01f0df1112600f844888df007c3e94469803e1a1a231c01f1599112e00f8564886f007c80243d3803e3f021e8c01f1f7d0f2e00f89ca8763007c3b5439d803e1d9a1b7c01f0edd0d8e00f877286c3007c45b435f803e3f721aec01f12750d6e00f887286a7007c2eb432d803e33f2001c01f0005098600f89e2830f07bc101832d04c2000420e82090c7e18e400f842506a60d6c1a587c7113e25840bc81b706ba061c2d58bb6830f007c622818718ed0d7600f8c5d030e30da1adc01f02d6059404a80051fbe129c5a24353803e0e6c0b58165072a0e7c1c68c35030e274462c434b803e1de219bc3e705f50cb62e985c91fa509861048260860f0a6c43342618092078c10181ef0c7e19041838013060e40e4220842504c20f4c19b832d068e31dc0618c64868f007c0c3432d988a030c61e4261809205940b38121075217941968395071a0984193432f8b82174c1e98460860f40e40b281670242012421285c102d60e542e9838d01262c5c196832704c213cc1978307068d0cbe1c68395009205940b38121064e0ea480c828f03420cba1a3c5cf066e0e6c37785d307fa0124130844102ce17240b480cf0d2a129c26081dd09860f4416b806f0762206c40e8fa10f2a0efc43a8c64866f17042e985f508c10cbe1c68395064e173c0b281670b9205a426080cf04ba03a2130c5cf02ce17240b4866304c219bc56f432d80920c84196865f0cd625ea196d0390b82174c1c684f30e3a1d3c183c5f908c10a66008829910cd0b762e7839b0ba60b7215fc16b02ca0afa17dc01f13090b762fa85f307ea18aa16cc01f1fbd0b5e1f683e71a110afe54282bf132601fc4bc42bf82d6059434642b185621b72157c01b16ed0ab64268a60834f177c0d3826885570fa43078b3307850a361f28400850f06cc11f81b4850b142428784a084fb141c378423d849602d211cc36f01dd08de1a48706845f0b54129827c8457204c42d8528831f17bc0c742158bb2190a102c521022107fe52a89ee82db06fc0b683e501862cd41e083cf104a3e842af8fd902f60cc460c804503fe102c67e41ff88de08d4217883f0fc207da0fcc2e9086d07961748589116a40da0e9c73517fa1c7c2cd856b0a95072615b828104d1065e3c787c9005a2c741da40b1859e306a054c0cb01a215dc09e40878cc609aa026c5f50bc9012e0de839d02f5007e0e9804b003e145c46f83210cda1c9402680870152099c1b881eb176a07b2054c04b0162021c025801f0a2e237c190866d0e4a01341ba822a810f012c46f83210cda2ca2025c04b0152021c0b680b7003d03860708e471c7a147c71d40e19dae14942918ec2816f3b8c72085251d8d021e07088df016e177c0438149058607243af4087803e145c81c88df01c202dc2fe808717fe11842d38196816f021c46f80e101aa007c28b9039015202dc5478196816f0ea40a488c9016d074e46f830916ad05c660b8460810f237c07080d5010e177c0b8826303a600640da41d3803e145c81c859f0152237c07080d5010e177c0b8826307960564184804d046d05c646f817101c1035618a9056810f013446f801f0a2e108406a90390b3e038405481e5010e0bd417482f304da074c5b481c91f2e056452c408781c2237c043804d074a086446e814a83cb1d7c46f40878612021c13541d38a12237c00f85172072167c07080a904d209b418a81c902b205ba0e4c221047201d20b7c01901d1035633780d481c302a4025801f0a2e237c026816d02de29c475285250a463a6c0708e9c81ab068457c88ba8153007c28b88df009a171c05481c901aa0dbc0e9805917e9074e0c188de8393237c14080a991be0c7c00f8517024a171c026826506de060c0f5823d06960792025c8df009a234c05488df04fe080c02582eb16f9012e10180a90096074c46f827f003e145c0b7812d040a07240ea903903d22cdc5a4404b809608520e9c8df015209fc1c881d30e0e080c2f78285039606320e9c8df0152198c13f82030606075411740a991be013405481ff20760c2418a83a503f213fc14287070cc60a3411781d306050a1600f851711be05bc2bc8575084206840e441ff91be013446940d591be007c28b85c7063e0134132818303d60dcc02c40a991be013414281f903fe0e9418a80d506da0a2c05440d581aa) (ReplayFast.packedGroup 6 0x5a44b28021138501260b28169014e006c07483c9074e203c46685c1073617241cf81d703be17d42f5903d0a9a012413185e480ef00041e4802502ca05a4053801b01d20a74407839b02d60e7c07f807712dd03fe07f85b4804b01bc05388cd0b8205ac0b281670b9205a4011802512b2256c081810112be23ec4ae4001814e0004082842d195504161f3806e80ef10b40eb400180de029c407839b02ce0e7c0b48173037a075c03b8001025e00844e1810513a904be000816b02ce2594082898c80ef06f41a580a70b9e17040b281690f8e1f440ce819b053a083c0f481ef02ee09bc08c812d14b101be09780a7101e10b403b88cd00de01b45f48187187a3324655809f037a0f320c3c0a7119a01bc0368be9085a203c0b28169003603a414e8187186e30cc0de85b4879b00ac1e3c78b0739061e037809f02ca05a4053801b01d20a7407584c307920f1c466806d17d210b440783fb079a33441b180c92002145c0c386a6879b06f41e643fb82d20594053801b01d6130c1e48cb10192145c2918049064233021e6d08f03390f1e03780a7085a01dc40788cd02ca05a46428c8b1862320400d809f037a03a4015829d0f1e27ba037c077014e23341e38c8b00de315a1e3c0a7101e01dc0b5816502d20f1c009878101d2083c14e806f187a1ddc664406f80260e9c03743c7814e10b403b880f119a05940b48c6517d2317462c801b037a03a41c6c34b053a27ba0c3c321009101be005816502d2006c07583c902d6174c2e489750f020f1c0378be70c9e078c21f83fa80ef0e540c3816502d201dc14e80ed09860f0c24e882c830f05940b48077053a03a40098005014e203c62e8187168901de03b82dd814e203c66b4077871a029c0b2816905ba130c5f780eb002601dc6398b41030f129c053886704de175a03bc2dd09860f3441683c1088e05a40b280ed17de0ee42e785d307ea1104053880f07360e7c216886703ae097403b81eb037a32b40c3841e879b05a40b280a701da2fbc80e83cc85bb0b7405385f1078620b424e8394879b3e64107868103d90e5605388cd19310b760b2816900262fac16e438d871a0ee4053880f119a173c2e0816b02ca059c0b4848d09da2964075829d00260e546428c57193e132452883dd105a06f480e8c811f321da44be8be918310e561c68395099235321cac16902ca029c2e783b90b820e3424684ed01d6004c52c829d101e0f0c414882d2002228480e86ad0cda0c8481b86ab041e3e6466e438d82ca029c060868f105a18dc00988cd07360e541cf838d079a299424e8c72879b059405380c102d20b1c07684c30cd209b4190868f1052400435388251fb23e8441686370026001408c826f119a1ab41e68be907610f3605388cd02d6059c3b48763190207bc1e646ad97ae127463f46a7814e203c4668c8519a22f5c671468f814e05941638169136203b2346c441084a24aa31ac6350335029e0538cf88d171484064468184ba219a31acf9b076117c62168b3b18b1175e216860318b10f360de8176874340041af42dd802605ac0b287810742025216bcfa1065903263468496814f03241e480a71a1901de0b58165131601dc52640a7873603241e482dd079a006416b80a7000209440b2838d02d2175c26180ed05a22c64253800310d1175e06483c905ba0b5c05380010d0d0f3606483cd014e05940b381690be10f3606483cd014d15260e2898a87f705ac0b38a0d146226a40238b0085bb032405382dd079b05940b4800501d22fbc24c829d0002059c067826f060f0d2c49142dd814e03240b2816702d217c405380c902ca059c0b482dd00320324128839b071a0b4458c85f30cce0eac128839b072a12ec4338ac105350b762eb80ec814f03241d58251072a0e7c1c680490c6a0c9c335899709ca15241fd8681079a0c1c053871d044a07a406c88670ea60b72183c39b072a17944b983068d03032431fc66b075617dc82443fb81920e341ca8251009218d4193866b132e0f2416b84a3094e130c1e188251f6a0fea2a4c251073605ac0b2838d02d2004c0d18a0287f70b5c1da43078bd60c1a1e6c0c904a20e6c0b2838d02d200145f780e909ca0b42197c1bd05cf07fc0bd42bf895a22b2064c0c90d150a6617387850db5032606483b904a2173c2e0816502d20f3414c80130d5a03242f6800900c2173c1dc85d307f619742f2832f05ae0afa14cc2990cba05940b480e901d61b142f684f30a9116d656a83b0857f0e7c1c682be8533094406483b90b9e17040b2816905320f361e68a58853303241dc85cf0b82174c1cf838d05320fcc2da801900260b5c23082bf844a0afc63c45b58bda05940b482510b6a03a407586c5165e05940b482510b6a03a407586c30cbe17042e4854b13c10a66128816502d218fc07482cf0dc217cc2f480c90772173c1cd85d3073e0fd4314829903ad18fe2f985e90b6a002482643cd8b9e17041cd8165071a05a427688b905a103263458d3304a205940b3816901920e9c00d892901d203ac2fe863f053a130c1e684a7092621443fa8b4d05fa047c2da865f0d0226f21e6c5fd074e0a6412885c102ca059c1cf8169019e09bc7ca87f3200e125c28b81210b6a413432f85e90d1e217c1e6871c81931a2c14c85cf0b8205940b381691956032406680cf000a2fbc13780e909da)) (q (ReplayFast.packedGroup 6 0x17b42dd888917fa0dc43a4825d03f22afc1688657039e189a24cc5990a62113416e43558bf213841ea434193020d4a18bc53b05b90c2e01082cb83ca0dea125c31f03060d540f5421d8036301209ac52f0972127a08fc2c300320534050816f023e02f418b8263101208741258092817b099405e8680823f04d4185811e82031b0427585f500360b3c098873301e218841b9810085130b2c15d826285070a0c1448262810f0a3c04383bd0976036406784c7093215c41a0467f84ea19fc40a48b987ca14a44878352916f17bc50a48b588522dba456c03308c522a618f8264912f00742fe81b08d9704cc031410191b213ac2fc810116d21b2a390c78b1fb23ed401680f30e41214e39a885291273a7c1f28e98909b3a8c0e28f0c8df306f437c467b84ea0d74426867a86ff006433782c306fe09a21e8c03307a1223e32f85ed14951cee0df892e8d2f1cec3498bdd0d2d222632f89e082e313ac2fc866702e22c621bfc86f06fd21ce36686c906d61682437c287036a2f7c3a3486982662c3a24cc4990236033a219c3b308661052433c5db09a30f943d087f08837113c20f417180362f1c48e8c050fc61a9c4c3867509a214ac0b843bf87ce01c41df841b0986145c1da84a7093d08160af815d0409193e317864e82c305840b187f115a2009a432c3df14861afa045c47f0115216e147811890ab0a3c0cc44dd895a15da14dc4dd05351bae1f286ea87f30f9452840b387f202cc2428646810300bc04f8081076121163368804908704fc0d5483f800a20862fc84e1103b095c40cc4a120fe30142cc856b178e0b720fcc33d03f1204e2cc847905b908fe11f839907161412407c4ad149209d41da89d9103e1fd44318f950d4a19f2026c3a700991b1e2f986c6901b10a44a24809843a06ba403c3e50c092016190880384d61b1413646e98cbe1ba425e899490032b845278b371591134e33384a3094214ac26982dc8fff169c151408b81161f123f5c6d515a60cb2362c2e90d8a07b23f4c2e905a20e1c14d425f84ba097c4de42c185820c54132407980f2066a3b2c5fd0ec91f9e10180a703d607a40c98b87047e1d1a24dc3e90936227a3f2c63d00551f86541897705c11f6600d86bf01d61f5e07c83fc8c33186448e423d8f0208f404d47d387ce0fb473547bf8f8e05ea1cbc3ed072d1ea61f681c502f62fec307439785520e5a3d0c4c315260ed2071c0e3024d1e7e5578545064a0314092479583d607a418c830f0ee50f6600d83d88f0b0fb40e288208eff06fc0bd4779a0461f243bbcad707811dd675c82751ea1022600280888dbf176c2a186df04ad0436271810c8ee70864131476f89762aba36fc5db0a8602bc251407980f200aa044c133011104362ed825700360432342c4c7175513f601883628343077405781a0818313f45e680c08b1f09941bc81ea86ab09ac5948058864719b419181e50dbd051e34283550b1e1e8486d8146869f042c11b834f01a51dae2e58507030211823b4c59908bd1d9e1b2842c86870d0c131476380660b623afc31b04c51d66193836715c10ef633083bc8c37186c406475387ea116442a474d80261e0a397c4e910a915ce2b9857b89020b7206dc0db0e5d04f62f6869a80bb15ec02e813c8e8f0cf41b382628e4b147c1e84721800a05ec1da826f120d1c764a88547064a1c8238dc2d714a108f623f823c8e1f00c44bf409182aa053404881ed067e0c9a382c5d517fe138c00d845508a6127c39f81708e031c3c1af46ff9e1e09d477746f99e16071475046f1829a03a2194c843037a0714776422f865208ba2d1c5a309d91bbe07b80e88dd70b5c1e046dd865a3e842be8405078118d60de8634847308e40ac40a58b06123c27780a510311b5e5aa86df063e060c14086c583d60db402c44e580320eac16784e51f5e2c62361c59910a91ae62fe8385180a166416e46ad8026053407546ab8036223a353c5f500361f8c4c384e3073e0f6c2cc862d180a14bc16e468f859e13ac2fc8385030200740da87650d1e24743108101140a1b2a347c5bb0a22040443286ca8c5b128431682568c0f0eac3034681a0d609b2054c39105e202a2281c50309d9193e28f83d2875f0f941d74165806e111c0b24007800e179231bc26d04d2416419e82628be307045ec400180022862057c001015d175e000886e8bab00045bf41e5800207920fcc00103f105c60008170852f000414b443b800210ea0e6c0010399174e0008a3a8b9f00043d445c9800227ea03ec00100f90836000820c83b300040ec45c180022e5a238c00108e115760008bf08a3b000458445058002237221fc001172910b600088d487f7000428243c9800214721d2c001159d01660008058873f00042ae439b8002266a189c00106250e56000908686f3000442242dd80021752131c0010749043600085d920fe166460284a1021a1c120efc62f0a3e1bfa0ebc3b7031f3ed41ae4187888e42620bbc003105a0efa0b5c3e505f50426084864482d317b454d41678bce29ea0b2c62f168d04be0df8378820b2ac41b041038a4210da080c6650d9903fe1d385f500dd029e101818e80ef0d2c478406f8cda4122024c3ab0b650096336832104d90086190837e80030b741ca806f02ca05a400083c9003603a414e80250092029c03b802101fe2732053c16b02ce) (ReplayFast.packedGroup 6 0x18ea43dc2190612098a13ec27d0d9121be3938a60896700742594865894e2ba2328cab1203a194241fc81b10463e6c55886518bb606fc32888138f0e05ea408c7c9200e21941da46af90823f641f681c50d5e2f62406c17b033a09bc14e812c901318bc1b04753889a1d4a3d0c56f0847108c3f842ab89920aaa3b3c5db20461f243d083c28557071415547538862107a3a4c30915da098a301c4ad0c051cde31789f88b9f208c41683e507820f0c5c58071076a162c232817f0abe13bc4e344af94ce2b9a1f1c037088e18aa1d1d01509410e062ec881686a30abc1c08a0885770aec43942db905a219a158c4470745092e26488ce82bf19f41a882db0561057625783e3076904460ae815f022102262e789ff049627f404489b50c7300dc2eec44705670f9c315424b8036177412587831311092e04489b508520acc00d85cf13fe271412589c10867171c3db424b811226d4214824b056718e44fe424b811226d412584290792271439b87c702f207bc04489b50b9e27fc01b85d905661d9421989830f2a2a0c0e883cb0aaf18bc7c344338aae264404489b50b9e27fc01b810d086626e2159c219043e271439b87c702f207bc14e874913220acc60882628e93271439b87c702f207bc39b87f3135910ce2198553106d092e04489b5085218e412589fc8c7302244da85cf13fe00dc223844b05b2000c31c88371372123e24784148c7300dc2ed844b15420b62125c24b021a26e2125c089136a10a42ec81b70e6e1fcc0d9829d0b9e27fc01b824b130618e4219c5210bb210542198441103e41fc8009012849702244da84290b9e27fc4e2824b13223e540ba83468e6f02244da85cf13fe1bf601b834a8b9f173c46489c08b9f173c4fe8017011226d42ee800b001a262401987e71389173e3a483e7011226d4416882300e20d82044c9c501120e741d885cf1fb23e6c3a945cf8b9e202400c89c08b9f1cdc411882d0ece27142ee87831312027c04483b10f320e747ec85d907f6173c22089c10dfa020a2e7c8c913fe02242ee801d0b9e0f24220820f0f06020c04f89889013271404487e7873a0ec43ddcfd91f361cc23dbc7c70fa21cc2044c737104620b42ec8089130600d43db40898e6e208c41685d90112262401787b793fe276c3b3c76713f9022639b88230bba1e0c044842507660f9c00d89fc81131774044841e8ecf0f9c3bb4737938a2ac480e87370f6e27fc54e8767001a26223dbc7bb0fce26443db8bf48fcf1edc2a98003130600bc4c4843908b91eee24e89828f6f000c017820913111ece0068b608ed7006416185568ecf1d9c0014749a03a2ac43a489c48ecf407455889c5005e1d4e4ff874991921cde39889c08497176c45f824a8e6717742ed85d91401155e2ed85d90aae09a21a1c36706851c96009809a85d70bac178812c8d3717b434d864b0e33129c80546f98e061882044c0890f051b8e1f68b848d970c540e482628c6f1764162801d050e176c31b8bdf04d11b1e5ff8421086a0b7235cc2a912cd1ad622b82dc8c3f0aa430f46b3878e00b2119c03f046641ea354c2f717c10da615483688d3315bc34bc33b0f8d1a4e55888e686d32d444a0409386d2024a1bac51f06e91a0629582dc8c4309d42b7450d8d2a1a6c2868abe8b531b5456c86a88aaf21bc136435787d20704430835688f311e43d980170b5112ce2b58bc70aad0fd637085e90be612cc314848707e9186e019842908790ebe1f283af15420f0a2b7c1c502f50d3e2b7834e847b004c11e45a98b7a1d4a0e9c1d3008d166e25e86988b3305cc37c45118a221daa2b9c033101915c631787248ab717b434b4205807208120f9c66903e5155e00e86b8852f004414b4555801a1b2a29ec65d0d8d14ee2f787e68a0f17dc4c7447188e22c5a13dc59904f513e62f48a1c89ef0bac3b344c78cce20fa241c56d102511e6285857287e715bc43d43a18b52294a1cac65f142d0a5e27f829686931b8432e85e90d260d2450e43839772225a1bbc471001509061208afd04490dce1b9836d01d10dd61d08496851b12b414643718e6a1a521a2ca3910210ce61ba83670e3d0bd62ce8369023a056212fc1fd04c50976391859b0e3d093e23c8813072a2222124c53d2071045e12f89bd06ca0b42052c5570149011e44780470cbe17b439a869305ea045a121c2490cb5045e1a281fd04c60c6c38f811703d908ee1d3907c822f0dd402c40db8d9e156a023c65f0bda1cd434981690c8a120c11d83a9075609741b885a906ee011c391873705ba1b8c3dd404784ba05a411d83a907560dc41bb85a90bda1cd432283830cbe1a4c24183a70a0e002444782f50ce21bcc19e871904c6195c1268243049e0fcc52980970dc6056416e80fd022e155402384c7120623f447a890511f2123c27b833901b5131e27c8935122a008c47640479232251c474804711fd0dc639a865f0e3e22242b6859d023a152a12ec65f0bda1cd434981690c8a120c11d83a70756141c00485e1111e120c39a865f01e2097438f84c703f1097617a83710d6a186c12e874e8a0f141c29888890d661eda298c56d0b2e0b721f9c51107e508ee2f687350c8a197c34985310c224122023c047047514c60b485ed0e6a1914297c48315e109762f687350cbe16f412e859b0e3e07e40fe8645098f195c578425d85ea))) (q (q (ReplayFast.packedGroup 6 0xc36256866d064209ac553826f1ae22fcc21489df11350a361568117053a0a341868307037e06743e887cb20463f641fc8964861b0a74183801b037e2b9c0ce81ef0f961f3c42088a10b5227a47314307853a19b4190826b059709bc39d428d9d0a12b414686f712ad0ab671a8e3f08de0e9c58285f11c8507961068021053a07947228e571cfe3a1c33581bf025606743e890230f92219c40e8e7083cb08340108e75055a045c0f28e4f1caa394436a82cb080e39220f2c021041a39d415681170a1a0794183830d1cf90c1e086830683cb00841068e75055a045c28680210bb60792286c12b1cfa0a34186c9511231045e32f87350bda14345b98116855b0a7471a8e3d1c7e19ac1858e370d8a38e44f38d6f085200cc0b5420d80420c341568e75041a13dc74842ad9c8208342b5829d051a394c2f382ad09922cea2b5ce53074e390410685e7207a3a2c256801b1cc228f42c244f7895a104a186c56b061a181c727430d8042251c303820d1cfa2524146c66d03cb0c840f2826a841b179c303865f008e1cd40e9836516e60b4418682630cae214c32184f7041a1dc431340219cea23bc1468e711c8a395c3198e87004216ac73f40218042399433583ab07ca2c142f28e910eaf1d9c13a87c70efd18ce2b585ab8826129c25680471d21104e2d5846905b2104c172456b8c0e39fa146c8ef051a394a203c2750f510a3673a86330ad611bc012840709921d5c4938e5f051a398a3abc0470eae129c5448e5e880f12347358e5b037e0da4737865f160a011c0e982fd080d11be71f8e39099211ba2b5c63312a6179c012856b055a25ae2648e61124f0aa459d42ad9cde396c25682ac8ad7123432f8973008e074c17e84070eae3982203c4a70012123473a8e5b05522bec5a687f30ad61f244938407076d254e71c80251c6e1d5c48f8e428eaf123432f804703a6129c17e87568c67253473a89530c66009418389199cd239e473e8e5d037e0f9413a8918860f04ac4b58307037e0f943b387d110fe2a945318e62860f3a1472f82a904ea279c18380331af125ae7358e6f129e396a4b2ce6b1cde396c13a877e92c71d9c3e34633960a011c1d584a71cd239e431981bf04de1a8c0cc82a91cb9254e71e8e3f07562c147218021072e38da4a6c6071cf5161e13a82a90b0d251e3038e3c91df0e9c4a388ef12a6391472b8e87004a39944a6895f837e256e00d87be92a70e9c4a98e511c6a00947248959160a39524acc4ad04ea2fcc408889a92a7254c0128959037e0e9c582895b055225763b082751d15256e73185f1895a17c24acc3a7160a3a144ab84ad10221fca4abce5f0b0a3a124a9c3a71c7e009471b8397160a390a477c8ef11da39fa4a6cb051d21252e0df89b291df0e9c4a588ef1c9d252e1d38b051296253401289518d1223b472e494f855209d40df8760929b0e9c4778e7c92970e9c71e88ef8cd623ba4a3ce8d128e252c7208e53074e41242f38e8b095a2534156c2a904ea161444687ed0e4e0ab24a6c66d1cc11bde3f986f70695252e4a5839f1cfd252e4a383a7073e41247278e3d1cfa19b44a4c6891cb9251e1d38972928b06f44d94943894e011a49fc1e10d5224ee0748b7901dd111607781b7088923ce1b0835d0b9a2ac442084a711e605ea058c5fb016124e61d38b1e8f7f12b413a89d70f7d24de4eb83528c131104304493586a6408c498c4c911451fc626483e916be1fc23a4c1d9062a1d22496d02f162924a63c48bbf14c50dde0088376924b0e9c7f345158bf213ac00d82af123a1454366492385522d62490c2a914ce28a248fc3e70665246e1f383b49233298c5fd817a814f0044053468985521a2240cc2d711451f362f486610f991ec6330801b10321ec240ec4e30036207248ac01b07563f9a3a5c5e9009913d6253851712250cf61d4806083f317cc30385e7165e199439a86e109ea074c4cf86290cae07e419e82f10d921d2c131446f87ca11bc4988a970c5e129c72180471c8d0ebe1ff85ed1c86391c31783af1c7a03842b243af8c5e1bac1a987c9065a3e842ed83af080a18bc231440d881a0d4a44cc89901911a8e0ce83e50d45244e271849e921f0f941f1490d9c4a3da42238f54921718bc28f83d0920f406c0ce49059bb2111c73b4903894e11222b5cab50ad6411407849019fb2407439848ff80362c5a35ac91704c5192e32586b50c9123f61c9822491f7144c11cc23901d5134e33384d30a6e128a35ac5e7166d113e22786b491f3191c321834d021523d633784b291df04342f248ed821a04aa1eac5bd07a923ae00d83d68d23004c34847c58bbe128423cc50b08f110fe00b83d6885b19bc4014309890a1f12175c66f10060bac1848315085a10fa474c00d1621239e2fa897291bf107c24c842091bb235446bc5d3083d235621a84310a62175a469c41f08421134340456d8cd614b44d044df8bce17d432a895287372ef42b687bc84af19ac16e839b09be095a468c98709c6177c844477385c22d4c3b944b38bfa12842598256919b150c2ea413b8276184a1fec26d067a09a21eac5bb0b2e0ff41ea46818a6e1a02465c43508620b72463c18f076522fe0de817a8af70f6484484e90af51b1608684e30fc604ac279862c871f0e3c36247478bb62d7202cc21b044601643a381ea917700d46ae488f894e) (ReplayFast.packedGroup 6 0x10de4798e5487ab177c1a9863b20460e8e25383a2877f00842fb8e531cea00841ea8e41077e17cc74685f507f239b44b58e7a884706f455243f98bbe20121eac0210bee394c72083d507f10ff62ef84b087ab00842fb8e5300420f542f98e8c87ab39041858e6107a21a2474543d18976011a1d2d0230e590b5e16b872c8703195410a4287850e24fa10bc6ed1376085a12dc25b0a4909b626480c8822f108c44f4021822e008473a828d04da00dc6ea42c5800620b41ce8fb507ca01c4231426d94ee118a117c669058a09b41fe8a8d0d95045e0108117045e0b6c4618e751baa243c741435184de0b9a199c037088e0f4a08bc117045e39d4010833306a23a54317851f051a39d46ec8905006e0f4a1a8c3751d1d0cce0108e751d1a13242258381051a374c1f2832b06660d421c0c7fb1ba90d4625380471bad08be720822f1cd90ab621483d084ab09d419d8816845f045c1a880211cea0954509801d074e0ab42b88429045d09565098a7704aa376a1adc64f0c122aea156c03700660ab21a8c117004221141a88ab71cc10d46010820b1d150c1e21481ef068d0b1e41189d2822f008473a8117058e38f41a88e79060e39a41f283e311863742183c2c70042045c73a835b1cba0c1c71e435b874e19a431b85e486a30b6c73a8e8111863744186c0370e6d0c1e00e83a7163e284c73e8dd104ea1bf440b42db8cca41240048917151a116c131828911050b2e0068196858f045c2728020830f09d434c4117822e39ea0aec35f06c23f24558880a822f39d4010815d030e045c53b8e751d060d4c81183ab00320a3473683e50a52181421482ad8f063562146c01904420b2419f83a4822f39d40c38a7700423904509811684ab00dc4fc418782ba008473a83ab160a0c2c33585e511da390400c88c9030e39b41f283e31ba9061e7428e5f1ba609d437e838082bb39ec156894d1c8200840ae8e751d2a18bc1d590490cc219bc7328e9104ea008473a835306c22ac40bd81b708ea1bf46ec415d875639d482486610cde0b1c3178e6d06a6202441a8ab10fea398464b8c9b1d1609d40ae8255051a0bf41108aa71baa061c6bd42c79cea399c53b8e9304ea0d741af8fd91f92006440542ad9cf600844a68e7514ee00741d38e750fc61aac22083df0ae608be3c18d7a822f138c3f186ab043a1da41ef811683e71bf41a94119960e2bb2010c0211ca50416430832c8043008416382db060e04641178e75061a0ab416583510c5e0d741b081051f6a301c0f986ea86a306fc7338e931ce612b413a835115e90ab615683d4845f008432e82db058e04641838e7506b610dc317851f06ba0d7c7ec900108de06fc3bf81791576130c19881bf0c5e0d4c41a8419065a3e6c32e867101ae26cc114829d03ee1b443ee87410ff208bc380446f8c5e147c1a9883508320d7c33884131cbe35e4253808908de2a9a156c62f065a0d4c7cd88350c5e147c20c88d90d8211ec3eb82af053a06741568f98886f197473a8e89037e10dc73983e50bda23cc34988aa886f197436083df0bda29dc479435b891a39d472380e10bda38dc317843706be0d4c25388351422106417e8aa71add04660108669060e0b6c1638e7506b60f54317851f0b22046417e87410e010c362468e751c8e03841868e4286b7216c0104307858e0b6c0108e751c820d6c1ea83071ce90d6e747862f06a60d6c80388b10aee2aec25384c314fe14f439387410e1106b613a84ad03590f5627b8e92875f25c450842db858e008473a860705b638f47408e790c5e0ebc1508e68875f39e41d38b1f075e39f472e835d04ea3f643bf43af9cf20e9c2f8902685b70b1c0108e750756199c60185e507aa0ebc16d85ab0c5e18b22d5ce931cce39cc2d58e888c5b04141a987d30ecd0b6e73a82db0c5e18b216dce731d12194416d462d8cce12c21d7ce39075e38fa303ce7b00870eac02143d589c2199c621862d07aa12822f8c65106c10f561ea8abc879f12ec58c435187ca0d4420183ce8b533a2c73086531cd90d4631d8104859713dc74242c7858e39d420984a7095a011c74542c7804239d44a685a91c7a39e41658e6904fb0f9434988f1105a208c1a583c103e710145c5411982320b1c13e81f285970e9c73c81bf0cca300c2f28e7d0596397413a8761053a0d42165ce79004a0c8414e82cb20d916a6010894d1c8216a409583ab18063a0c5138e8b1cda39842d5c3e50ead0416082896485b720fc16d45a98042199440e456b87ce258c45f41a984ea0d842b08ab1035114361d58ba689972094480882c89630d8455881bd10262512252c3ab094911be17e8a1086eb18bc1ba44438cc61fda203c429006621f21fcce75077f29dc358437589920dd2186c62f0ac90a861f286dd0a5108c61b08ab10efe09d427183bd1d2100860108e52830f10a40c3415d854e0a8413a862f06ba3f640be817b04620d4c3e4815d2046228c48d872d09961a9425884430e5219ea156c1bf041e2b846bc402180420ab2183c809203a2ac439842ad9cea29dc3588e40851b095456e817c841b111c1df41e584de065a097c8611cbe04bc72d41178b9a129c4894021841a008414e81e5051a391472b8e87037e045c74884ad0d4639c4183895f1cc90a360f2820d004239d41568117051a395472884ad061a39244ac832b1c95)) (q (ReplayFast.packedGroup 6 0x19b4190826b153e1c8c137886f1e8d05ae01c803513e101be1d38db311ce36da020c07d0c760104037838f1d9e151c71e8d85006205ac0378041095e37946c2838f1d9e151c71e8031177a109421e44af808201bc6c2838f1d9e151c71e8031073a1e2c371416b82d63ae21c7c06f0082151c71e86c51b0a00c41d484e50b663b52087c1bd145101be2a3804100de01f473d40418c76151c0878e410a8e010214ccab111ed01063288041021e1ae41c7869f0dd21904735869311e224240df88810b5a1e3c3e984a9005a0a64307438f821e010435c84af00822ef4218838e895f19047358e71055212ba35cc3a90d9619044848e6f00c2193c73840418ca20102320c8451cb501063208547021e35ec73683a90d7206f44848dd70f6e239c3c787c90696374c57183ed008200aa35cc3a9005e242403b8e8311ce3a2a320c10f0d72151e2a389f7064a2a0c0938641029e1c7235cc8451cc118960178002821f18ec087453d85521892087c53d00de362408780130d8a00c4603834b119e259c261829d01e203bc0aa80f70ae7245c131855d15d914f608786c500de14f43748d810b2a16b45b284a7008e3afa29ec06f0ae6276c5de86cb084a1ae46c6853d0da51ae65de84250d9601bc27280311b0e2b9435c45739b0215cc76046e98bf2276a087c63b00de1b7437486c5180e043c37b8ed902d70f940b58703959618aa37bc3a91dc201845b28ede804718ac01180828dd318ec03786dd0d8a01bc1d486e90016006c75e46e98006139437486651dc11ba63748b650e651b8e0e086e28dd3001c75e85f91dc11b7601880351ab51b4e5a18eba8d3b0f9434e816a85bf401c81184c905bd1b461f387788d9717d44ed46c580de1a8e4228eae8d3b2b2c60c410f89ca092c26482a90d721fd45a69007021d162633682678642162481b81ef041e0d2c3e882668cf700c43f342679f320a74133826f0a49096e1a587f304ea096c40a465990621dea037c65100dd194e4a185ac8ca30f9c3bc87b680f306f439683e700f118464b985df0bb2011c39a84a7097610940b4821503de184458185248c0b09bc302406f8c7601ba285c24103d10e3e4ed85f50bf2177c3de8455177a005c2938b81012e0e84328889114d101be037838f177a0e6c22a85f101fa142c46546518c821c5c0f5450b802e172c2938097122e136407c855d07ae03bc174850b0d090e3e1c7806f0be216a2327c1bd124118ce1d48c02871f01bc422838f07b618cc3f380311abe359c34989090b5a250c6b54633806a1f9a2d4c8cb11bd15a639a869a80df0e3c2d4863b07522c14422806f006218ca037c3a9071e01bc2d48b050c7615a46d784371ead18ee61f843915922a9c57082090e2e192a31bce1107fa3d5a316c70302f901be2d4806f075225cc52f90488ad3000c5b2406f875216a42b485a9075201bc4b9838f0c6600c431646339b5e24246ce46098be63d6a2d4c6090b520e3c4228633006236744848daf008e242431b8dae8c670e3c31d85f300062d94319463b871e21143164637897a129c39f844f01cd18262d486090fcd18ce00180770b5a250c7ab462d8696000c5b285ad094e011c78f86b91ebd182601880351ac1181e1a582e70fa209bc0ce8605853a2c82258c9431eb10fe601a84e4871f0fe403e84b1108a0e3a2d5c1ef0c8d0e3e2fa85f90bb216a41c78bbd1e6218142d5452985a21fa41c88684871f14a407e85ab0c0a115400b85f1086210d448b88cb0a4e025c26c80f90aba0f5c07786e90a160e3c342460587fa10dc6b245f188a609222d5cdbb1efa15ce01884e48a533cbc21b8da0896301f425888451e3112c603e83f90a521dd42d484b11b5514a603e83f90b5636ac2b98529083e1cd40b48215048619645fc45ab87f216a62ec8a5c8ae7109421c8dab0a523d3429ec031087914a601885f31ea613961a586b8897700d416c44b180620cba21bc03100ed0fe61d483f912e601f421b89db1efe388401a85e7164e3cc422dc275065d10de1d489731ea210dc5978b271ea61a2478c44378c02282a1fcc3f9086e276c03e83fd1c4110de03e8f4e87fb00d403b43f980fa3de21eac3d51d1908c6097802108de39041188e7b04fa394c2fd8e8d0992177c2ec81c505561fc43d086d31d1609bc1b8427d9ca617f4736423188de39d4720827d04623984736802108de39042fc8e8d055206fc1b48e8b008e129c4d143dd85fa074a1eac5fb1ca508c61fc8020825f008409785fb1ca612c473a8021025e29dc2fc846f054239b2097ce75004212c453b846f1c8204bc11883d51ce108c6097846f1c8200841ae85df0bb20f541f681c50d5e116a097c12f1c8211bc25880211cea17f472b8a7706ba17f42ef85d907da07143578436825f11bc72084b1077e008473a83fd046204bc74a8e710c5e0a82097c1bf0bbe04bc154894b0c5e39cc1f286a315420f72118c4b108de39041fe8e7514ee08c40df832d1f362a947304231846239921fec4b11cea008453b83fd1c810d5e1ab832c896339d40108e4108de05b42588e6d07aa0b14208840b018512c62fe8e5282db11bc0108e4102da17e451383d10d3a16a20b6c46f1c820c2c258412f837e399472d812f07ca1f0c40d832d076605e4201816c896306fc7308e8d05520f444ae446f877e3a0a22dc8f31cdd) (q (ReplayFast.packedGroup 6 0x65c1e0802b052a110404e855d012d09b6009825d1e2e1324133c4cb114509761d385f511ce1e0c7948d9f09fa165480082c684870b94603846907a62144411849107760ed211fc7b70f92246a11dc7e11ec108ae3f08f42842b0e9c2f3839f174e3d9a024cf4100923d22109c4a70825084607b8262840b1f2480383b7076a124c24a85830ab213c4236822a8377111c01b841300060f8c2258837075a123a037c5f500de06f44ad41b9864a0b845918a8282e31cd432f832505c2097438f874f0cbe1cd419c40e387561514548879f064a038c005401f8082007c03cc23100cf0b84541820f004b07bc4cc401f8082007c0338079004a05c470a866b0d262a2441683a2804b01e400f802502e300e4335812b87ce000c343882301af130c549891a804b06f403c8067003e01040128dff07a2386413a83690ad6143470d407980ce007c02080790cd60eac07e801b130e138c29c84a11f5a08e203cce0900f200946fe407980720cbc13a8078804b06f4012407987a23842012c37b01ae0092033c03500060ec4416878d1f3601e40338035003e04ac0dc83b11f3606f4552834b0f8e06ec310817107a23e320ddc1711f0906e601a83b11f3606f4552834b0f8e3d547ad8621079e3d62095c067006a007c30081b90bea04aa0dcc3b11f3606f455286010c1204ae095832f04ea0222089c2751e8d019e089801f0372019c1fe8f328373019c1cf8f1c80cf00d40334077873e3c5a033c32f04de0dea026d01d0fea187a00fc01f0372388200fc01f008206e402680670072112425380471c0a096c715406780ce0134332803904cd019e02680390a4209b44228e070892129c03380471c61019e01c845a809b013470a807700621a4c1b08c6f18d6173a026c8451bfe06ec70d85f30cca03f40ca85e72092001c004804d02d608245538ae113ce0c6c285829d044a019c49d8657047e03e411d8626809b19942f980fd180e0d2c428889d0fe6187470c81d30e6a01320ddc8450c9e37fa0dcc01f0227127401a83b10f1a20b428487d100f1013617e88a5133d007e020804d147e007c705811300ee387a089c3a7147e239c4228e2308b6380200fc041009a007c08983fd1ef106b603b8f60822706542f38215147e169478c855304b6208c7a88a990e32011a026c113003e03f4020804d154e2b842d282fd041e06b401c80770072380c12d84491286389a0d6ce091c2a37fc37c89b71c321f3c7e481b8809b06542f38213009a382429085a51bfa2a9c17e81ad1c222a640238425094e0b92089c041003e0844121803506c640043d7834b0fe609dc29082050b4a2a9c1fe82fd022604540a180db089221dc2b184ef04f2096c59e8d43068a109c0dd4279935e3cd213bc3a7006a0d2c3f985a5154e0ff417e8f25102a2cf47b58b1f1ed9090e01a834b0fa2090c1b19001073a3ed43f985a504122a9c1fe82fd1e3626bc12c863704de197c2b442438d063d0a108c211032a179c10ac04d0427179c1048aa715c22bf438a82250cae1912108c03506c61ebc1a587f3007616941088521154e0bf4089811502863c742b38259167a112427782730ac6133c42c87b908e508462d28035073a3ed41a587f301fa3c5c0f883df154e096c17e8f47167a07e47a441f18f120ed44a18f46833b108c7c441118cbe074a07fc3a711cd035e14e826f125d01fe57f8b6715c5007e03f801f1b7a01046da816b03e2109406b8449094e12b40238d6a81af04441b19001135e370a00fc07f033a10a4020816b03e2007c06b8e0102d60d2c16c82fb0f8e129c1ef80471c4609d43bf8e1f0d8203fa06bc04102d610a40f8801f0b8e12ec17d87c70fa221fc2538047042a090c16a81bf01ae0fac3bf81790426084413a827704f219dc6798cf1125a182a16ac45b1e5d090e1fe8f7a842b011c1d380410bce2e9c07fc5f505f60f7c35f83d90b3e137c22f401f8cda03fc00f8e1f037e0c841a8826a803f171c3e38f79037e1dfc302801e83e301040b581bb8a420d8c00182fb200220dc1ef8497082a130c22088ea833b01047b1807f008205ac07e834b073a0d8c3f98fb5200208540ce8dff003606ec0dc8e18837716144e985f91c3506e61d3865f03a62c1417e85f9167a386a0cec1b9097610940888f71065e09d47934111874e03f430880470bda067439a84bf02d2190c088854a83730e743c5834b0fe61f4437984a7095a011c6928f291a4e07c47bb8aa5167a118c0dd81b905fe0c0432c41f18cca1b8c0f84215808205ac2c441f1808e26d40268f6a833b0e9c3088b0511122ff439a81690bf208541b5874f022316f4121407f808205ac1c7807f1b563d0421482d9094e011c7a8832f04de09d478c8321164901fe0b58363200201fc6d489af1b5e036e481804680ff05ac1b187af0222000c41b900106961f443e3843d08521d8c17d8415095212ac233840d0b1606f430382e702f2066c19881f100fe0674633835905aa036a03fc111003e0d6416a807f0df604541298cea887b05ac1b19001092a129c25680471e8d0e3e020816b071e36ac7a0842905b2211478c89430eea0cba1c7c51702d60d8c800839d1f6a0d2c44d87f30a42146c28c8d051a060e3c78b84af1e8e12b444285850f1210f41db44af808e2ff425382fd076e0ed42498b3d087b11b42788344871f) (ReplayFast.packedGroup 6 0x5b600d84e3047e177c0cb405f831e0ed2005c2330016017c00f8de900be0c2c02f816d0bf223b20b6c00b00be007c770801f0cd60ffc071816d1d5e0aa44f384e31b12128421484a7097509763178f9080bf017c33783ff0dae19bc271801b130e2d04121c1ad157905ee0198d5a80bf017c091c4e3077901de04485e480bf017c702812300bf017c2fc85f50016090c12e80771bd24074558800b037e05ec13a8aa51c6109767148de71c4e155c2c342438bf2090c12e81f304cf18bc771425d806e118c3178f91129e3e3a121c5f50aae07ca02fc05f0cce2072091ca6d03e502ee395835280ef025c1b0405f80ee002c0ca83ff074e138c00d810d043a1aac3f1876908be2f1448985a71fda03ac17682d1070e0e2c3838b830c86191402f877080ef002c0ca83ff00ee0efc01c80bb14da08fa05dc00b0fc60ffc271821d08be169c00d80eb01e6110435583df0176025c01c823e817700e42a988370d6626fc0de8ee2812f18bc71740698cde1b5a005c06900160ffc2fe80970fc501a66fb80bb024601a401b80031046090c2ec8a151b2e10a457142438cd60e9c56d423f86a61f2435587e307be11041da84f507a5048e01b816908c501a66fb80bb00d2138c3358037047d02ee0058f0a80d3048c27080bb1bf618bc12183bd0cce17e41d380331aba01a42f242438cce138462184a10a2e129c1e980030882208c3d183548177048c05d80370cce138411fc0031046219425041239e2205a405d84e306ba07cc6ee86af024508ee21483468017002c119c0110a75002e300839f001508b610e87d881530bdc054422b8e0a234210ac5db155108162fb82da83f317d431141f1843e21ea0edc4890a4d07262dd8510835b165c36141358cce2082021c5f30085041e33481c8803f05cc00f40c5826a0b7205dc00b07fe138c05d85fd012e0e1205dc00b1e15027601b825a8017027400585f507fe138c00d881d21121afc10e87b10cce11041ef80770ed2117c23789130b4e129c7f680eb01ee1fa405d82d106ca041c77780c51d4a09d478a41698c5e3c4a091c3bd1bf1002e2fa83ff001611bc27190890d7e087422083df0ed2048c48984a7018a38ba091c4e30d7e0f7c8448441043a0ffc3b48913094e03141da88230aa63cf2062c9bf099a20ba005c3ff003a0eac00585f509c6422410e845f0ed2054409080c51225027604e8f0b0bfa0dfa04ec5f50949025e271821d003601e622f85bb123901de353866709c617d410e87e300361da422f891302a23fb407582ed01760b441b2812280cf011c76f404988821baa00fc01f012e0124020809d00f23d84335806700ee19ac7a180171042193c7b6409d82d2038c0b4809700f20124170820f0c6a00cc35e8dba812f06b404e81ad0ada19ac2a082570b7a007c00983ab0082025c4c384e30b92151458983d7094e0f7c4994097803e06b41d5874d012e01240208da9045607e20d6c097037e01e4024801f008206540f88f41047608c40d6803107ca36c40ed83f7045907c600f80790082025c47481f11b6107e621b823080cf07e404e806683f3211403c8f30833b10a45c54197930e128428b84a7073a0f4c7da84410f460f5a03cc1f9012e07e40208079003e012410288e91b7e08140cb81f9006610a402482fb06960b6412d83df0fa2129c3608047033908160248f5483f31bcc0fc820515120f94478869303e212ac81187c906c20f045c58465085e20f4318420583f20ee400f8049032a08143a681db07ee06f41f38910840b010402482051b6507e600f821511d208540fc81bf003e01240ca81db07ee0fb4116c9110e9908560fc8041042a0fb43db87c915d21e2425380471b6d08560f881f98092007c0208f4303f2081602080491a3e348437987b70b02081425384ad008e3daa0fcc8e91b65065e0fc87e10082019c42281f9042a065c11842159512129c25680471e5107e6422806700920104792807980f2065e29080390486065c064406780ce07e410a822d012f01043f08096845b01244228f32842b007c422804111d2367a0fcc049108a3ccc0f8c0410fc219ec1184067908a3c72024c0670091074e7d580c52121035e208840b125501b61d58faa809301b4024809d8cd601de3db82670f92035a037d0230f92035c451406d803e01240378041046202740368d1b1a2e06f41f387b704ce408c3c787c906961604396802d0056246c1d9846b0b1613ec2af823320f608b44cc4049808208c404e8077008201bc1188049073e0e9c4738f65037a0da410a40498f6e01242c08da88093295c024407780de010442280771e45065e01c8c07104620dc41685210afa2a1c038406f80de05a60208097813a08c2037c06f012e0104118801f0fce00c40b481d3107200c40e981970fde1eec3f6419784b209bc0cb41d39b6e09d43014197837a0f9c16587b682d3123432f83dd091a011c0cb84a704de096444387f303de1f248058168832f17a432f873503a61a5418d86e70ae5044e13a862c80df025c0208231003e19ec0378da90f6e1f240f889e715c20f7c154820f1e92012c0fc811280df23a4300806f1b51025e0208231003e025c04ec0390fcd025e009884504ba3c5c04b8f29095a08fa04bc01304ba3c5c32f85e904da3cac2f980070fce00c46cf85b7037a0f9c3db90230f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x3b841f286d50a82085c1fb867283832b2421c8ae1187e0824070c3f30c95030625b84d28093094c02481c11d6e3aa40608ec5091a0f9438d8ecb108a03842b2885b1d9103060608ec483833b641638253117238e40e083530ffa16041078ae11b010b1e129804905b60b1c75342db81823aec30a8edd0dae198c48f8eda8183060c107879a80d32aac348404984a6030416d804900d23aa2024c0c104a60b6c2a180bf1d4e3ab4024903885b73ae47558ecf07d2070430a8ed50dae1fac3318ed281833b1c75e825301823b3c1f28e3d053e36143bc87d10d6e26da060c25301820b1e45c8eac853f00c434e40c1818209f60d0852b0a6e09e4337854084f3113c465841e8183030476c83571dc108a61f3822884a7094c74d425d919a1b7c27942539d32224c114c77906a5077e8278b0a82bb057400e801713f200dc13c8df482bb05744fc8033074e1e0c6cb415d93f200cc01b8077074e1e0c2fc815d065a0d74139878d10c23f647da81231186359a0cfc5f90d8213ac167861880ef006c03b801f021a0e9c1dc864f033e1e0c6e4803304ba118a0cfc413095206f4317851f06ba25141a9835f0ffa1e2c7ec82a5053e401c45988bf12c22aec139825304521c04385858d099e21643d586cf01ea058c01340778036067c03b827d02d217d408683ff04a20e9c1a98579200e0efc37e8783058e101c0ef8d9a858f288c6fd81351ab909f60cf8077021a03fc11fc413095a3c3a0efc1df157508f601b889907a5067e03b85f5021a0ffc11e819f0c5e0a344578097047e0efc1e482578432087c535837d04c508fe2a98a811046130c0c083df1732371a0cfc10d018a00742fa83ff0af20d4c1df86fd115e067c11f80331ad108fe1a9900706b608fa11ec10d018a0ffc07f88af04ae08f41df8a83060e370a12bc7fb1c5508f607f85531502208c261818107be2e646e1419f88ea088411e407780ee006c08683a71e1607141f68f11033e24a43c18df71e1e365c01984290ae21df478981ef14e62c1203bc10d018a284c12b862f0bfa0e9c03b819f1c5e082c715407780ee155c32f8f82833f00dc0cf4257803a0ffc1d383530f92401c37e80790986125c55d8783047e00cc2048ae31acd08fe1a9801d0bfa21f42148d6b041635b20cfc33b0d32000c1ce87c710fe09cc411878b024707141f6889f15c600ac306819f0fb611da086c1230016043400f80530d61043600583a7047e00dc01989e5021a1e0c6ca410d80160e9c5098783021908fe005823f1e0d01fe214807e848700cc4fc423d829a08f211fc01d0bfa002c1d382551efe2c14029846284571fcc4ee8524843b09f401041df89860b620eec55d03d905b60198134827318bc09ac51f08520b1c51781de8247002c768410d806e00cc6b240c58bfa2ada05ac263043e0b2204dc353085221f2029c62f1f01002e005801709c6014c5a0809b08aa2ef423c83d68137138c0298b410016005c1d3830100a6138c5a081dd021a002c00b824280a7138c005801700a6115433a8bbd0f8a0f5a029c053013602d473a405389c6002c35680530bfa0e140c0821d08b2144c06240b58016005c492809b016a3c9c0058017026a026c0868f730c9e0b5411f8ecc816b026c05a82571dd502d6091809b021a095c78282cb1d3608ac780409b821a002c00b84e307fe026c0ee8b410486138c04d8b410016005c1d3830081370b6c0ca83ff021a002c00b83a700a6026c53680b5025e2dec17f8d72816b026c0868a6d0271026e005801707fe0b6c0ca8053074e026c7f3812e8137002c00b8039026a043404d825d02d9026e04d892305b5026e01c800b002e04d4086812305b605b41ff825d0c5e0b543448f8e80a7002c00b813509c60e9c0a68fab0d5a291c17682d107160db41b2809b0f02014c22880b485b70ffc08684e30016005c1d382db03ba2d040d68abd060305344d542db922a095c086800b002e04d41ff84e305960b6a17fc03302d90b6e0b68039025e0b663568a4705da2e7c16842579426002a086c00b002e0e9c7f3810d04ae007c0058017108a138c33584a1094e12cc1cf813505b23b6476f83971dc10b667598ead1d620ca45ec4257874e002c00b8fe7021a002c271866b09660e7c25084a7002e04d47508f111e1e21c4785410d8016005c271866b0942265c296810d096a095c2e483d7090e120453c4139807205b2092c13902490b561338ec6859705a477f42c7885225b420c427b83d207ac1b388fd0c25002e119800a80f300742fe8079070908ae1828560837f11341f78b30817f150c0d0400b845619bc00586d7017d002e0058ec70456138c47a800b0cde1a9c70b8eff1ed206fc36b8bcd025e3fb401a838c84f307141f6872106b908ae13c8879001609ec79340bf90f208ac2ef85d50a6e001405f427990f200142638279058e177c46685d50a6e02fe27180be858f21e400284c7045609e60058f7309c609e42ef85f50bfa12847b48eff094e0aa44d140bf817e128213cc4e3074e08743f1845f0ed209e213dc07d000a138c11585df119a175425085370472143c469868104f612041eb422b800a138c10e86ab0fc6114c115854311f61a0205fc0bf047109e648985a7135509de462836084db07141f6872081b3150c06c4079980a01e211fc3051fe1065e1d385f52091) (ReplayFast.packedGroup 6 0xe241c581e10aa105be0938af30241059e2ef86d682cb0c7c40185df13b5052e00e85fd070609345c14145919a0a32098c10d1d85041e00b84550f7a06b40a240df829a03c205bc01d0bfa1aa426c82b901dd028610784410509024e2fa893680d301a44aa4049807a2114026803d0cde1b5c05b8de90092099c1ff8092809302dc763804d007a0bac21681a10cde1b5c5e580a107720944024853707561504043868107e6232c1c090488143028401e40b7816e0b5402680df0079030e1c48198816f00f413e804c8143052c05081f0807b3abc026806d01c6390401e8ec7007202dc6f48553105a030c021863f1dc2139475040c3807a3b1c4038ed8816f3abc026806d01c6390401e8ec7007219ac05b8ea1180e139441688231dc2010c2688ed8816f013403680e31c8200f476380390ff60b1476c406d818602dc750803d1d8e01b40198d8903a60132036c03d05aa3b1c75782a11db20134021806c816f02dc061cde9007a0b540f98ec6816f00f476387b5006600f419640939c8202dc2a7406d89ca3b8201ec04d00fa3abc02680c31d4200f46f4806d1c8209ec1fc8ee1008608240838ed880db013402ac2a30d1a16fa01ec0c31d4200f4720804d00da004c02a8ee1012600c415a4093809a2c642538c071046010c5ad8ed880ab3abc7208ee3060a0aa42728fe513d200c41078d8903da0cfc02a8093064d00f601e804c81873abc77181311bd2030c72083050aa6142441687f3169a0a746f48e41006a0d8c3d783b10f1a0ee400c87451b1205940da893b01e60f9c04f802882cb006402685d50bee145c76c811507ca210c1e140c3809a0a8c2df8a6b08821094061835b1db104c6026828d119a015c0e08221029203c419f8155064d03c60c481a3012b11fc2934061806e05ea02bc3ab0cc22c342ea852b0a6e0bfc13c404d809a211402680571d8e3b4477182d50a3e025477086690dae39042a78de90b22159418a874903323b7a026c04d1da2015c763805b80ce104a026c04d1dc23b4475780571d8e3b8c28f805b1d420b542b28edf0cba17b41508ed90be60184370811901e23904535835104be37a436684c302c903c628f830500720cc202dc0571d8e0134770805b118637a422380370c560f941028ed880b73b4402b8ec71dc6147c16a804d1dc2230c1998de8809b3abc0788ea1012a3b4426480571d8e2a0472082e1009a13941078851081e016a078c0951da2132402b8ec7089637a43fd8ed900ce0caa04aced100ae3b1c1ba8ee280af0ee41ff805704a202540b38ee0812b3b4402b88451dc613242c98edf0cc61b5c720809517ad015e0b78ee100ae01042a38ea11c82230c6f48035003204c405882cf127606dc07983e70d65015e75782611c82015c6f4855304a620b4220872c80af39047688eaf048a3a847718013058e015c0c28441098603c414e83a512cd09861228ea102de3b8476883a904c237a41208d89005e301c34e8b6505063b62129c16f1dc23b441d4841f2072109428b8b6f1dbe018476c83e505f600bc12942619d5e0914750816f1dc20d5c22b814d16a614cc13c825f09b6291a122c01902de3b844618de91da22c5c1228edf16ca0d64001424582de3b84117c5fb0c6505be768822f0a8e39040b78de9093a092a0b7ceaf1da2269c0b78ea0845f08bc2208eaf1da2269c75084c9077200641228b171bd209841acc02f056b00346c4422f9da2132481c851706b106661cc82b50331059e117816700910d960988287043202d21adca8d0169056e1a984ad02b61592164c6dd0e1e35ba120c20908722b84120885c84af095c1be85f7059214142e84359892e02564248fa11261015e1d48fab0026107c02b809486af0ea47d5841f0d22015e24280570a4d0b3648b801305c20534377855c84bf0a7415e82cd04be27a21aac4c311450d46535835103da21cc18c82bd04c50d46111855d057a291c1a2c5a10d910bde2ca824a830b148c07e818518760a74220888b01e10b1e0ab8091028a40e20b7c1490772091418d854709920bf4110833f1186005446787f5169a096414e826f00ea141417b80ef02de055c2d18503048f170c342424584420cfc0f48149048a2e7c15c832704c6053412381a2848b0a342fb8221067e07a40a488c3058e01d41938245071207820e3c31f029a060c5a981c70ab9069e0a48221051a1d240a582f1034d0ce606a82c30dae060c5fa80191152177c00043358cc61b5a05ac37d0bee02d2198cc0706c621441d742878bf60b3c09880b100320a1a197c3870726089419f4285805e0a12163c33508ae0b1a196c2d508c5037e3378328810f21541de80df010d0ca61f38301865a3e841e18aa100bd0bfe25a83e083a70eac3a6403d8756150c0e99091007a127c09b85d68507018476f4067894e12b4033419985060662176c019059e111405842db895a017a163c013029a296c523429b8d422304179829a853f0a744214285813e20ac1d84249889e0922129cac91b1101260248ebc817f0c7c5534049817e0124754884505a907060e08aa6842f19bc14284b705021a1205fcea11d5e3b6405f86630bda1b5c4008e41020f0a7c6c440bf80823b6476f80bf020e18547718ed11c820f943ce41079dc21c4476840bf885a02fc10b8e41020e1d246f480350d39085e76f82eb0cde)) (q (ReplayFast.packedGroup 6 0xfec2e98a6b07e2072413181d10c5101e6017807881b7002c06d807f01a636f203fc5fd003a01fa06dc01d17920f2410785fd003a0fec22082851212370c068c5fd003a0fec22983c90432087c06840d3900217b40e040d181a202dc0ac40d18bfa18cc00e83fb08a611341e48219043e08b443584d91636098c16e88cb097e156a05bca6b0ba602dc13140c98286050451240a18c5e057203fc3c901420fea03cc09f079901360628e2a8003000478e80011c0a002c7988079040a01e407f8129003a01fc73082e115060c9410f821906fa0f6c05a87730dda01341a683a102a20b7438f85db03f101fe01a801d074e034c00184c3106e208c1c2818108820f7c3c1807f0a42055c20a407f8f123ca203cc129003a002c1d3807902623cbc791807f0f06368203cc20b0252032403c84c301a6398435e8a8d14de06640ff80d081a700d4001885110ee124c2568f2881a301e427384d702960e9c5d98665122e0a243b281b70c2e05e47cb81ef03d61c4c3248c1316d62cc2064c1290192398403c80d305721d940db80d11d5a3ac45228eb281a70b8410c821f0ee60784072876481a30b8410f801d150607bc10c83a70f0629bc535826305721d940db869702f1032601a80791e4e130c34540b18062096a000c0011d7a37a4005812902620e9c00e81290f06032454181ef016208ec6c440b19b0600bc0018851104602c2064ce410aa6214441180b100ce1122058c01d0bfa274c1058ec880a300bc4d2403b8bee1f32000c03b0192000402883a7003a1e0c2fe80d3018a00740808077041636da028c3a7003a1e0c08681291b6100067a780010752151c48480511ac235d46d785530ca5000600c80b10b6e1e0c2f085e301a2000411880db1c123d1c2a980350696208c3e387f310161cd4104826f0d35036e00080db1eb1000600c87830bc216dc00682e1150604cc10f82190002084406540db81b608c2068c01904ea12b44258851113a125453085170e4e1c8c192823106ca148408940b19b52358437e87c709ee36bc06d8231150607bc0b880b102f1032601d80c901a20512069c5f10792151c55c821f0432034a068c0d1025317c41e4854715720f2410c821f0bfa034e43586b481a3034470980c504163862068c02f02f60ec43c68aff04160f2410c8f6b122e02d2014c4a701a6034409480f3009e0eb4014417b803a17f412a414582f617642fb81451c163824484818f1c210516017818704b606140a2818f951a011c25384bd097e039c1278bf914f1061e0178f43078e2bfa0bdc17b1c16382448483a9160a38420bdc02f02f6096c1d48b05028b00bc1d8878d15fe05147ab4185805e3d4456283b11e9a1e3457f417b805e0ec43c68aff1e86051648b835a82273d2413a84ad1096214444e8885127a298433e8a0f0e4e1a9444640c981921a3c03b41018202067a064c03b019217dc08940c987fe03241188a83060e383a064c429006600647a7852104aa12c4172403b819200ec00583ab00fa01446d440df81c601f4118403b819200ec00580e300fa08c40b580df0bee3d0c1e881871e8d037e03e866b0032002c1d587f704aa3d1a064c0c901be17dc00581139c1e01fc7aa40df803219ac00583ab0fee383c00586fd0f8e1fcc4238f5881930eac00c8783001636b203ac3ab0f0500f600a800b00ea3c7401e8075028a037c11081e903de1fec57080c90f8e227c79940c98f9205ea03ac0df0226005411081e903de07b417e800b1d7a01d40644113828a037c01e83ff002a038c097822103da0bf40f481ef022600e4570807504a6370a0bdcf33033a368a0abc4291b4501b60368ebc828b05147938015028a037c335815701c608840f68ae100ea04bc0f482fd03de002c0898db71e8e00c40954157802a05140058148828b005403e814502f5052601e8eb6824b063c57140159426005208bc1ff113d013629a83130249005600a804d0346088481b80751e6208840f481ef02920bf40898f7e802b00541108ae1034640dc0f481ef02920bf417088c300ea055c02481170462061479f8f2b1b4a148445a418582263e320abcf211d82044c7af4117844240dc03a81e903de052417e88c30ff6012408b824d1e6d045e089824d1f1100560d18015044240dc0f481ef02920bf403a8ebd1e3a03260898f5880eb08840a4831b0ae6061414685df119203c200ac1a309920054110903700ea0b841188149063615cc0c2828d0bbe230c46480f104be148401c80c880eb08840248149063615cc0c2828d0bbe07a40f782fd11921fec03a80f1852a0dc203ac113022e3e0a00ac2210346132402481e903de092400a81170ff6088481b84c90b263cd200ac1a304921fec0a48221099201240f481ef05fa0b84089826104fa0cac25381a30292088418d857315c20b8419f88c3002a03dc07882b901de055c03a84ed05e2091a13ec22115c21fec17b8dc084c3045c742425f9e56247c79440b1836e02c2129c429066d092602384bd097e092413c424d8532227a01fc8f7007e1e440154245806206b61f38703066d068e0d380de8313062410e40df81be05ea0c4ce7500420dd41ea40df831200543c180de80a7014c7b1413182623aaa026c04d1d7106666bf8ea90c363ab20c4c5e10519061617c82ef00e905ee110801503da0a3419f85f7064e) (q (ReplayFast.packedGroup 6 0x1522004c66104ba0acc338803b00463da2003c0070c720002003c00100da0084003802d1ec6002449a8f7307ce0d4c811878f009f0f0c26182ec8013014c2f68a6b151a013c2fd865d14fa0a2400481b5043e098c37283450d99013e7b98075005e013a03ac4c907ce1a1a016c02104ae0004010806d035a00bc1dc8075005a1d146de40758e8a36fa016c02f00ea07bc3ca81eb05a600b403f85fb0cba1b9415d407f81a63712016c1ef03d60bf41f481c505be092c26482ab0fe621fc3c887a102c21d6c36c8b4d0c1a00b413982a701ea08d40634023805e07141f48075078207bc41288290f2a07ac3c58fd910823f2416982fd005600b42b7860d0c1e2d340b180a30a0209cc3ae81f70fba418c8339073054e1b6a003c00100da00842a3800700fe17a454182e103de083c01140078a8e001c03fca8303de01d47b4820502e101d624d889f038a0fa403987e4800f151c1a587c70cbe0ee454182e103de083c292817904de06dc01185f7000e166c1fa817080470d2c3e381790772008c08b890c80470ec43cc802280db01fc0368075004238ac70b81a90c5e38bc07e80de80ff01fc04e807f004201b407e80df0dfa3e3c317835280ff01fc12d802f004201b403a80e3009f013c6da407f80ea3dc2036c06d1c420004036807f1c5501b60008075011a027401b806c811b3dc47b1807f832a01fa03ac021000201d42a1807d077210845358b39151a29ac2a18bff2072233436f801906b62bc442f84610c8a1ffc0f1812680eb01d471589f516ca388203ac00100ea07040ca807f04b600bc6de407f87ce09d415f8029095a247c52481c51046207c26287f510c620540af894080eb00040e08dc3005e06b2038c62516c9013679889311e75009e57f863d113d0086013804d000200846e783b900e200bc3a28d7280e3013400081ad004101360138e05004e000402680350bba3c9a035c3e7105a208c3bb404d800200d40d64029895a246a013c0190002009c01081ad1baa00bc5e48d7a8043065411880211cea04bc1ea8e7b1baa0ac474740278052009c0b58075000200a40138035007205ac51f804f07ce16dc1b28e1b0992247c20089431c31009e00080290772009a014c00100d601340388305069612741b187f3105a214441b87af102a00a47b881011ec60d541de406b80d6013400080719c2e0f9c19b87a5080618aa035c04d000201ac2ee8f7480d7000424e8823106e20b412d806b07a208347b8406b84b601b424e8823105a01ac7b18d311a6a111c1f38337123605dc0388427014a0f4a035c49d0376208c416891b1262129c7b9806b050d01b62ee8f7080c31984095404d835a0002014c447137d009e3a28a1e803b37440188d648003009c00e800100d90076013800b00523aac0008eb5009a3aa428f862f1bbe00742fe823c809b009c0148ddf003a2f2403f8d7e80530004027804d004e000400e85fd0052043403082670a3e08f409a8d5a8053009c0148ec70792086410f85fd003a02dc1fd4029809a002c013801d059202340988de31c82154c1a58028811b37a403f8d88809b009c0008ee2804f01340138f1c81131ebc7e480a080d70d241b24027809a383c013830d0169009e02680271e89013e0068a8d04122a9c3d9813b00d500a61b788510fe61eb40804027809a1d140268dad004e0134044802900763d3a014c02f04b63d62013c089005e17dc04f800307620e74046878d0f2609bc2d68029000a009c0db817503620d1c107842515860a12013c4a7005e0e743c983b10f1a027c03c8027075a03cc4f9804e816b01340008f5c811b0d2c1154089809a36b406d8f54809b0134702804d0112002c7984089811a022400e83a70f060134537801d0bfa3c9c09c8da2811b023400e85fd07920fec0458968811b013403f8da28113013400e83a70002022404687831b4d02367968037085200742fe8a6d0795022600e85fd07920fec1078441050a2f246d3404d8002022402680b5011a00742fe83a71c2e18bc0b687831ad102d604680c50bfa0e9c70e8e33180601da046c00b021a384a026c01d0bfa002c710804d07920fec10c8453011a17a405a40a1a0020402046c00b1c4203440264089803a17f4000808d011203940868077006e13dc19d80030f8e1fcc4ec880b094e09bc27c80a11f1d03960058f631eea00741d387831b6a031400e85fd032a00bc19d800306c61f1c3f9885113b21ebc40584a704e23dc41ed8101031203942208b31070a0f7c1f784c309d20bec24b82dd084a145c09b87390afd0406182852317ae04045a640a18a3e18bc11e4089811a002c044810d1ec502260468001018a0224050801d074e3da41f681c50f0601e46da4089803a17f41d388af022601dc01b86fd00060e743e387f310fe208c3c5880b04e6048c04481de82273dbc6dc80db87da071403c40a1832a0282046c01d0bfa002c04683c907f6083c2208285179236f2046c0db00020232072c0fd005e0e743c5809f003a0a14040820f027e225c8208507036e073c14e816f004e2d3428b81470acd0236062801d0bfa0f241fd820f0882114c08982851792370c2f480e51af62ae404640b5837e0f6c05a82dd0e7a232c5164113915e0a146e34101853e0452046c035060a148c1a585670fe6130c04640e58792086410f85fd003a) (ReplayFast.packedGroup 6 0x432058c01f04660122035c06b0c5e022e7ae82330c5e3b8c06b87e680d718bc119810d1dc601ac49c84f71f1d02263178574810301041908007007b000c024803d1d32276c5de87bd0be217e4212851716de0324751407588422ec420f4009878a1082003c00900ea230c00340759dde010e004803512721bfc49c8f0f00863bfc0058f07074e12b44368f0b0bce16cc03a8f13018e365a021c00b010100fe55382090a1622542aa8758806b00d477f80271b2e3bd4004803f00860cf4044403f9e160f942cc81ad007e0932044cf0f010324247834075954e082417e867f102a1c9c55987f280db1b9403a4035806a3bd40408f07001201b478581bb07ca37dc48b808b0112394a045ca331e1e011c25383b517761f52036c0811e0e002448b81bb1bee01b4044c325059a0af40ee406d87fe394c0368f0f07ce28ca040c0090086038c7858e5307ca00e417d825b084a10a47878a991b2d01b62f38ba7122e010c3708111023201d43af40359dea3c4c0b48009006a3c1c12185770aea09dc6cb84a70dea394a01ac0431632223c785400982e600ec777800902e600ec03682cb006a01ac78180611b26006c0058efb01023c0413a84ad10da3bf42fa85e710221efc407889b036e0f7c3a14081874e17b439a804701fe41342538efd01b607141f68df114ea1d5201ac00902e600ec03680811de20b2c01a8f031df6022448f8f0081133c0c77d84c9008e129c1f38bc2806b05cc1d583d10cd6037c78080351be21d340588d92806b00d4095408182e600ec77a8173007601b400482cb01023c447838089123e3c3a044cf111e0e13240b88a811ca502060b9866b01be00e4095406d801205cc01d806d00d63bfa036c06d02e600ec788406d82e600ec1a9800900da3bfc78383ab0486365c3a686fd1bed01b60b9803b00123bd477f85b906ea15d42568f1300da05c478740799dee011c77c405da02610fa02ac02f06750026004802795c210e4564808b10b900260b9803b004e00246cb8ef5035a00c472980551e0d0026013817300763bd478884c912620f9c004402782e600ec777800b02e600ec78381730076009c5778240804f24240b9803b004e17c402e80c91b31017648481730076020401386bb00f22c4422a80e7094e2ef4212839b0d9617c448b80c904f20174786878501f22f9203cc081004e17c404485f500f203260238395094e12f424c80e6804f05cc01d8d970102065c01380c908aa01a2064cdf701b63c2a044c1970752276c3fb8078804f01dc13d81ef004d02060b9803b0bbe276c6cb80811ca637dc06d80bd1e1502060b9803b0202365c2ef89db01fa03cc13d81ef0b0216541b185250f8e16b4139827102f2020400d80888103276c6fd8ce519c20d1c0e1801b085603241fd84410101009e6fb80271e1504060b9803b0bbe176c1d4904d13b6040403c89091b3104062f883db0b5101e60b9803b12123c346fc884d07da01e207ac0f31b9a00bc6b840f3806222ea078c5b50f0e0b9a056c7d10f8e06f44064085810a02b418b812081cb06f41f381e5117d035613c852b0d8d034e20f84210a56113a068c32510ae06e205cc0b9040607a42f7821b0aba09fc0c681d5060608545788b2b0835031e28f88b4818b0d842318595006639d205ec5f507b6235c2e984350af501a620f843100d102de53b8e74816b11742aa830903d102ce5b182010bb617ac171818a8153004414880a9032102962ae826302aa0252051cb3f0cb62cac2e28237171d025639280950f010286214890a813700cc04d409d80222c5a04bc01108e102360a6801301d101460a78bae803b014400e402583060c7c107802503d501fe082860c80ef002c08340758cbe03c2039c391042d01c6005813080db08c4747406b82e601da033c00d118100f600a8e9c800f05cc003403b807a000200ac0150001000e6f4804f1da20004750804900063af201bc93902e1000e00180371d5e01846c4802f076213943c68ee10dc62a8c76c40378cc62a7c42a831f053a1d2c7208ed9006a0d2c45e400380760104763803b008200dc001885100ce08c44d78ede80cf00040dc851700ce1252030c00d10f100ee030803b09ee3b92030c04900d63adc1d382d506a616c4030406b83823b7c0388d8880c3171c6c1404f801601360248ebc807718bc0f94029817a0dca000c0010672006416180d50052177c4018269007607a41bc81ae80530b0c00c81b5036624ec35480d5005100ee161801903e20bcc49d402d8c5e3d12014c1f10b1d000600080070091008e04b8e16804329b47934007800e381400086390042008c000800700aa3c9a011c007004200041f380230bda3c9c1d486d114fa1f1c01484250766206c7d0804c80530ee420f84210a7e118423d847d0c8e07bc1268179036e2edc799402387ce3c9c03587911e623ce4011802910363e8402740239e623ce448f8f3a800f008c003806d00420004016876f07ce025c3308300805b00b404b83530f92408c23183e70e5a10141d9402d9c42084c023402380da008c010800701b2385a011c0071c2e001c0368e21045e001c00083e71c5a13245288009904a20a47da900111c60eca003c0010c7201b4003802100021984004825d00c200bc03983ab077236d41f3803b0bda2a345868ae104120fdc7b480b3034a)))) (q (q (ReplayFast.packedGroup 6 0x8e119800280430004156401f80021f0200ec3bd0986206200cc0010cd60ca2004c00108c5001608180a7008d000600c801f0002001400e8e750042002200fc001000a007473a8021003208cc6c1803105aa013442283a71d520d2c4b384e5053a3b2c33285b30a29007600c800500b6007411986a305a9007600c805b0c5e001400f801d14da008c029800b00de3d72011c039037a007c31780f109ee198c7c7401980320014165802302e6031a011c01904663a82010c019000a22dc0108023004a16940644025800a0064165802380422b841078061116e00340028023009a00b401781bd03361f2c7ec80e48047169400f8148804322dc010805b0046169400f8eae8047008431780610115008600c8169116e00642d2806c8033008c00c8a15008d006600080230032011c05480111482073427f82030042028c0c940238bde1dac01d402189fe0a5c06b821f03cd00760028001016d002633d8db4800b00142388023000200ac47f80058012001401f8023007a040c0008077065e1d4c00e80270042232c36382dd181e042c39f802503fa00a40ac826303ea03dc0674029973e0c5401481ec8013001401f8023007a000403b8753001600742f686630e962bc40048021119500fe0008023007e007407180c3017200ae0818027005500fe081802700960154119803e80ab3bd407a81ac8097040c729804b005f08cc3db804c803b008c0818027000200bc00e8077005700ac02687b7007e012e3688e6c807f01343f38027007e00c46d6403f8ca20122015ce531b2e091477a401d805e000c00e8027000e1f9c3db86d1169500760008023020609ec0f7802f000600ac0028027001600f43638517000e1edc0878999200e083c0f687e7003a0a7417a81ab092d00f6229872e805f001404e402b8b76172c0028023000203e4015823909b21354230888a8057000401180f9002216ec2e585c3000a00ac2a6805709aa030425b80ef173e14a2015c001004603e401385c3000a40e4048809501d203ac11180af09b60b441c882e90d0900262108ba9001100960f4864b083d008e0208845004601f40038025040600f2012c02300fa0ea40f583770101008e00080470032036c10182b911b607a4110893a804303e426c8238800300ac01f802100460094025800103fa29ac0f781790f863e6c0cd820f03da0c64131810f053a1f1c3e480f7005e172c2dd807508c2109481c83b7023a046c253808f01d100be01f81fd14d60084025800103de008c0bc87c31f36066c10781ed0632098c07b810f053a14cc012802f000a0154076815105ea1b1a02ac8d50bae16fc08d80cd01960a54260402f81de03a417a85d6805700fc0fe8a6b0042012c00081ef004605e43e18f9b0336083c0f6831904c6043c14e801b01ee00aa000c03f03de008c02581790f8e1f0c3cc8209004a008411980010f2e365c6fb802f013e21d4212841f088203fc5b680828097008c0de8233000200fc0f78021004a166405e8ef503fa1b443e380ff02fa060c13782c1044900ae07784d911b900960108023007e07bc535820903fa071c29980a500d2113c07d808d053a043c0034023804208cc01f8003041201a422a804c804300fc0fe8a6b009601540de81ef12c21f0c7cd819b041e07b418c826304120414514829d0f6e1e3c00f80250042008c02d82a91b6a3dcc04f80f700560abc1f3802c80ab00fc0fe820914d6012c11980010006029408282d5009a03441078845059a01c428b829d057a3e6416c884f0fa1012e025823300020c8c165404b84660004165823300da000601d811f000100fe5418bf503d207ac17e8319007e0e641078233008e08940258233008e015416580f70eda023202ac14d002608cc0238533004e01a422780ff0882115407d804d01d602340de84c309b60a744838fe51eb5012e0a680130466011c0108eef1d5e14cc0138069037a113c220845501f603ac04684c3053a241c78e403f83d22fd45418233008e29ac2ae8003007e009c0258eef0f6e381402a8da2809708cc0238a6b03d22a0c5fa820f0aba000c0f5831904c600fc013822705fa043402587b7037a041c137827504e61e3c3e4819b08661f2c3e7901d1fb221047e48e2b01b238842d68123167a129c71284f91c5904365fa8006820f365c02581bd04e609c40cd87cb0f9e3f647e4896103ee1f7c6238c4b0ef60a945a6403f8596008401187b700b6015401f8db4820b2554472831c815b1d4406d406f8cde01bc0564103808e040627f82030bde07a40f5851d02020d0c0e5818d0526028a080c5ef04062cb45c740e181c207aa016c02d1e9503fe0038ea081fb1154034807681e7059403b40e7873611543de81651116153421f859d03b62e02071c0e30e92081c0ee40e383d207640f540df8e9207b402c826a814f036c0e580a681b713fc06d406d80da3a82020c2330081036e2e080d786221d7a064c0071d35031e06480c71d41032600a830b0075031e422806d803e001a035c3ab0be62672023c03b034e000201bc0370466007c1ff8eb9008e3afc2b2852104621af44568d80808f007c1198eb90006245c1ff85ed008e04440ee806d02e1011e02384a70466007c19281031c8100de119801f000623a408683ff09ee118c01c8033046200dc6c5405b80d608cc00f804d00b6) (ReplayFast.packedGroup 5 0x8a016c41f01c207a2015c42d000d00a629b87472071008e36f80050382035401d4015891a008c00a85ef091a0054080848d015a0052011c3a9012e01bc0338071063e00bc016802b004601cc014833b095a03d478787830cc61d2c1368e5080e714246fb402b80e22114789803f1166019c18f82fd012e01bc01484a7095a3c3c015852300361c9c331828f027900ae0158e4a80e3025c07f4067812e01bc00388030cc6019a037c0110091019e03f8f0e806300c4004400181620002032c5c300e5018e1198e4080bb05cc008402388aa1ef45de8517084a00f401f83df20020172008c02316220044011806500322c440068d7d002e10a403185f500dd01960118bbd0d961094031c0711d3d01860308a1b1d3101860098e4b004e014e0308018801f003c74c806300a5010e77488b700863a62031c0390026392a028c081003100de6ca84dd1b35004e01b800d00a2004c03180150f4e0a5a009c20910d2155422e8ae10612016400982e90de1018e0288133001a03dc031830f04c607ec2aa80ab0a15018e07b805111c201ec13140518632014201bc00d02662a2c01b84b9096e019c042806500c6054c21d4063801a04cc5458037097212dc033808500ca018c5d781210906078c04c4067841202d201bc00d151602fc45b81d3006e019c06e83bc806f003414d4001800200da040c001115901fe000815a80ef0004062407180020492037c001013501b6000853c80d30004194406180021e9202dc00103ad015e000848a808b0004453403f80020d7a00ec001082d006e000870c801f003c14580b28033006477d800b0039006600e8045003200fc00d806c808b08cc0644019807e12b4780866300321d2c778403f808a12b401f8f00808b000402d403f807e290474d403f80323bc40008efd00360fb40e28045095a04941b0803f084a2ac44e78056808b00040348936803b3bc400cc00107ce0ee400c8efb00de173425680611e01006600083e7199e333400c85cd06c20d4c16b88c7094e2ac4811855f08ca0f0c261858b09de2d044138eeb10760074780827502fa05fc0228008803b000400e406f80de3a6a00cce9b14823c0400c8efb00df00041f38a4105b63c0202fc00106c1006600c80010ce20f9c74d80110682017c46384c3094e109424f834f171d01b6000809280d300042fa805a80c329040008ef100c23bac1f3871b10b63c0a030ce9b006b094401a405b81763bf202bc64d0b56227a02ac0070093012474c4053800227e2025c2b704c500fe000807e807b0004463403b81ea0022017c00106b900b60008352805700041144029800216ba012c0010d61)) (q (ReplayFast.packedGroup 4 0x6400d851f16de2a7c787401b80163c1a00ac05d002700540028019002610a40308d908027001400c80131c96002c02b8ef28027004c6c88005003210a400a867100163bcc0178fb5076e129c4858078802b002c779800f800a08fc00c400b800a0064005801b002a364400780428037002c1198049000e19bc034401580a2001600a801b000a3c1a00dc005003e006c06c8023010e3922011c005003e009c01180311b1d008e00f80870035007e005801f000a00d200fc097000a012200dc02d0046001404b803b003e09bc00d806b0cce13cc01481fd040e001c2168315009604b200dc005012e00ec011801b001600142ff84f30cde001a00dc02d000a01f47898f0f012e00ec00f803f1166015420f9039084a145c02d867900360bf4015405580fa008c02a8005012e00ec00580670b7e3bbc337807500ca034a033c02d000a007c20e81a10dfd0156218865511f22ffa01dc00b009100b601180051e1e01f4789803f1166017c3fa81ef03d207ac17e8367005a1094218805b094e00ec02a84f30942128c46685310a2e0fcc00d86450cf2195c11282591dde019603280de80ab001404b800b0cde015201dc1ef005a008c014803b09e500b60168420807707ac21a852f021100a60f585d5005a0fcc2188af10c89008e2ed80290a82) (q (ReplayFast.packedGroup 3 0xc004831f0306083c02f901d1f320a74132828100b10026008800f00c608cc0018077001200e44748d8280232114007823301e60042009c0070016003c00282330006005c4748d8500263b0c0198429007a0f7c1f68ecf13d6110400e88330089004e005800f000a08cc00188e90082039c3748eab00da3b52008c0070005003e11980070099002e0038233009d001e01280058466011c119800b07720124003800f066a001400c8e53108a0224789400f801e006a005c011000a005400580530439004600880128017004c008800700260e9c005800500320c8c18f81671e26007c21480bf088600dc787401f800a) (ReplayFast.packedGroup 2 0xd000e002c009800f000a08cc0018009000213dc4748015127200446c440159b1602847724011801600140008013046600cc01084e50a3e3b9a004c00f0466000c00488e9010235fa006c00f000a08cc003800316220034008804101f9004611980071d8d00260028233000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33058 : (runProg 6 (evenMask 217) (s33058,get4 s33058 0) p33058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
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
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h34 h50 h51 h55 h57 h68 h69 h74 h75 h85 h117 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33058 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 Z1127 85),Z5071,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1873,Z5855,Z1873,Z1873⟩,⟨Z2628,Z7121,Z2628,Z2628⟩⟩,⟨⟨(R Z322 u3 3),Z3800,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u74 Z1336 74),Z5266,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2067 112),Z6294,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2978,Z7473,Z2978,Z2978⟩⟩,⟨⟨Z621,Z4169,Z621,Z621⟩,⟨Z1478,Z5464,Z1478,Z1478⟩,⟨(R u48 Z2261 48),Z6532,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3119,Z7609,Z3119,Z3119⟩⟩,⟨⟨Z921,Z4780,Z921,Z921⟩,⟨(R u32 Z1636 32),Z5713,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2401,Z6950,Z2401,Z2401⟩,⟨Z3333,(R (R Z7829 u55 55) u119 119),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3639,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u85 Z1186 85),Z5137,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5872,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2674,(R (R Z7154 u55 55) u119 119),Z2674,Z2674⟩⟩,⟨⟨Z356,Z3855,Z356,Z356⟩,⟨Z1364,Z5309,Z1364,Z1364⟩,⟨(R Z2133 u73 73),Z6344,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3005,(R (R Z7497 u55 55) u119 119),Z3005,Z3005⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4449,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u85 Z1510 85),Z5563,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2313,Z6607,Z2313,Z2313⟩,⟨(R Z3155 u117 117),Z7703,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z967,Z4846,Z967,Z967⟩,⟨(R u96 Z1656 96),Z5743,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),Z6985,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3432⟩⟩,⟨⟨⟨Z251,Z3680,Z251,Z251⟩,⟨(R u96 Z1235 96),Z5185,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1977,Z6074,Z1977,Z1977⟩,⟨(R u118 Z2780 118),(R (R Z7407 u55 55) u119 119),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3879,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u75 Z1398 75),Z5362,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R Z2183 u98 98),Z6398,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3043,Z7537,Z3043,Z3043⟩⟩,⟨⟨Z738,Z4632,Z738,Z738⟩,⟨(R u96 Z1548 96),Z5616,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2338,(R (R Z6660 u55 55) u119 119),Z2338,Z2338⟩,⟨Z3211,Z7769,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z999 4),Z4904,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5775,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z7024,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3488⟩⟩,⟨⟨⟨Z293,Z3758,Z293,Z293⟩,⟨Z1287,Z5232,Z1287,Z1287⟩,⟨(R Z2028 u119 119),Z6126,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2927 113),(R (R Z7440 u55 55) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u75 Z555 75),Z4009,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u32 Z1426 32),Z5394,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,Z6445,Z2229,Z2229⟩,⟨Z3080,(R (R Z7562 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4750,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1581 32),Z5685,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),Z6892,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7797,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z1041 u68 68),Z5053,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u34 Z1819 34),Z5823,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2513 113),Z7086,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5083,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1880,Z5860,Z1880,Z1880⟩,⟨Z2648,Z7137,Z2648,Z2648⟩⟩,⟨⟨Z333,Z3826,Z333,Z333⟩,⟨Z1340,Z5274,Z1340,Z1340⟩,⟨(R u112 Z2074 112),Z6308,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,Z7478,Z2985,Z2985⟩⟩,⟨⟨Z632,Z4212,Z632,Z632⟩,⟨(R u85 Z1497 85),Z5524,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2275 112),Z6578,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3126 u57 57),Z7617,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z929,Z4786,Z929,Z929⟩,⟨(R u96 Z1644 96),Z5720,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),(R (R Z6955 u55 55) u119 119),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3341,Z7840,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3647,(R u4 (R (R Z163 u2 2) u3 3) 4),(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R u32 Z1203 32),Z5144,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u34 Z1931 34),Z5942,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2678,Z7161,Z2678,Z2678⟩⟩,⟨⟨Z377,Z3863,Z377,Z377⟩,⟨Z1375,Z5332,Z1375,Z1375⟩,⟨(R u34 Z2138 34),Z6360,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7514,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z671,Z4509,Z671,Z671⟩,⟨(R u32 Z1520 32),Z5573,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2319,Z6620,Z2319,Z2319⟩,⟨Z3165,Z7709,Z3165,Z3165⟩⟩,⟨⟨Z972,Z4859,Z972,Z972⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5747,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),Z7001,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3437⟩⟩,⟨⟨⟨Z262,Z3699,Z262,Z262⟩,⟨(R u96 Z1242 96),Z5192,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2001 u55 55),(R (R Z6086 u55 55) u119 119),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7412,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R u74 Z505 74),Z3886,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u75 Z1403 75),Z5370,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2203,Z6414,Z2203,Z2203⟩,⟨Z3047,Z7543,Z3047,Z3047⟩⟩,⟨⟨Z748,Z4693,Z748,Z748⟩,⟨(R u96 Z1558 96),Z5642,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2342,Z6672,Z2342,Z2342⟩,⟨Z3249,Z7774,Z3249,Z3249⟩⟩,⟨⟨Z1016,Z4916,Z1016,Z1016⟩,⟨Z1797,Z5780,Z1797,Z1797⟩,⟨(R u112 Z2480 112),Z7036,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3496⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3762,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5242,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u48 Z2038 48),Z6136,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2934 113),Z7454,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4028,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5404,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2233 75),Z6498,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3094,Z7579,Z3094,Z3094⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4758,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1601 96),Z5695,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3318,(R (R Z7804 u55 55) u119 119),Z3318,Z3318⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5058,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u4 Z1828 4),Z5827,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2550 113),(R (R Z7091 u55 55) u119 119),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3617,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1154,Z5100,Z1154,Z1154⟩,⟨Z1887,Z5864,Z1887,Z1887⟩,⟨Z2659,Z7142,Z2659,Z2659⟩⟩,⟨⟨Z346,Z3830,Z346,Z346⟩,⟨(R u74 Z1347 74),Z5289,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6322,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2992,Z7486,Z2992,Z2992⟩⟩,⟨⟨(R Z640 u9 9),Z4276,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u85 Z1501 85),Z5537,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2285 112),Z6592,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3132,(R (R Z7628 u55 55) u119 119),Z3132,Z3132⟩⟩,⟨⟨(R Z933 u81 81),Z4803,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1648 96),Z5731,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z6962,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3359,(R (R Z7851 u55 55) u119 119),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3663,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1212 32),Z5148,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u118 Z1953 118),Z6042,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R (R (R Z2705 u21 21) u54 54) u55 55),Z7170,(R (R (R Z2705 u21 21) u54 54) u55 55),(R (R (R Z2705 u21 21) u54 54) u55 55)⟩⟩,⟨⟨Z403,Z3869,Z403,Z403⟩,⟨(R Z1385 u11 11),Z5345,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u34 Z2153 34),Z6374,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3030,Z7519,Z3030,Z3030⟩⟩,⟨⟨(R Z697 u10 10),Z4572,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1530 32),Z5584,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2329,(R (R Z6637 u55 55) u119 119),Z2329,Z2329⟩,⟨(R Z3182 u54 54),(R (R Z7714 u55 55) u119 119),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z985 u81 81),Z4865,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5752,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u48 Z2465 48),Z7009,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3452⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3706,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1254,Z5205,Z1254,Z1254⟩,⟨Z2010,Z6094,Z2010,Z2010⟩,⟨(R Z2865 u55 55),Z7417,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3954,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨Z1408,Z5376,Z1408,Z1408⟩,⟨Z2217,Z6422,Z2217,Z2217⟩,⟨Z3051,(R (R Z7548 u55 55) u119 119),Z3051,Z3051⟩⟩,⟨⟨(R u75 Z763 75),Z4720,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1573 32),Z5658,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2346,(R (R Z6700 u55 55) u119 119),Z2346,Z2346⟩,⟨(R Z3261 u119 119),Z7779,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z1024,Z4927,Z1024,Z1024⟩,⟨Z1808,Z5785,Z1808,Z1808⟩,⟨(R u112 Z2484 112),Z7075,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3505⟩⟩,⟨⟨⟨Z303,Z3767,Z303,Z303⟩,⟨Z1309,Z5255,Z1309,Z1309⟩,⟨(R u48 Z2045 48),Z6140,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,Z7459,Z2946,Z2946⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4124,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1450 96),Z5409,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z6505,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3104,Z7597,Z3104,Z3104⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4770,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1605 96),Z5699,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),Z6933,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3322,(R (R Z7812 u55 55) u119 119),Z3322,Z3322⟩⟩,⟨⟨Z1107,Z5062,Z1107,Z1107⟩,⟨Z1852,Z5832,Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z7099,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3632,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u85 Z1175 85),Z5116,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z1896 u33 33),Z5868,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2670,Z7149,Z2670,Z2670⟩⟩,⟨⟨(R Z350 u69 69),Z3847,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u74 Z1353 74),Z5303,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2110,(R (R Z6334 u55 55) u119 119),Z2110,Z2110⟩,⟨Z2996,Z7492,Z2996,Z2996⟩⟩,⟨⟨Z648,Z4348,Z648,Z648⟩,⟨(R u85 Z1506 85),Z5550,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2302,Z6602,Z2302,Z2302⟩,⟨Z3147,Z7698,Z3147,Z3147⟩⟩,⟨⟨(R Z958 u51 51),Z4824,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u96 Z1652 96),Z5738,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z6968,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3672,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1219 32),Z5167,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u118 Z1960 118),Z6058,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2776 118),Z7402,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3875,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u75 Z1394 75),Z5357,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u74 Z2169 74),(R (R Z6388 u55 55) u119 119),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3035,Z7532,Z3035,Z3035⟩⟩,⟨⟨Z707,Z4601,Z707,Z707⟩,⟨(R u32 Z1534 32),Z5597,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2333,Z6644,Z2333,Z2333⟩,⟨(R u118 Z3201 118),(R (R Z7727 u55 55) u119 119),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z990,Z4882,Z990,Z990⟩,⟨Z1765,Z5765,Z1765,Z1765⟩,⟨(R u112 Z2472 112),Z7015,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3458⟩⟩,⟨⟨⟨Z288,Z3724,Z288,Z288⟩,⟨(R (R Z1279 u9 9) u57 57),Z5225,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2021,Z6114,Z2021,Z2021⟩,⟨(R u118 Z2882 118),Z7422,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u75 Z545 75),Z3989,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1419 32),Z5381,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2224 75),(R (R Z6436 u55 55) u119 119),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3060,(R (R Z7553 u55 55) u119 119),Z3060,Z3060⟩⟩,⟨⟨Z774,Z4733,Z774,Z774⟩,⟨(R u32 Z1577 32),Z5671,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2350 48),Z6886,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7791 u55 55) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1037,Z5001,Z1037,Z1037⟩,⟨Z1814,Z5801,Z1814,Z1814⟩,⟨(R u113 Z2506 113),Z7080,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3527⟩⟩,⟨⟨⟨Z310,Z3774,Z310,Z310⟩,⟨Z1325,Z5262,Z1325,Z1325⟩,⟨(R u112 Z2058 112),(R (R Z6154 u55 55) u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,Z7468,Z2965,Z2965⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4152,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1457 96),Z5414,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R (R Z6518 u55 55) u119 119),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,Z7604,Z3109,Z3109⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4774,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u32 Z1627 32),Z5705,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2388 112),Z6940,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3326,(R (R Z7819 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u85 Z1122 85),Z5067,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1868 u68 68) u98 98),Z5844,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u113 Z2615 113),Z7104,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3577,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5072,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1874,Z5856,Z1874,Z1874⟩,⟨Z2645,Z7122,Z2645,Z2645⟩⟩,⟨⟨(R Z323 u3 3),Z3806,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1337,Z5267,Z1337,Z1337⟩,⟨(R u112 Z2070 112),Z6296,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2979,(R (R Z7475 u55 55) u119 119),Z2979,Z2979⟩⟩,⟨⟨Z622,Z4172,Z622,Z622⟩,⟨Z1482,Z5505,Z1482,Z1482⟩,⟨(R u112 Z2269 112),Z6569,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3120,Z7610,Z3120,Z3120⟩⟩,⟨⟨Z922,Z4781,Z922,Z922⟩,⟨(R u32 Z1638 32),Z5714,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2402 48),Z6951,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3335,(R (R Z7837 u55 55) u119 119),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3641,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u85 Z1188 85),Z5138,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5879,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2675,Z7155,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z359 4),Z3859,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1369,Z5311,Z1369,Z1369⟩,⟨(R Z2134 u73 73),Z6348,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3006,Z7498,Z3006,Z3006⟩⟩,⟨⟨(R Z668 u69 69),Z4481,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1511,Z5564,Z1511,Z1511⟩,⟨Z2314,(R (R Z6616 u55 55) u119 119),Z2314,Z2314⟩,⟨(R Z3156 u117 117),Z7705,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z968,Z4848,Z968,Z968⟩,⟨(R u96 Z1657 96),Z5744,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R (R Z6988 u55 55) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3433⟩⟩,⟨⟨⟨Z256,Z3684,Z256,Z256⟩,⟨(R u96 Z1236 96),Z5186,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1978,Z6076,Z1978,Z1978⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7408,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u74 Z502 74),Z3880,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u75 Z1400 75),Z5363,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2189,Z6400,Z2189,Z2189⟩,⟨Z3044,Z7539,Z3044,Z3044⟩⟩,⟨⟨Z739,Z4673,Z739,Z739⟩,⟨(R u96 Z1549 96),Z5624,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,Z6663,Z2339,Z2339⟩,⟨Z3234,Z7770,Z3234,Z3234⟩⟩,⟨⟨(R u4 Z1001 4),Z4905,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5776,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R (R Z7031 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3489⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3759,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1293,Z5233,Z1293,Z1293⟩,⟨Z2030,Z6128,Z2030,Z2030⟩,⟨(R u113 Z2928 113),Z7441,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u75 Z556 75),Z4013,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1430 32),Z5396,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u75 Z2230 75),Z6446,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3081,(R (R Z7563 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4751,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1582 32),Z5690,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),Z6893,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7799 u55 55) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u85 Z1070 85),Z5055,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u34 Z1820 34),Z5824,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u113 Z2518 113),Z7087,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3614,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u118 Z1140 118),Z5091,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1881,Z5861,Z1881,Z1881⟩,⟨(R (R Z2650 u50 50) u51 51),Z7138,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z336,Z3827,Z336,Z336⟩,⟨(R u74 Z1341 74),Z5276,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u112 Z2076 112),Z6314,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R (R Z7483 u55 55) u119 119),Z2988,Z2988⟩⟩,⟨⟨Z633,Z4221,Z633,Z633⟩,⟨Z1498,Z5526,Z1498,Z1498⟩,⟨(R u112 Z2279 112),Z6580,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3127 u57 57),(R (R Z7619 u55 55) u119 119),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z930 u81 81),Z4789,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1645 96),Z5726,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z6956,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3351,Z7841,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3649,(R u4 (R (R Z164 u2 2) u3 3) 4),(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R u32 Z1206 32),Z5145,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u34 Z1937 34),Z5943,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2679,(R (R Z7167 u55 55) u119 119),Z2679,Z2679⟩⟩,⟨⟨Z382,Z3864,Z382,Z382⟩,⟨Z1378,Z5334,Z1378,Z1378⟩,⟨(R u34 Z2141 34),Z6366,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7515,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z692 u10 10),Z4512,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1521 32),Z5574,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2326,Z6624,Z2326,Z2326⟩,⟨(R Z3179 u54 54),Z7710,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z980,Z4860,Z980,Z980⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5748,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),Z7002,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3439⟩⟩,⟨⟨⟨Z263,Z3701,Z263,Z263⟩,⟨(R u96 Z1244 96),Z5197,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2002 u55 55),(R (R Z6087 u55 55) u119 119),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7414,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3894,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨Z1404,Z5371,Z1404,Z1404⟩,⟨Z2206,Z6416,Z2206,Z2206⟩,⟨Z3048,Z7544,Z3048,Z3048⟩⟩,⟨⟨(R Z749 u11 11),Z4697,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1559 96),Z5649,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2343,(R (R Z6692 u55 55) u119 119),Z2343,Z2343⟩,⟨Z3250,Z7775,Z3250,Z3250⟩⟩,⟨⟨Z1017,Z4920,Z1017,Z1017⟩,⟨Z1798,Z5781,Z1798,Z1798⟩,⟨(R u112 Z2481 112),Z7068,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3498⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3763,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5247,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u48 Z2039 48),Z6137,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2936 113),Z7455,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4029,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1444 96),Z5405,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u75 Z2235 75),Z6499,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3100,Z7580,Z3100,Z3100⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4763,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1602 96),Z5696,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),Z6898,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3319,Z7805,Z3319,Z3319⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5059,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u34 Z1830 34),Z5829,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u113 Z2552 113),Z7092,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3618,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1165,Z5104,Z1165,Z1165⟩,⟨Z1891,Z5865,Z1891,Z1891⟩,⟨Z2661,Z7145,Z2661,Z2661⟩⟩,⟨⟨(R Z347 u69 69),Z3831,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1348,Z5291,Z1348,Z1348⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6324,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2993,Z7487,Z2993,Z2993⟩⟩,⟨⟨(R Z643 u9 9),Z4293,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1502,Z5543,Z1502,Z1502⟩,⟨(R u112 Z2286 112),Z6598,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3135,(R (R Z7629 u55 55) u119 119),Z3135,Z3135⟩⟩,⟨⟨(R Z934 u81 81),Z4816,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1649 96),Z5733,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),Z6963,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3665,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1215 32),Z5152,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨(R u118 Z2771 118),Z7171,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R Z404 u68 68),Z3870,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1388,Z5348,Z1388,Z1388⟩,⟨(R Z2159 u10 10),Z6376,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3031,Z7520,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z702 74),Z4577,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1531 32),Z5585,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2330,(R (R Z6638 u55 55) u119 119),Z2330,Z2330⟩,⟨(R Z3184 u54 54),(R (R Z7719 u55 55) u119 119),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z986 u81 81),Z4867,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5758,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2466 48),Z7010,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3454⟩⟩,⟨⟨⟨Z284,Z3708,Z284,Z284⟩,⟨Z1255,Z5211,Z1255,Z1255⟩,⟨Z2014,Z6096,Z2014,Z2014⟩,⟨(R Z2866 u54 54),(R (R Z7419 u55 55) u119 119),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3973,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨Z1413,Z5377,Z1413,Z1413⟩,⟨Z2218,Z6424,Z2218,Z2218⟩,⟨Z3052,Z7549,Z3052,Z3052⟩⟩,⟨⟨Z765,Z4728,Z765,Z765⟩,⟨(R u32 Z1574 32),Z5661,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2347,Z6704,Z2347,Z2347⟩,⟨(R Z3262 u119 119),Z7780,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z1028,Z4932,Z1028,Z1028⟩,⟨Z1810,Z5786,Z1810,Z1810⟩,⟨(R u112 Z2485 112),Z7076,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3506⟩⟩,⟨⟨⟨Z304,Z3769,Z304,Z304⟩,⟨Z1312,Z5258,Z1312,Z1312⟩,⟨(R u48 Z2047 48),Z6142,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,Z7460,Z2958,Z2958⟩⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,⟨(R u96 Z1451 96),Z5410,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6507,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,Z7598,Z3105,Z3105⟩⟩,⟨⟨Z883,Z4771,Z883,Z883⟩,⟨(R u96 Z1606 96),Z5700,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),Z6935,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3323,(R (R Z7813 u55 55) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R Z1116 u21 21),Z5063,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1865 u98 98),Z5834,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2603 113),Z7100,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3633,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u85 Z1177 85),Z5122,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1897 u33 33),Z5869,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2671,Z7150,Z2671,Z2671⟩⟩,⟨⟨(R Z352 u69 69),Z3848,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1355,Z5304,Z1355,Z1355⟩,⟨Z2112,(R (R Z6335 u55 55) u119 119),Z2112,Z2112⟩,⟨Z2997,Z7493,Z2997,Z2997⟩⟩,⟨⟨Z654,Z4349,Z654,Z654⟩,⟨(R u85 Z1507 85),Z5560,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2308,Z6603,Z2308,Z2308⟩,⟨Z3150,Z7699,Z3150,Z3150⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4825,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1653 96),Z5740,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z6970,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3392⟩⟩,⟨⟨⟨Z247,Z3675,Z247,Z247⟩,⟨(R u32 Z1221 32),Z5173,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u118 Z1966 118),Z6060,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2777 118),Z7403,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3876,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1395,Z5358,Z1395,Z1395⟩,⟨(R u74 Z2172 74),Z6390,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3037,Z7533,Z3037,Z3037⟩⟩,⟨⟨(R u74 Z714 74),Z4617,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1535 32),Z5603,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2334,Z6648,Z2334,Z2334⟩,⟨(R u118 Z3202 118),(R (R Z7728 u55 55) u119 119),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z991,Z4900,Z991,Z991⟩,⟨Z1770,Z5771,Z1770,Z1770⟩,⟨(R u112 Z2473 112),Z7016,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3460⟩⟩,⟨⟨⟨Z289,Z3735,Z289,Z289⟩,⟨(R (R Z1280 u9 9) u57 57),Z5229,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R Z2024 u119 119),Z6116,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2891 u119 119),Z7435,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u75 Z546 75),Z3993,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u32 Z1420 32),Z5391,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u75 Z2225 75),Z6440,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3075,Z7554,Z3075,Z3075⟩⟩,⟨⟨Z777,Z4734,Z777,Z777⟩,⟨(R u32 Z1578 32),Z5680,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),Z6887,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7792 u55 55) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1038 u68 68),Z5007,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1815,Z5813,Z1815,Z1815⟩,⟨(R u113 Z2508 113),Z7081,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3528⟩⟩,⟨⟨⟨Z314,Z3793,Z314,Z314⟩,⟨(R Z1328 u10 10),Z5263,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2061 112),(R (R Z6156 u55 55) u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7470 u55 55) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u75 Z601 75),Z4153,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1458 96),Z5416,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),(R (R Z6520 u55 55) u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3113,Z7605,Z3113,Z3113⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4776,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u32 Z1628 32),Z5706,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2389 112),(R (R Z6942 u55 55) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3327,Z7820,Z3327,Z3327⟩⟩,⟨⟨(R u85 Z1124 85),Z5068,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1869 u68 68),Z5849,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2616 113),Z7106,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3579,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1129 85),Z5077,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1875,Z5857,Z1875,Z1875⟩,⟨Z2646,(R (R Z7124 u55 55) u119 119),Z2646,Z2646⟩⟩,⟨⟨Z331,Z3808,Z331,Z331⟩,⟨Z1338,Z5269,Z1338,Z1338⟩,⟨(R u112 Z2071 112),Z6298,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2982,Z7476,Z2982,Z2982⟩⟩,⟨⟨Z627,Z4184,Z627,Z627⟩,⟨Z1485,Z5507,Z1485,Z1485⟩,⟨(R u112 Z2273 112),Z6571,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3121,Z7611,Z3121,Z3121⟩⟩,⟨⟨Z923,Z4782,Z923,Z923⟩,⟨(R u32 Z1642 32),Z5715,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z6952,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3337,(R (R Z7838 u55 55) u119 119),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3642,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1199 u119 119),Z5139,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1924,Z5930,Z1924,Z1924⟩,⟨Z2676,(R (R Z7159 u55 55) u119 119),Z2676,Z2676⟩⟩,⟨⟨(R u4 Z360 4),Z3860,(R u4 Z360 4),(R u4 Z360 4)⟩,⟨Z1371,Z5312,Z1371,Z1371⟩,⟨(R Z2135 u73 73),Z6350,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3009,Z7500,Z3009,Z3009⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4493,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u85 Z1512 85),Z5565,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2315,Z6617,Z2315,Z2315⟩,⟨(R Z3157 u117 117),Z7706,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z969,Z4849,Z969,Z969⟩,⟨(R u96 Z1658 96),Z5745,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z6990,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3434⟩⟩,⟨⟨⟨Z257,Z3686,Z257,Z257⟩,⟨(R u96 Z1238 96),Z5189,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1984,Z6078,Z1984,Z1984⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7409,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u74 Z503 74),Z3881,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1401,Z5368,Z1401,Z1401⟩,⟨Z2191,Z6406,Z2191,Z2191⟩,⟨Z3045,Z7540,Z3045,Z3045⟩⟩,⟨⟨Z740,Z4676,Z740,Z740⟩,⟨(R u96 Z1556 96),Z5629,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2340,Z6664,Z2340,Z2340⟩,⟨(R Z3235 u55 55),(R (R Z7772 u55 55) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u4 Z1005 4),Z4910,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5778,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R (R Z7032 u55 55) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3493⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3760,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5234,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z6134,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2930 113),Z7442,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z557 75),Z4017,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1431 32),Z5400,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2231 75),Z6447,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3082,Z7565,Z3082,Z3082⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4752,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1599 96),Z5692,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),Z6894,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7800,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5056,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u34 Z1821 34),Z5825,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z7088,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3615,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u118 Z1141 118),Z5092,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1885,Z5862,Z1885,Z1885⟩,⟨(R (R Z2651 u50 50) u51 51),Z7139,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z344,Z3828,Z344,Z344⟩,⟨Z1342,Z5280,Z1342,Z1342⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨Z2989,(R (R Z7484 u55 55) u119 119),Z2989,Z2989⟩⟩,⟨⟨Z634,Z4233,Z634,Z634⟩,⟨Z1499,Z5529,Z1499,Z1499⟩,⟨(R u112 Z2280 112),(R (R Z6586 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3130 u57 57),Z7620,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R Z931 u81 81),Z4794,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1646 96),Z5727,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),Z6957,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3352,(R (R Z7849 u55 55) u119 119),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3651,(R u4 (R (R Z165 u2 2) u3 3) 4),(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R u32 Z1209 32),Z5146,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u34 Z1942 34),Z6030,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2680,(R (R Z7168 u55 55) u119 119),Z2680,Z2680⟩⟩,⟨⟨Z383,Z3866,Z383,Z383⟩,⟨(R Z1381 u11 11),Z5336,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R u34 Z2144 34),Z6370,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3028,Z7516,Z3028,Z3028⟩⟩,⟨⟨(R Z693 u10 10),Z4533,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1522 32),Z5576,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2327,Z6628,Z2327,Z2327⟩,⟨(R Z3180 u54 54),Z7711,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z981,Z4861,Z981,Z981⟩,⟨(R u34 Z1723 34),Z5750,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2461 48),(R (R Z7005 u55 55) u119 119),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3445⟩⟩,⟨⟨⟨Z267,Z3703,Z267,Z267⟩,⟨(R u96 Z1245 96),Z5198,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2004,(R (R Z6088 u55 55) u119 119),Z2004,Z2004⟩,⟨Z2840,Z7415,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3902,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u75 Z1405 75),Z5372,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2211 u11 11),Z6417,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3049,Z7545,Z3049,Z3049⟩⟩,⟨⟨(R u75 Z761 75),Z4701,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1560 96),Z5651,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2344,(R (R Z6694 u55 55) u119 119),Z2344,Z2344⟩,⟨(R Z3259 u119 119),Z7776,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z1019,Z4921,Z1019,Z1019⟩,⟨Z1799,Z5782,Z1799,Z1799⟩,⟨(R u112 Z2482 112),Z7069,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3500⟩⟩,⟨⟨⟨Z300,Z3764,Z300,Z300⟩,⟨(R (R Z1306 u73 73) u81 81),Z5248,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2041 48),Z6138,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2937 113),(R (R Z7457 u55 55) u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4044,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1445 96),Z5407,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,Z6500,Z2236,Z2236⟩,⟨Z3101,Z7582,Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4767,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1603 96),Z5697,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),Z6900,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3320,Z7806,Z3320,Z3320⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5060,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u34 (R u4 Z1834 4) 34),Z5830,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7096,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3619,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1169 u21 21),Z5105,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R Z1893 u33 33),Z5866,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2664,Z7146,Z2664,Z2664⟩⟩,⟨⟨(R Z348 u69 69),Z3832,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u74 Z1349 74),Z5293,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6328,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2994,Z7488,Z2994,Z2994⟩⟩,⟨⟨(R Z644 u9 9),Z4308,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u85 Z1503 85),Z5547,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2287 112),Z6600,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3138,Z7631,Z3138,Z3138⟩⟩,⟨⟨Z936,Z4820,Z936,Z936⟩,⟨(R u96 Z1650 96),Z5735,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),Z6964,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3668,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1216 32),Z5156,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u118 Z1958 118),Z6048,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2774 118),Z7398,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z405 u68 68),Z3873,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u75 Z1389 75),Z5349,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2165,Z6380,Z2165,Z2165⟩,⟨Z3032,Z7521,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z703 74),Z4584,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1532 32),Z5586,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2331,(R (R Z6639 u55 55) u119 119),Z2331,Z2331⟩,⟨(R u118 Z3189 118),Z7720,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z988 u81 81),Z4877,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5760,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2468 48),(R (R Z7012 u55 55) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3455⟩⟩,⟨⟨⟨Z285,Z3710,Z285,Z285⟩,⟨(R Z1275 u9 9),Z5217,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2016,Z6100,Z2016,Z2016⟩,⟨(R u118 Z2878 118),Z7420,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u75 Z543 75),Z3977,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u32 Z1414 32),Z5379,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2219 75),Z6428,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3054,Z7550,Z3054,Z3054⟩⟩,⟨⟨(R u75 Z767 75),Z4729,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1575 32),Z5668,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2348,Z6708,Z2348,Z2348⟩,⟨Z3264,(R (R Z7783 u55 55) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z1030,Z4947,Z1030,Z1030⟩,⟨Z1812,Z5787,Z1812,Z1812⟩,⟨(R u112 Z2487 112),(R (R Z7078 u55 55) u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3510⟩⟩,⟨⟨⟨Z308,Z3771,Z308,Z308⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z6144,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,(R (R Z7464 u55 55) u119 119),Z2959,Z2959⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4132,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1452 96),Z5411,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6508,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3107,(R (R Z7601 u55 55) u119 119),Z3107,Z3107⟩⟩,⟨⟨Z894,Z4772,Z894,Z894⟩,⟨(R u96 Z1607 96),Z5702,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),Z6937,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3324,(R (R Z7814 u55 55) u119 119),Z3324,Z3324⟩⟩,⟨⟨(R (R Z1117 u21 21) u54 54),Z5064,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R (R Z1866 u68 68) u98 98),Z5836,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u113 Z2604 113),Z7101,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3635,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,Z5127,Z1180,Z1180⟩,⟨Z1899,Z5870,Z1899,Z1899⟩,⟨Z2672,Z7151,Z2672,Z2672⟩⟩,⟨⟨Z353,Z3849,Z353,Z353⟩,⟨Z1360,Z5305,Z1360,Z1360⟩,⟨Z2121,(R (R Z6336 u55 55) u119 119),Z2121,Z2121⟩,⟨Z2998,Z7494,Z2998,Z2998⟩⟩,⟨⟨Z660,Z4389,Z660,Z660⟩,⟨Z1508,Z5561,Z1508,Z1508⟩,⟨Z2310,Z6604,Z2310,Z2310⟩,⟨(R Z3152 u117 117),(R (R Z7701 u55 55) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4828,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1654 96),Z5741,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6983,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3395⟩⟩,⟨⟨⟨Z249,Z3677,Z249,Z249⟩,⟨(R u96 Z1229 96),Z5183,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u118 Z1970 118),Z6066,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2778 118),Z7404,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R u74 Z499 74),Z3877,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u75 Z1396 75),Z5359,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u74 Z2178 74),Z6392,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3041,(R (R Z7535 u55 55) u119 119),Z3041,Z3041⟩⟩,⟨⟨Z721,Z4625,Z721,Z721⟩,⟨(R u96 Z1546 96),Z5610,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2335,Z6650,Z2335,Z2335⟩,⟨Z3203,(R (R Z7729 u55 55) u119 119),Z3203,Z3203⟩⟩,⟨⟨(R u4 Z992 4),Z4902,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5772,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R (R Z7018 u55 55) u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3462⟩⟩,⟨⟨⟨Z291,Z3741,Z291,Z291⟩,⟨Z1281,Z5230,Z1281,Z1281⟩,⟨Z2025,Z6118,Z2025,Z2025⟩,⟨(R u113 Z2921 113),Z7437,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z547 75),Z3997,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u32 Z1424 32),Z5392,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2226,Z6442,Z2226,Z2226⟩,⟨Z3077,Z7555,Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4740,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1579 32),Z5681,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),Z6888,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7793 u55 55) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z1039 u68 68),Z5016,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1817,Z5815,Z1817,Z1817⟩,⟨(R u113 Z2509 113),Z7082,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3530⟩⟩,⟨⟨⟨Z316,Z3794,Z316,Z316⟩,⟨(R Z1330 u10 10),Z5264,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2064 112),Z6160,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7471,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z618,Z4164,Z618,Z618⟩,⟨Z1466,Z5417,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z6524,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3114,Z7606,Z3114,Z3114⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4778,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u32 Z1629 32),Z5707,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2390 112),Z6946,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,Z7821,Z3328,Z3328⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5069,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R (R Z1870 u68 68) u98 98),Z5852,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u113 Z2617 113),Z7119,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5078,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1879,Z5859,Z1879,Z1879⟩,⟨Z2647,Z7126,Z2647,Z2647⟩⟩,⟨⟨Z332,Z3823,Z332,Z332⟩,⟨(R u74 Z1339 74),Z5272,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2073 112),Z6300,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,Z7477,Z2984,Z2984⟩⟩,⟨⟨Z628,Z4197,Z628,Z628⟩,⟨(R Z1487 u21 21),Z5513,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u112 Z2274 112),Z6574,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3125,(R (R Z7614 u55 55) u119 119),Z3125,Z3125⟩⟩,⟨⟨Z927,Z4783,Z927,Z927⟩,⟨(R u96 Z1643 96),Z5716,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),Z6953,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3339,(R (R Z7839 u55 55) u119 119),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3644,(R u4 (R (R Z162 u2 2) u3 3) 4),(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨Z1201,Z5143,Z1201,Z1201⟩,⟨(R u34 Z1925 34),(R (R Z5938 u55 55) u119 119),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2677,Z7160,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z372 4),Z3861,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1373,Z5330,Z1373,Z1373⟩,⟨Z2136,Z6358,Z2136,Z2136⟩,⟨Z3018,Z7513,Z3018,Z3018⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4496,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1515,Z5571,Z1515,Z1515⟩,⟨Z2317,Z6619,Z2317,Z2317⟩,⟨Z3158,(R (R Z7708 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z971,Z4854,Z971,Z971⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5746,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),Z6991,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3436⟩⟩,⟨⟨⟨Z261,Z3697,Z261,Z261⟩,⟨(R u96 Z1241 96),Z5191,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1990,(R (R Z6085 u55 55) u119 119),Z1990,Z1990⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7410,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3884,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u75 Z1402 75),Z5369,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2197,Z6408,Z2197,Z2197⟩,⟨Z3046,(R (R Z7542 u55 55) u119 119),Z3046,Z3046⟩⟩,⟨⟨(R Z747 u11 11),Z4688,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1557 96),Z5635,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2341,Z6668,Z2341,Z2341⟩,⟨(R Z3236 u55 55),Z7773,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z1011,Z4911,Z1011,Z1011⟩,⟨Z1796,Z5779,Z1796,Z1796⟩,⟨(R u112 Z2479 112),(R (R Z7033 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3495⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3761,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1302 u81 81),Z5236,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2035 48),Z6135,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2933 113),Z7443,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z558 75),Z4025,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1432 32),Z5401,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,Z6448,Z2232,Z2232⟩,⟨Z3093,Z7566,Z3093,Z3093⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4757,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1600 96),Z5694,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),Z6895,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3317,Z7801,Z3317,Z3317⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5057,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u34 (R u4 Z1822 4) 34),Z5826,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7089,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z5097,Z1148,Z1148⟩,⟨Z1886,Z5863,Z1886,Z1886⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7141 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z345,Z3829,Z345,Z345⟩,⟨(R u74 Z1343 74),Z5286,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2084,Z6320,Z2084,Z2084⟩,⟨Z2990,(R (R Z7485 u55 55) u119 119),Z2990,Z2990⟩⟩,⟨⟨Z638,Z4236,Z638,Z638⟩,⟨(R u85 Z1500 85),Z5534,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2281 112),(R (R Z6588 u55 55) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3131 u57 57),(R (R Z7627 u55 55) u119 119),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z932 u81 81),Z4796,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1647 96),Z5730,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z6960,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3357,(R (R Z7850 u55 55) u119 119),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3661,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1210 32),Z5147,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z1948 u54 54),Z6032,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u49 Z2698 49),(R (R Z7169 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z400 u68 68),Z3868,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1382,Z5337,Z1382,Z1382⟩,⟨(R u34 Z2150 34),Z6372,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3029,(R (R Z7518 u55 55) u119 119),Z3029,Z3029⟩⟩,⟨⟨(R Z694 u10 10),Z4536,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1523 32),Z5581,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2328,Z6632,Z2328,Z2328⟩,⟨Z3181,Z7712,Z3181,Z3181⟩⟩,⟨⟨(R Z983 u81 81),Z4863,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5751,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u48 Z2462 48),Z7006,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3446⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3704,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1247 96),Z5203,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2007,Z6092,Z2007,Z2007⟩,⟨(R (R Z2864 u54 54) u55 55),Z7416,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3938,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u75 Z1406 75),Z5374,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2214 u11 11),Z6419,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3050,Z7546,Z3050,Z3050⟩⟩,⟨⟨(R u75 Z762 75),Z4705,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1561 96),Z5652,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2345,(R (R Z6696 u55 55) u119 119),Z2345,Z2345⟩,⟨Z3260,(R (R Z7778 u55 55) u119 119),Z3260,Z3260⟩⟩,⟨⟨Z1022,Z4926,Z1022,Z1022⟩,⟨Z1801,Z5784,Z1801,Z1801⟩,⟨(R u112 Z2483 112),Z7071,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3503⟩⟩,⟨⟨⟨Z302,Z3765,Z302,Z302⟩,⟨Z1307,Z5253,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z6139,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2939 113),Z7458,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4101,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1446 96),Z5408,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z6502,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3103,(R (R Z7584 u55 55) u119 119),Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4768,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1604 96),Z5698,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),Z6932,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3321,Z7807,Z3321,Z3321⟩⟩,⟨⟨Z1095,Z5061,Z1095,Z1095⟩,⟨Z1850,Z5831,Z1850,Z1850⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7098,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3620,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1170 u21 21) u55 55),Z5110,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R Z1894 u33 33),Z5867,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2669,(R (R Z7148 u55 55) u119 119),Z2669,Z2669⟩⟩,⟨⟨(R Z349 u69 69),Z3842,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u74 Z1350 74),Z5298,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6333 u55 55) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2995,Z7490,Z2995,Z2995⟩⟩,⟨⟨Z647,Z4333,Z647,Z647⟩,⟨Z1504,Z5548,Z1504,Z1504⟩,⟨Z2295,Z6601,Z2295,Z2295⟩,⟨Z3141,Z7697,Z3141,Z3141⟩⟩,⟨⟨Z941,Z4823,Z941,Z941⟩,⟨(R u96 Z1651 96),Z5736,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),(R (R Z6967 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3670,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1218 32),Z5160,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1959,Z6050,Z1959,Z1959⟩,⟨(R u118 Z2775 118),Z7400,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u74 Z496 74),Z3874,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1390,Z5353,Z1390,Z1390⟩,⟨(R u74 Z2166 74),(R (R Z6386 u55 55) u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3034,Z7531,Z3034,Z3034⟩⟩,⟨⟨(R u74 Z704 74),Z4588,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1533 32),Z5588,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2332,(R (R Z6640 u55 55) u119 119),Z2332,Z2332⟩,⟨Z3190,Z7721,Z3190,Z3190⟩⟩,⟨⟨Z989,Z4880,Z989,Z989⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5764,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u48 Z2471 48),Z7013,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3456⟩⟩,⟨⟨⟨Z286,Z3716,Z286,Z286⟩,⟨(R (R Z1278 u9 9) u57 57),Z5224,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2018,Z6110,Z2018,Z2018⟩,⟨(R u118 Z2879 118),Z7421,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3981,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1418 32),Z5380,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2223,(R (R Z6434 u55 55) u119 119),Z2223,Z2223⟩,⟨Z3056,Z7551,Z3056,Z3056⟩⟩,⟨⟨(R u75 Z768 75),Z4732,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1576 32),Z5669,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2349 48),Z6712,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7784,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1036 u68 68),Z4971,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1813,Z5788,Z1813,Z1813⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z7079,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3512⟩⟩,⟨⟨⟨Z309,Z3773,Z309,Z309⟩,⟨Z1322,Z5260,Z1322,Z1322⟩,⟨(R u48 Z2050 48),Z6146,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,Z7466,Z2962,Z2962⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4148,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1456 96),Z5413,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6512,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,Z7602,Z3108,Z3108⟩⟩,⟨⟨(R Z905 u50 50),Z4773,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1608 96),Z5704,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),Z6939,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3325,Z7815,Z3325,Z3325⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5065,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R (R Z1867 u68 68) u98 98),Z5837,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨(R u113 Z2605 113),(R (R Z7103 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3637,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u85 Z1185 85),Z5133,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5871,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2673,Z7152,Z2673,Z2673⟩⟩,⟨⟨(R u4 Z354 4),Z3854,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1362,Z5306,Z1362,Z1362⟩,⟨(R Z2131 u73 73),Z6342,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z2999,Z7495,Z2999,Z2999⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4401,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u85 Z1509 85),Z5562,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2312,Z6605,Z2312,Z2312⟩,⟨(R Z3153 u117 117),Z7702,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4839,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1655 96),Z5742,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z6984,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3397⟩⟩,⟨⟨⟨Z250,Z3679,Z250,Z250⟩,⟨(R u96 Z1232 96),Z5184,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1972 u98 98),Z6070,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 Z2779 118),Z7405,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u74 Z500 74),Z3878,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1397,Z5360,Z1397,Z1397⟩,⟨(R u74 Z2181 74),Z6396,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3042,Z7536,Z3042,Z3042⟩⟩,⟨⟨Z724,Z4629,Z724,Z724⟩,⟨(R u96 Z1547 96),Z5614,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2336,Z6652,Z2336,Z2336⟩,⟨Z3207,Z7730,Z3207,Z3207⟩⟩,⟨⟨Z993,Z4903,Z993,Z993⟩,⟨(R (R Z1787 u3 3) u33 33),Z5773,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2475 112),(R (R Z7023 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3465⟩⟩,⟨⟨⟨Z292,Z3756,Z292,Z292⟩,⟨Z1284,Z5231,Z1284,Z1284⟩,⟨(R Z2027 u119 119),Z6119,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u113 Z2924 113),Z7438,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u75 Z548 75),Z4005,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1425 32),Z5393,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2228 75),Z6444,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3078,(R (R Z7561 u55 55) u119 119),Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4746,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1580 32),Z5684,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),Z6890,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7794,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z1040 u68 68),Z5020,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨(R u113 Z2512 113),Z7084,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3531⟩⟩,⟨⟨⟨Z320,Z3799,Z320,Z320⟩,⟨Z1335,Z5265,Z1335,Z1335⟩,⟨(R u112 Z2065 112),Z6166,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7472,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z620,Z4168,Z620,Z620⟩,⟨Z1472,Z5459,Z1472,Z1472⟩,⟨(R u48 Z2260 48),Z6528,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3115,(R (R Z7608 u55 55) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z920,Z4779,Z920,Z920⟩,⟨(R u32 Z1632 32),Z5712,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2399,Z6948,Z2399,Z2399⟩,⟨Z3331,(R (R Z7827 u55 55) u119 119),Z3331,Z3331⟩⟩,⟨⟨(R u85 Z1126 85),Z5070,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,⟨(R Z2626 u119 119),Z7120,(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33058 ok33058)
