import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s33213 : Store4 := (node (node (node (node (node (node (lf 1597579) (lf 3424585) (lf 1597579) (lf 1597579)) (node (lf 1071961176664227982) (lf 7527172396562072010796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 11141390374) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574827) (lf 1107970178647539732) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113811198828687) (lf 3211639) (lf 113811198828687) (lf 113811198828687)) (node (lf 11585104751533025091610) (lf 8043618185729653817398) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1098999269854716114) (lf 1157552660871446598) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827109511283) (lf 9002893898167406329882) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 120407194837147) (lf 1080983770423492698) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105533) (lf 9298239989218691383372) (lf 2105533) (lf 2105533)) (node (lf 138003676356763) (lf 134149546344456) (lf 138003676356763) (lf 138003676356763)) (node (lf 8389615677) (lf 1044942872669356074) (lf 8389615677) (lf 8389615677))) (node (node (lf 161631833538599) (lf 9372080982320913285148) (lf 161631833538599) (lf 161631833538599)) (node (lf 7969930299079227113608) (lf 1157516373094875148) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1810593) (lf 9002902897670079692812) (lf 1810593) (lf 1810593)) (node (lf 3490065) (lf 8560235113882099269700) (lf 3490065) (lf 3490065)))) (node (node (node (lf 109962438246537) (lf 3293523) (lf 109962438246537) (lf 109962438246537)) (node (lf 16174686381) (lf 8855401020266358947884) (lf 16174686381) (lf 16174686381)) (node (lf 5436448785) (lf 141300532297770) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788374734) (lf 14093533204) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 79724190736521) (lf 3416479) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094009373) (lf 8043708259921224646714) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631495) (lf 1157555960211685458) (lf 122609976631495) (lf 122609976631495)) (node (lf 136356019486902) (lf 1107976775717437478) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 85837127663781805736280076) (lf 8043618164838932889616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 178126521434181) (lf 9150666041026793046100) (lf 178126521434181) (lf 178126521434181)) (node (lf 8389369941) (lf 6124958620587021942796) (lf 8389369941) (lf 8389369941)) (node (lf 69826975227967) (lf 1108013059601661994) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11342766217) (lf 8855419026968287068190) (lf 11342766217) (lf 11342766217)) (node (lf 129206375243915) (lf 141296773791758) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443547845) (lf 1098956382188765198) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 9076870052035007725642) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1207006484530167821) (lf 3514795) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1396180759832092710) (lf 9371783754641110941742) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 63227757764691) (lf 17248632906) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153054011328954544) (lf 1098993765584617492) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 5704491029) (lf 954870333855924252) (lf 5704491029) (lf 5704491029)) (node (lf 4228341807) (lf 7822338331533634011208) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 5239505895649074839560) (lf 8120901657) (lf 8120901657)) (node (lf 9445854497302812360920) (lf 9002893904764476096550) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86441664369572614550798350) (lf 9372026936926361485336) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118211393167559) (lf 9298276037806919712880) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376087631) (lf 7231817308207136849932) (lf 6376087631) (lf 6376087631)) (node (lf 1056881) (lf 115462009143366) (lf 1056881) (lf 1056881))) (node (node (lf 1417261) (lf 9298059825442386935848) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 1157560353694859278) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789159081) (lf 9529802766) (lf 132506789159081) (lf 132506789159081)) (lf 3391789))) (node (node (node (lf 25840603766799) (lf 3342701) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 9298239972726016966702) (lf 12416639157) (lf 12416639157)) (node (lf 64327135158341) (lf 1157536168062566468) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681428) (lf 1098962979258712090) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10330573028833030774792) (lf 918844288233209928) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 17114325151) (lf 9371927884122838220872) (lf 17114325151) (lf 17114325151)) (node (lf 52232909840411) (lf 8559982879317617229832) (lf 52232909840411) (lf 52232909840411)) (node (lf 114248139091603013227069530) (lf 9003056034351061729318) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 1319065) (lf 9297996768450533867548) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877768) (lf 141296371318792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 14966972575) (lf 108861046964236) (lf 14966972575) (lf 14966972575)) (node (lf 3178761) (lf 137453047332946) (lf 3178761) (lf 3178761))) (node (node (lf 61027123585067) (lf 9371927866530652176424) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556295) (lf 10805788698) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255266859) (lf 7748515294555805351950) (lf 8255266859) (lf 8255266859)) (lf 3440961)))) (node (node (node (node (lf 40133852274697) (lf 3162443) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703087) (lf 9371846803936382615596) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 1157536166049300518) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438094895) (lf 891803990382395412) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927837191354318991) (lf 3408249) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451705696443) (lf 9298239977124063477814) (lf 137451705696443) (lf 137451705696443)) (node (lf 1761367) (lf 1157560357452955718) (lf 1761367) (lf 1761367)) (node (lf 69826975260759) (lf 9002902905366661087258) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 120409073901723) (lf 6862891436130552741904) (lf 120409073901723) (lf 120409073901723)) (node (lf 1450145) (lf 9372081008709192351820) (lf 1450145) (lf 1450145)) (node (lf 138003407790235) (lf 7748515291257270468616) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 1126008766681628714) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12215189671) (lf 7379481342685233922078) (lf 12215189671) (lf 12215189671)) (node (lf 8560262142083443753096) (lf 882794047046451212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2105553) (lf 9076743917160580661260) (lf 2105553) (lf 2105553)) (node (lf 3424537) (lf 9003056050843736145988) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13624254603) (lf 3490133) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 9371927868729675431980) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 141303216980010) (lf 14027448525) (lf 14027448525)) (node (lf 1144045712696787118) (lf 16509747220) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 97316510998665) (lf 3539325) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107373) (lf 8855392020763685584954) (lf 12685107373) (lf 12685107373)) (node (lf 14430134471) (lf 1157562557281550418) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393817) (lf 111061815083046) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 846764701413228684) (lf 9371864802941729341456) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 125908377215173) (lf 9372081013107238862932) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389369885) (lf 7748272099076415275020) (lf 8389369885) (lf 8389369885)) (node (lf 115457138711701987074490430) (lf 1126030756914511914) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104447402121) (lf 9150666011339979096094) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634004080183119200394) (lf 747686058359308302) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 7305604285601620901902) (lf 66528037642313) (lf 66528037642313)) (lf 3227943))) (node (node (node (lf 112710479093899) (lf 3228003) (lf 112710479093899) (lf 112710479093899)) (node (lf 16577454263) (lf 7600977388355065577518) (lf 16577454263) (lf 16577454263)) (node (lf 7718215763) (lf 15570108449) (lf 7718215763) (lf 7718215763)) (node (lf 8255365235) (lf 91269800181786) (lf 8255365235) (lf 8255365235))) (node (node (lf 46732801187861) (lf 981891931754414110) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309023) (lf 9371864833728054919240) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 7305541231908302716936) (lf 14564384921) (lf 14564384921)) (node (lf 9445854496202495295672) (lf 8560181054193896308774) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14966579355) (lf 9297870667660967264284) (lf 14966579355) (lf 14966579355)) (node (lf 117661570228418) (lf 17247322145) (lf 117661570228418) (lf 117661570228418)) (node (lf 6376054815) (lf 91268860657676) (lf 6376054815) (lf 6376054815)) (node (lf 2105585) (lf 135253218738246) (lf 2105585) (lf 2105585))) (node (node (lf 3020251149) (lf 9371864816135868874792) (lf 3020251149) (lf 3020251149)) (node (lf 121509793800333) (lf 1318932) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992018976014504) (lf 1071934784022069262) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424565))) (node (node (node (lf 1215997190170869775) (lf 3309935) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416622761) (lf 8043618184630142189620) (lf 12416622761) (lf 12416622761)) (node (lf 64327135043605) (lf 1157540566109143108) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 108861986488346) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 1056831) (lf 9298276015816687157320) (lf 1056831) (lf 1056831)) (node (lf 67626072694811) (lf 882780298319052808) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204713140443) (lf 9224471006431507546150) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 15369412777) (lf 9298077833243826683932) (lf 15369412777) (lf 15369412777)) (node (lf 128106595147973) (lf 1157536164036034568) (lf 128106595147973) (lf 128106595147973)) (node (lf 761937) (lf 130851279847436) (lf 761937) (lf 761937)) (node (lf 3195149) (lf 137454523727976) (lf 3195149) (lf 3195149))) (node (node (lf 97318524477583) (lf 9372062974519473537064) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556239) (lf 1157532866709061658) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250187) (lf 7748524301755060109326) (lf 16846250187) (lf 16846250187)) (lf 3547567)))) (node (node (node (node (lf 1188989886728962057) (lf 3293515) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7583703081) (lf 8855355984270085161004) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 1157555957258895398) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503584176538449985582) (lf 1107976775717404692) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 26939175854093) (lf 3506553) (lf 26939175854093) (lf 26939175854093)) (node (lf 137451705688218) (lf 8043681238323460374586) (lf 137451705688218) (lf 137451705688218)) (node (lf 65427317907539) (lf 1157555959674814538) (lf 65427317907539) (lf 65427317907539)) (node (lf 13798732086666477846582) (lf 9076743924857162055706) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 981886983952629915) (lf 7379409277394614468624) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1614019) (lf 9371909873022863589454) (lf 1614019) (lf 1614019)) (node (lf 9224371956933029609626) (lf 8560199052099731406856) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606779068) (lf 1098989367538040874) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 57727112241161) (lf 8855274911780210950174) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486246156383649867) (lf 945844441829752844) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 23757471850) (lf 747675606019375118) (lf 23757471850) (lf 23757471850)) (node (lf 3375389) (lf 9224471022924181962820) (lf 3375389) (lf 3375389)))) (node (node (node (lf 909811796654784651) (lf 3490139) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16443187381) (lf 9298276000423524368428) (lf 16443187381) (lf 16443187381)) (node (lf 14027432137) (lf 13153894433) (lf 14027432137) (lf 14027432137)) (node (lf 7584161873) (lf 1044942872669356052) (lf 7584161873) (lf 7584161873))) (node (node (lf 7674638256168252850312) (lf 3506559) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058205) (lf 9298140900131284402234) (lf 12685058205) (lf 12685058205)) (node (lf 16577650887) (lf 1157562558757945448) (lf 16577650887) (lf 16577650887)) (node (lf 66528306077753) (lf 134151559610406) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 990895282853224588) (lf 6862891440528599253016) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1026937276964839618) (lf 9298276023513268551766) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 14832853149) (lf 747674506507747340) (lf 14832853149) (lf 14832853149)) (node (lf 140204310388927) (lf 111063828348996) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15637881001) (lf 8043618178033072422952) (lf 15637881001) (lf 15637881001)) (node (lf 5436448843) (lf 882794047180668942) (lf 5436448843) (lf 5436448843)) (node (lf 1621361844068098120) (lf 91268994875406) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3457321))) (node (node (node (lf 112711552868493) (lf 3178857) (lf 112711552868493) (lf 112711552868493)) (node (lf 3825655833) (lf 8855364992568851546158) (lf 3825655833) (lf 3825655833)) (node (lf 7718264915) (lf 17248927854) (lf 7718264915) (lf 7718264915)) (node (lf 68727597867123) (lf 7748380193164053757978) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429905055) (lf 927848737299611694) (lf 14429905055) (lf 14429905055)) (node (lf 12819325111) (lf 7896161336625625464904) (lf 12819325111) (lf 12819325111)) (node (lf 16711885001) (lf 9002641686692668473352) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979451) (lf 7748542329347709157414) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 8191210140627843104910) (lf 9371720694350722990108) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259987013) (lf 141303216980001) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070935) (lf 8560036924712169029644) (lf 14967070935) (lf 14967070935)) (node (lf 3318163) (lf 130855440597066) (lf 3318163) (lf 3318163))) (node (node (lf 103365905588364) (lf 8855392010868080934952) (lf 103365905588364) (lf 103365905588364)) (node (lf 990906280989769868) (lf 141301337702420) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 909419) (lf 111060204470286) (lf 909419) (lf 909419)) (lf 3391803))) (node (node (node (lf 96216999387275) (lf 3441009) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622825) (lf 8855364995867386429492) (lf 16711622825) (lf 16711622825)) (node (lf 134704738771155) (lf 1157559257807093828) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461525) (lf 130852219371546) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959660571) (lf 1144026468625399884) (lf 3959660571) (lf 3959660571)) (node (lf 1564861) (lf 9150512914241415659596) (lf 1564861) (lf 1564861)) (node (lf 138003542139091) (lf 1107960283043020808) (lf 138003542139091) (lf 138003542139091)) (node (lf 1144052860663447738) (lf 13556596778) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 15302230184) (lf 8855401011470265925660) (lf 15302230184) (lf 15302230184)) (node (lf 128107668906183) (lf 1157555955245629448) (lf 128107668906183) (lf 128107668906183)) (node (lf 1827037) (lf 7305793435686459179020) (lf 1827037) (lf 1827037)) (node (lf 3162383) (lf 135256305746036) (lf 3162383) (lf 3162383))) (node (node (lf 131404458746023) (lf 8855220876281263800364) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929432590) (lf 945844442769276954) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389533741) (lf 8560235084195285319694) (lf 8389533741) (lf 8389533741)) (lf 3293509)))) (node (node (node (node (lf 110512261177481) (lf 3490127) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702673) (lf 8855364991469339918380) (lf 11879702673) (lf 11879702673)) (node (lf 7583965263) (lf 1157562554328760358) (lf 7583965263) (lf 7583965263)) (node (lf 140203773485263) (lf 134148203560980) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 82209907356971112272592904) (lf 3244411) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4094124061) (lf 8043699252721969889338) (lf 4094124061) (lf 4094124061)) (node (lf 14564384979) (lf 1044950569250865185) (lf 14564384979) (lf 14564384979)) (node (lf 140204444672183) (lf 909818389160345638) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 33537051025429) (lf 9297933711458680799248) (lf 33537051025429) (lf 33537051025429)) (node (lf 1613893) (lf 9298276019115222040654) (lf 1613893) (lf 1613893)) (node (lf 6241869909) (lf 8560235080896750436360) (lf 6241869909) (lf 6241869909)) (node (lf 69827243728991) (lf 1071972167417741354) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 89464347826477860678582280) (lf 7600959365160463040542) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129206509478091) (lf 1157555955514064908) (lf 129206509478091) (lf 129206509478091)) (node (lf 15705342146) (lf 909805195020632078) (lf 15705342146) (lf 15705342146)) (node (lf 3522845) (lf 8781596043866528170054) (lf 3522845) (lf 3522845)))) (node (node (node (lf 42334217707533) (lf 3408225) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424767508519) (lf 9150404811357684154414) (lf 65424767508519) (lf 65424767508519)) (node (lf 14027399313) (lf 17248600134) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 1098987168514752532) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 679963) (lf 927848735286345744) (lf 679963) (lf 679963)) (node (lf 16980091037) (lf 9372026955618059157562) (lf 16980091037) (lf 16980091037)) (node (lf 8120901717) (lf 1157562559160598638) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 7453367402570055188518) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52231030431771) (lf 7600842268271616311320) (lf 52231030431771) (lf 52231030431771)) (node (lf 1468220762757857351) (lf 9372026973210245202010) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16980353229) (lf 1071933684510261260) (lf 16980353229) (lf 16980353229)) (node (lf 2105473) (lf 134153572876356) (lf 2105473) (lf 2105473))) (node (node (lf 10994736881380318609451) (lf 7600959370658021179432) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 5167996941) (lf 945833995731091470) (lf 5167996941) (lf 5167996941)) (node (lf 132506789388489) (lf 7748380186566983991310) (lf 132506789388489) (lf 132506789388489)) (lf 3195179))) (node (node (node (lf 918828891648401546) (lf 3342697) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825541145) (lf 9150548926545760272430) (lf 3825541145) (lf 3825541145)) (node (lf 117661972979906) (lf 17249026170) (lf 117661972979906) (lf 117661972979906)) (node (lf 68727329415221) (lf 10335109146) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14362787992) (lf 1144021519950659638) (lf 14362787992) (lf 14362787992)) (node (lf 12819292319) (lf 8855401035659521736776) (lf 12819292319) (lf 12819292319)) (node (lf 51133398278219) (lf 945830694041583624) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243696219) (lf 8560235097389424853030) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 270361) (lf 7600896313666168111132) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 137449759055994) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038159) (lf 9395585036) (lf 14967038159) (lf 14967038159)) (node (lf 3482023) (lf 127557442535506) (lf 3482023) (lf 3482023))) (node (node (lf 61026184060971) (lf 9150548923247225389096) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523139655) (lf 141303753916436) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255299691) (lf 134149948997646) (lf 8255299691) (lf 8255299691)) (lf 3522875))) (node (node (node (lf 113811198713999) (lf 3539313) (lf 113811198713999) (lf 113811198713999)) (node (lf 67624059232283) (lf 9150666023434607001652) (lf 67624059232283) (lf 67624059232283)) (node (lf 134704738771141) (lf 945864784204152902) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982617780) (lf 7305793443383040573466) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 6107160603) (lf 1117005970372755534) (lf 6107160603) (lf 6107160603)) (node (lf 2105535) (lf 9298122895628379537484) (lf 2105535) (lf 2105535)) (node (lf 122610245066955) (lf 111059801817096) (lf 122610245066955) (lf 122610245066955)) (node (lf 2072701) (lf 16375513130) (lf 2072701) (lf 2072701))) (node (node (lf 30239724216359) (lf 9371927859933582409756) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906181) (lf 1157503178955145228) (lf 128107668906181) (lf 128107668906181)) (node (lf 1826977) (lf 9076680866765797359628) (lf 1826977) (lf 1826977)) (node (lf 3326223) (lf 8560181070686570725444) (lf 3326223) (lf 3326223))) (node (node (lf 1071961176731410598) (lf 7527109346167288709164) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 114912858267791) (lf 1157555956453589018) (lf 114912858267791) (lf 114912858267791)) (node (lf 1639378441600843820) (lf 84665214124052) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3227975))))) (node (node (node (node (node (lf 1589386) (lf 3457353) (lf 1589386) (lf 1589386)) (node (lf 3288719405) (lf 8855337969871575646252) (lf 3288719405) (lf 3288719405)) (node (lf 131406606491847) (lf 17248337958) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826572574799) (lf 91262283989012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 783713206245908618) (lf 3252619) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 138001394393243) (lf 9371864823832450269238) (lf 138001394393243) (lf 138001394393243)) (node (lf 1098997070630109380) (lf 1071965573770756166) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827109511255) (lf 9076680874462378754074) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 120409073885339) (lf 1135039060579942512) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515697) (lf 9372026965513663807564) (lf 1515697) (lf 1515697)) (node (lf 138003407855819) (lf 135249057988616) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389566557) (lf 1071964470836232234) (lf 8389566557) (lf 8389566557))) (node (node (lf 100617059377319) (lf 6862963501421172195358) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560226109437932765320) (lf 141296639754252) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1777873) (lf 8560235083095773691916) (lf 1777873) (lf 1777873)) (node (lf 3522833) (lf 8781596042767016542276) (lf 3522833) (lf 3522833)))) (node (node (node (lf 109962438312073) (lf 3391829) (lf 109962438312073) (lf 109962438312073)) (node (lf 11879653521) (lf 9371909854331165917228) (lf 11879653521) (lf 11879653521)) (node (lf 7583965257) (lf 141300800765994) (lf 7583965257) (lf 7583965257)) (node (lf 1144046262788374702) (lf 15570108436) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 97316511015053) (lf 3441021) (lf 97316511015053) (lf 97316511015053)) (node (lf 8389107757) (lf 8855364999165921312826) (lf 8389107757) (lf 8389107757)) (node (lf 135804653068499) (lf 1098993765584617505) (lf 135804653068499) (lf 135804653068499)) (node (lf 139654554370230) (lf 1125991174495354918) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 85837127663781805736230924) (lf 7527172381168909221904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 178126521466949) (lf 9298239993616737894484) (lf 178126521466949) (lf 178126521466949)) (node (lf 6241820701) (lf 78074720927756) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186634747998) (lf 1126027458379579434) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 15637749927) (lf 9150566932148176764958) (lf 15637749927) (lf 15637749927)) (node (lf 120410416439435) (lf 693632410155433998) (lf 120410416439435) (lf 120410416439435)) (node (lf 2007269) (lf 6125012664882062114830) (lf 2007269) (lf 2007269)) (node (lf 3522847) (lf 8781695129655400267858) (lf 3522847) (lf 3522847)))) (node (node (node (lf 95117487743115) (lf 3539297) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416639143) (lf 7600959373956556062766) (lf 12416639143) (lf 12416639143)) (node (lf 5839167571) (lf 14093533217) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 1108000964973576212) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704687637) (lf 900827138461597726) (lf 5704687637) (lf 5704687637)) (node (lf 4228341791) (lf 8855355999663247949896) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 630578715964833800) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360888) (lf 9076680881059448520742) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10551960982613844549646) (lf 9372080980121890029592) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 963883583378350274) (lf 9372063014101892137072) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 8523604059) (lf 7305604284502109274124) (lf 8523604059) (lf 8523604059)) (node (lf 2105599) (lf 127556637229126) (lf 2105599) (lf 2105599))) (node (node (lf 3288703019) (lf 9371846801737359360040) (lf 3288703019) (lf 3288703019)) (node (lf 121509793849541) (lf 1157562552718147598) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835670185) (lf 882783596853936142) (lf 136904835670185) (lf 136904835670185)) (lf 3359023))) (node (node (node (lf 43432789811215) (lf 3211631) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 9372026949020989390894) (lf 12416639145) (lf 12416639145)) (node (lf 46734814781461) (lf 945863679390810145) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250681396) (lf 1107970178647670810) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 84628054252200188107194376) (lf 927851487487967304) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9371806279240076607646) (lf 9150666034429723279432) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 67626341195803) (lf 91268592222216) (lf 67626341195803) (lf 67626341195803)) (node (lf 114248065300118170422165562) (lf 9076870032243798425638) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1319057) (lf 9371783744745506291740) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485861384) (lf 10805641224) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 17114587295) (lf 111060070252556) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 130857453863016) (lf 3211529) (lf 3211529))) (node (node (lf 61026049810447) (lf 9298239969427482083368) (lf 61026049810447) (lf 61026049810447)) (node (lf 43435743043599) (lf 17248239642) (lf 43435743043599) (lf 43435743043599)) (node (lf 7181262891) (lf 8560172033800502018062) (lf 7181262891) (lf 7181262891)) (lf 3473729)))) (node (node (node (node (lf 40134926016521) (lf 3195211) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288703017) (lf 7600977387255553949740) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 1157540564095877158) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503584177088541573198) (lf 945847186716147732) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 927837191354310794) (lf 3424633) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1126004373065261210) (lf 9372026953419035902006) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426915254355) (lf 1157562556476244038) (lf 65426915254355) (lf 65426915254355)) (node (lf 65428660084791) (lf 8560235090792355086362) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 120409073868939) (lf 8043483056850111528976) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105521) (lf 8855392031758801862734) (lf 2105521) (lf 2105521)) (node (lf 9224371956933029675210) (lf 7748524298456525225992) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245757) (lf 945866977925742634) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12215238823) (lf 8043564129339985739806) (lf 12215238823) (lf 12215238823)) (node (lf 1663051) (lf 1157532865769537548) (lf 1663051) (lf 1663051)) (node (lf 1712289) (lf 9003083041655174840332) (lf 1712289) (lf 1712289)) (node (lf 3473689) (lf 9076843027138708570180) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10403045515) (lf 3539285) (lf 10403045515) (lf 10403045515)) (node (lf 1387141674337476628) (lf 9150666019036560490540) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14027448521) (lf 141303619682346) (lf 14027448521) (lf 14027448521)) (node (lf 1974385) (lf 16778215444) (lf 1974385) (lf 1974385))) (node (node (lf 114908697043081) (lf 3359103) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685107357) (lf 8855401027962940342330) (lf 12685107357) (lf 12685107357)) (node (lf 16577650899) (lf 1157555961688080488) (lf 16577650899) (lf 16577650899)) (node (lf 66528440295513) (lf 115459861659686) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 990879889489084556) (lf 9298239956233342550032) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 954875284611965122) (lf 8855419057754612645974) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14832853205) (lf 8559928838321111941132) (lf 14832853205) (lf 14832853205)) (node (lf 140204578889967) (lf 1108019656671526954) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11879653513) (lf 9298239963929923944478) (lf 11879653513) (lf 11879653513)) (node (lf 8634058123378647646346) (lf 1157516373229092878) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528037642281) (lf 8559982882616152113166) (lf 66528037642281) (lf 66528037642281)) (lf 3309863))) (node (node (node (lf 112711552835723) (lf 3260771) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577388711) (lf 8043699246124900122670) (lf 16577388711) (lf 16577388711)) (node (lf 63228026216531) (lf 15570575464) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 7231871359099246788634) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282224793) (lf 954870334661230632) (lf 12282224793) (lf 12282224793)) (node (lf 4228243487) (lf 8855365006862502707272) (lf 4228243487) (lf 4228243487)) (node (lf 14564368585) (lf 7453115184498247565320) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 8781541983078813581350) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 9371657643955939688476) (lf 105014032031887) (lf 105014032031887)) (node (lf 1646665) (lf 141300398063649) (lf 1646665) (lf 1646665)) (node (lf 8523604047) (lf 7231871351402665394188) (lf 8523604047) (lf 8523604047)) (node (lf 3187075) (lf 137452242026566) (lf 3187075) (lf 3187075))) (node (node (lf 11068316686594672508940) (lf 8855364989270316662824) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 990906280989769924) (lf 2105364) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1117020815994978472) (lf 1107963581577904142) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359031))) (node (node (node (lf 1216014782356914191) (lf 3342703) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12416622745) (lf 7527172400960118521908) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400632852) (lf 1157552660737228868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028021) (lf 111061009776666) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 2080612379) (lf 927853686511222860) (lf 2080612379) (lf 2080612379)) (node (lf 499761) (lf 9372062992111659581512) (lf 499761) (lf 499761)) (node (lf 67626072629275) (lf 909801896485928968) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578791643) (lf 9224480013630762303526) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 15369412781) (lf 9371864809538799108124) (lf 15369412781) (lf 15369412781)) (node (lf 110514274869385) (lf 1157540562082611208) (lf 110514274869385) (lf 110514274869385)) (node (lf 729169) (lf 134149814779916) (lf 729169) (lf 729169)) (node (lf 3244301) (lf 134156391448686) (lf 3244301) (lf 3244301))) (node (node (lf 131403519221927) (lf 9372080988917983051816) (lf 131403519221927) (lf 131403519221927)) (node (lf 61029271330887) (lf 891801247240732698) (lf 61029271330887) (lf 61029271330887)) (node (lf 137454927306954) (lf 8560181040999756775438) (lf 137454927306954) (lf 137454927306954)) (lf 3178821)))) (node (node (node (node (lf 9740205152083657228297) (lf 3342667) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 7583703057) (lf 9150503889449974857772) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 1098969576328445985) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 344084) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361898509) (lf 3539321) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548349) (lf 8855337977568157040698) (lf 1548349) (lf 1548349)) (node (lf 65426781003847) (lf 1157559258209747018) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798705064518622036022) (lf 11140415526) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 981886983818403978) (lf 7526983229984559317008) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1630403) (lf 9150666037728258162766) (lf 1630403) (lf 1630403)) (node (lf 9224362949183415074970) (lf 9002920909869565952008) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153060609204125884) (lf 1107996566926999594) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 57728185999369) (lf 9150422816960100646942) (lf 57728185999369) (lf 57728185999369)) (node (lf 1486246157188956235) (lf 1157540562351046668) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1925349) (lf 9529622542) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 9224480030123436720196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1155085) (lf 3539291) (lf 1155085) (lf 1155085)) (node (lf 16443220149) (lf 9372080991117006307372) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 13154656324) (lf 16174948557) (lf 16174948557)) (node (lf 7584161841) (lf 1098986069003108372) (lf 7584161841) (lf 7584161841))) (node (node (lf 7674638256168252833928) (lf 3539327) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16980091061) (lf 9371927876426256826426) (lf 16980091061) (lf 16980091061)) (node (lf 9076798002144061571270) (lf 1099009158747635745) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950943320) (lf 135251071254566) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1302559) (lf 8043483061248158040088) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 9372081014206750490710) (lf 1630279) (lf 1630279)) (node (lf 14832804045) (lf 9395404812) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 115461874925636) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15637749897) (lf 9297996775047603634216) (lf 15637749897) (lf 15637749897)) (node (lf 5167996997) (lf 1157532865903755278) (lf 5167996997) (lf 5167996997)) (node (lf 1621361844068098088) (lf 7231871352502177021966) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3506473))) (node (node (node (lf 112711552966797) (lf 3211625) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639543) (lf 9150512897748741242926) (lf 8120639543) (lf 8120639543)) (node (lf 12470512453668972429395) (lf 17248977012) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 66528306159701) (lf 8560036932408750424090) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12215107736) (lf 954870335063883822) (lf 12215107736) (lf 12215107736)) (node (lf 12819325103) (lf 8855392028460266979400) (lf 12819325103) (lf 12819325103)) (node (lf 14564270233) (lf 78074452492296) (lf 14564270233) (lf 14564270233)) (node (lf 68727732068443) (lf 8560199068592405823526) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 1318945) (lf 6715398554930970476572) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 141303619682337) (lf 40136939708425) (lf 40136939708425)) (node (lf 14967070927) (lf 8781397853597086302220) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 134153975529546) (lf 3350935) (lf 3350935))) (node (node (lf 1433647) (lf 9150539916047970631720) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 141302814277652) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1007723) (lf 115458251046926) (lf 1007723) (lf 1007723)) (lf 3440955))) (node (node (node (lf 113809185431691) (lf 3457393) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622809) (lf 9298086853637220974644) (lf 16711622809) (lf 16711622809)) (node (lf 121510330785989) (lf 1157560357318737988) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664330421) (lf 134150754304026) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6107144219) (lf 954876383787122766) (lf 6107144219) (lf 6107144219)) (node (lf 1564857) (lf 9298086866831360507980) (lf 1564857) (lf 1564857)) (node (lf 121510733439131) (lf 1125974681820938248) (lf 121510733439131) (lf 121510733439131)) (node (lf 1144052860663316666) (lf 14093533226) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 15302295720) (lf 8855419025868775440412) (lf 15302295720) (lf 15302295720)) (node (lf 128106595147913) (lf 1157559253780561928) (lf 128106595147913) (lf 128106595147913)) (node (lf 1827033) (lf 7748515293456293724172) (lf 1827033) (lf 1827033)) (node (lf 3211535) (lf 137455329034356) (lf 3211535) (lf 3211535))) (node (node (lf 131403384938639) (lf 9297942734051098345516) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858300615) (lf 1157540563290570778) (lf 114912858300615) (lf 114912858300615)) (node (lf 7583932461) (lf 8781596013080202592270) (lf 7583932461) (lf 7583932461)) (lf 3342661)))) (node (node (node (node (lf 110512261243017) (lf 3162451) (lf 110512261243017) (lf 110512261243017)) (node (lf 16174686383) (lf 9298086849239174463532) (lf 16174686383) (lf 16174686383)) (node (lf 5436465169) (lf 1318954) (lf 5436465169) (lf 5436465169)) (node (lf 140203773485231) (lf 13153894420) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 82209907429036952849072140) (lf 3277179) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8389107771) (lf 8855355991966666555450) (lf 8389107771) (lf 8389107771)) (node (lf 135804250415303) (lf 1044950573076250706) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204310192311) (lf 945847186716180518) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237069845) (lf 7379481334988652527632) (lf 51129237069845) (lf 51129237069845)) (node (lf 46734412161093) (lf 9372062995410194464846) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241869901) (lf 8781596009781667708936) (lf 6241869901) (lf 6241869901)) (node (lf 69827243663455) (lf 1098993765584617514) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 10920940896786848227336) (lf 8855355976573503766558) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 113813212455051) (lf 1157559254048997388) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443580645) (lf 945833992576466958) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 9002956972751445442630) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161703) (lf 7600896323561772761134) (lf 65425170161703) (lf 65425170161703)) (node (lf 16174948497) (lf 13556596769) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 1071967769371164692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1946361877) (lf 981891930814890000) (lf 1946361877) (lf 1946361877)) (node (lf 9298010295745849426076) (lf 9298276008120105762874) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 5973385241) (lf 1157560360539963508) (lf 5973385241) (lf 5973385241)) (node (lf 113643749955257345633878072) (lf 7748515307749944885286) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10551816850933027127310) (lf 8043618169236979400728) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 179225630408775) (lf 9298276025712291807322) (lf 179225630408775) (lf 179225630408775)) (node (lf 14832738461) (lf 1098955282677137420) (lf 14832738461) (lf 14832738461)) (node (lf 1056895) (lf 135253084520516) (lf 1056895) (lf 1056895))) (node (node (lf 1342130966160048171) (lf 7822320299542938452008) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5436448837) (lf 1157552657113350158) (lf 5436448837) (lf 5436448837)) (node (lf 136904835899561) (lf 8560036925811680657422) (lf 136904835899561) (lf 136904835899561)) (lf 3244331))) (node (node (node (lf 918828892453707914) (lf 3178861) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639529) (lf 9371909855430677545006) (lf 8120639529) (lf 8120639529)) (node (lf 119860996235458) (lf 891820483057057825) (lf 119860996235458) (lf 119860996235458)) (node (lf 68727597867093) (lf 882790193923702810) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14362787998) (lf 900827140340645946) (lf 14362787998) (lf 14362787998)) (node (lf 17114325175) (lf 9150548940839411433544) (lf 17114325175) (lf 17114325175)) (node (lf 67626206978123) (lf 84671522357256) (lf 67626206978123) (lf 67626206978123)) (node (lf 69827243696187) (lf 8781596026274342125606) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 270353) (lf 8043618171436002656284) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 1157502079175065608) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587351) (lf 945832893065019404) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 130855977467986) (lf 3514795) (lf 3514795))) (node (node (lf 61026184060943) (lf 8855419032465845207080) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806795) (lf 747686059164614682) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449960523) (lf 135249460641806) (lf 7449960523) (lf 7449960523)) (lf 3350935))) (node (node (node (lf 96217938911371) (lf 3178869) (lf 96217938911371) (lf 96217938911371)) (node (lf 67624193450027) (lf 9298239976024551850036) (lf 67624193450027) (lf 67624193450027)) (node (lf 134705007206597) (lf 1157540566243360838) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027413064843444) (lf 7748515301152875118618) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 50031738740763) (lf 1144027568137027662) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 8855419052257054507084) (lf 1548473) (lf 1548473)) (node (lf 138003676356819) (lf 115457848393736) (lf 138003676356819) (lf 138003676356819)) (node (lf 8389615733) (lf 16509747242) (lf 8389615733) (lf 8389615733))) (node (node (lf 1324087980348211239) (lf 9150666010240467468316) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502109321) (lf 141296639574028) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810649) (lf 7748524300655548481548) (lf 1810649) (lf 1810649)) (node (lf 3408145) (lf 8781541999571487998020) (lf 3408145) (lf 3408145))) (node (node (lf 1071953480082833550) (lf 8043618180232095678508) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609439695047) (lf 1157562553523453978) (lf 122609439695047) (lf 122609439695047)) (node (lf 1639371844128178220) (lf 10334978068) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3293511))))) (node (node (node (node (node (lf 1122313) (lf 3490121) (lf 1122313) (lf 1122313)) (node (lf 3288719401) (lf 9150485875051465343020) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 1157532867514368038) (lf 122609439662223) (lf 122609439662223)) (node (lf 69826572574767) (lf 11140382740) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927828394321764490) (lf 3277175) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 138001528610971) (lf 7896134305132256542774) (lf 138001528610971) (lf 138001528610971)) (node (lf 1098999269653364932) (lf 1157555959406379078) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69827109511223) (lf 8560181047596826542106) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 102815008776331) (lf 1144046259834699888) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515681) (lf 9298276018015710412876) (lf 1515681) (lf 1515681)) (node (lf 120410684874907) (lf 137448081276936) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389566525) (lf 1098986069003108394) (lf 8389566525) (lf 8389566525))) (node (node (lf 100067236446375) (lf 7527046288075924013086) (lf 100067236446375) (lf 100067236446375)) (node (lf 8560262138234951729288) (lf 10805673996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 2105561) (lf 8781596011980690964492) (lf 2105561) (lf 2105561)) (node (lf 3375385) (lf 9002956971651933814852) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 8855419034664868462636) (lf 16174686377) (lf 16174686377)) (node (lf 5436416017) (lf 141301337702442) (lf 5436416017) (lf 5436416017)) (node (lf 1080995317913600174) (lf 15972810772) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 114908697059469) (lf 3473789) (lf 114908697059469) (lf 114908697059469)) (node (lf 8389107741) (lf 9371873833230728282170) (lf 8389107741) (lf 8389107741)) (node (lf 14967038163) (lf 1157559258746617938) (lf 14967038163) (lf 14967038163)) (node (lf 2039929) (lf 107763280150566) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 7600959357463881646096) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111747322053) (lf 9372026969911710318676) (lf 117111747322053) (lf 117111747322053)) (node (lf 8389369933) (lf 7231763265011608305676) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634616894) (lf 1099009158747635754) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 128104984289447) (lf 9298140884738121613342) (lf 128104984289447) (lf 128104984289447)) (node (lf 8634058124478226456770) (lf 693632416597884942) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1876165) (lf 84671925010446) (lf 1876165) (lf 1876165)) (node (lf 3162407) (lf 9076897078030818508882) (lf 3162407) (lf 3162407)))) (node (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 16577405111) (lf 8855337970971087274030) (lf 16577405111) (lf 16577405111)) (node (lf 63228026200147) (lf 14094180434) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255348851) (lf 1099005860212703252) (lf 8255348851) (lf 8255348851))) (node (node (lf 29139004497941) (lf 918841536971112478) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341883) (lf 9150503904843137646664) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 630578717441228808) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812229816) (lf 7453376409769309945894) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671579279) (lf 6862900449926877265948) (lf 10671579279) (lf 10671579279)) (node (lf 113263121064130) (lf 9372081028500401651824) (lf 113263121064130) (lf 113263121064130)) (node (lf 6376087583) (lf 8559982881516640485388) (lf 6376087583) (lf 6376087583)) (node (lf 2105597) (lf 130855172161606) (lf 2105597) (lf 2105597))) (node (node (lf 33538124898317) (lf 8855355982071061905448) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713566560397) (lf 141298384551956) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117024664621449416) (lf 909805195020812302) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3457327))) (node (node (node (lf 43433863553039) (lf 3244399) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 9372062977818008420398) (lf 12416639129) (lf 12416639129)) (node (lf 64327135158293) (lf 945863684692525124) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724918087124272185396) (lf 1125984577425588250) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14563877001) (lf 981894683016511560) (lf 14563877001) (lf 14563877001)) (node (lf 516153) (lf 9298239987019668127816) (lf 516153) (lf 516153)) (node (lf 67626072694859) (lf 7748380183268449107976) (lf 67626072694859) (lf 67626072694859)) (node (lf 114248139087094465260372026) (lf 9224443984833743274022) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 12148121769) (lf 9150485866255372320796) (lf 12148121769) (lf 12148121769)) (node (lf 114912455614661) (lf 1157532865501102088) (lf 114912455614661) (lf 114912455614661)) (node (lf 778329) (lf 115458116829196) (lf 778329) (lf 778329)) (node (lf 3326217) (lf 134155988795496) (lf 3326217) (lf 3326217))) (node (node (lf 61026049777679) (lf 9372026945722454507560) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330891) (lf 882790193923629082) (lf 61029271330891) (lf 61029271330891)) (node (lf 16846282987) (lf 8781532962685419290638) (lf 16846282987) (lf 16846282987)) (lf 3506497)))) (node (node (node (node (lf 40134926082057) (lf 3244363) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288702993) (lf 7896125292435443646508) (lf 3288702993) (lf 3288702993)) (node (lf 8781587041621250719886) (lf 1157552658723962918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13503584177088541573166) (lf 1044926379994693652) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 1126004373065261210) (lf 9372080996614564446262) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 65426915254343) (lf 1157540566511796298) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975031351) (lf 8781596019677272358938) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 837756402579759242) (lf 9150287701274697891856) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 2105505) (lf 8855401038958056620110) (lf 2105505) (lf 2105505)) (node (lf 8191345281055680184474) (lf 9002902895471056437256) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975708) (lf 1044946171204288554) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1384489) (lf 7600896314765679738910) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 1157533965281181708) (lf 50033081294923) (lf 50033081294923)) (node (lf 9445732885817342951584) (lf 9076897039547911536652) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490073) (lf 9224416979728653418564) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13624270987) (lf 3359067) (lf 13624270987) (lf 13624270987)) (node (lf 1387172460931514421) (lf 9298239971626505338924) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 16174948559) (lf 141303753916458) (lf 16174948559) (lf 16174948559)) (node (lf 7584211049) (lf 891820483057057812) (lf 7584211049) (lf 7584211049))) (node (node (lf 6493974569610265067656) (lf 3383707) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16980091067) (lf 8855419042361449857082) (lf 16980091067) (lf 16980091067)) (node (lf 14967038151) (lf 1157559260223012968) (lf 14967038151) (lf 14967038151)) (node (lf 66528440295481) (lf 127554489745446) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 990895282853224602) (lf 9372026932528314974224) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1026932878649893058) (lf 9150666042126304673878) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14832853197) (lf 8781289767206029213708) (lf 14832853197) (lf 14832853197)) (node (lf 140204578824415) (lf 1126035154961088554) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 15637815465) (lf 9372026940224896368670) (lf 15637815465) (lf 15637815465)) (node (lf 8634058124478159274122) (lf 141296773971982) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129453998121) (lf 8781343811501069385742) (lf 62129453998121) (lf 62129453998121)) (lf 3326247))) (node (node (node (lf 95118293082253) (lf 3309923) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287311014) (lf 8855355985369596788782) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6107619411) (lf 17248878696) (lf 6107619411) (lf 6107619411)) (node (lf 8255332435) (lf 7305658335394219212826) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429708441) (lf 918841537910636588) (lf 14429708441) (lf 14429708441)) (node (lf 8523341871) (lf 9150512912042392404040) (lf 8523341871) (lf 8523341871)) (node (lf 16711885013) (lf 7748263089678137262088) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979507) (lf 9002902911963730853926) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 12819095695) (lf 6862963500321660567580) (lf 12819095695) (lf 12819095695)) (node (lf 44535120453701) (lf 141300800765985) (lf 44535120453701) (lf 44535120453701)) (node (lf 6375989279) (lf 7305658327697637818380) (lf 6375989279) (lf 6375989279)) (node (lf 3219847) (lf 115462277578826) (lf 3219847) (lf 3219847))) (node (node (lf 11879686285) (lf 9150512894450206359592) (lf 11879686285) (lf 11879686285)) (node (lf 8117504253868195217548) (lf 141300398063636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117024664621220008) (lf 107761669537806) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3309881))) (node (node (node (lf 1216014783430656015) (lf 3375473) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16711622837) (lf 8855355988668131672116) (lf 16711622837) (lf 16711622837)) (node (lf 102762974726248130400518164) (lf 1071964474259128388) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641205973) (lf 115459056353306) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 32437673631771) (lf 954875284275494988) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 9372081006510169096264) (lf 466993) (lf 466993)) (node (lf 104576584825608357357961242) (lf 1044909887320309768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 138004481663163) (lf 13153894442) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12081004712) (lf 8043708243428550230044) (lf 12081004712) (lf 12081004712)) (node (lf 128107132035271) (lf 1157552656710696968) (lf 128107132035271) (lf 128107132035271)) (node (lf 729121) (lf 135249326424076) (lf 729121) (lf 729121)) (node (lf 3293453) (lf 135255903092846) (lf 3293453) (lf 3293453))) (node (node (lf 131403519221903) (lf 7527055302971760164908) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104501263) (lf 1157533966220705818) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584178253) (lf 8781541969884674048014) (lf 7584178253) (lf 7584178253)) (lf 3195205)))) (node (node (node (node (lf 92919001391241) (lf 3391821) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702701) (lf 9298077842039919706156) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 1157559255793827878) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 107756703268884) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 26939175854089) (lf 3187075) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094124085) (lf 9298059835337991585850) (lf 4094124085) (lf 4094124085)) (node (lf 119311441748167) (lf 1157560357721391178) (lf 119311441748167) (lf 119311441748167)) (node (lf 13798732086116386258998) (lf 882796790993469478) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 981886983952621706) (lf 8043492064049366286352) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1663171) (lf 9298239990318203011150) (lf 1663171) (lf 1663171)) (node (lf 9224371956382669815962) (lf 9076707886164538376200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089087) (lf 1126010965704917034) (lf 2089087) (lf 2089087))) (node (node (lf 10920724719606218145800) (lf 9297996769550045495326) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1486246157188972619) (lf 1157552656979132428) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1876163) (lf 882783596853755918) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 9224281872839343685702) (lf 3440925) (lf 3440925)))) (node (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 134153036562613) (lf 7600869301964008489006) (lf 134153036562613) (lf 134153036562613)) (node (lf 14027432081) (lf 17248583748) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 1107993268392067092) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 221205) (lf 900827137522073616) (lf 221205) (lf 221205)) (node (lf 12684992669) (lf 9150666026733141884986) (lf 12684992669) (lf 12684992669)) (node (lf 1777753) (lf 1157559260625666158) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943288) (lf 137450094542886) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 34636696870927) (lf 6862900447727854010392) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834058006599) (lf 9150666044325327929434) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980353237) (lf 945832893064839180) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 127556503011396) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8560118009301034123400) (lf 9371783751342576058408) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 42336231399437) (lf 1157533965415399438) (lf 42336231399437) (lf 42336231399437)) (node (lf 1621357445551554600) (lf 7305658328797149446158) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3522857))) (node (node (node (lf 774704907479523466) (lf 3228009) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825639449) (lf 9298086850338686091310) (lf 3825639449) (lf 3825639449)) (node (lf 120410953392339) (lf 16510099574) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306159669) (lf 8781397861293667696666) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14362591384) (lf 981891932828155950) (lf 14362591384) (lf 14362591384)) (node (lf 12819325087) (lf 9150539933640156676168) (lf 12819325087) (lf 12819325087)) (node (lf 16711884953) (lf 7748272096877392019464) (lf 16711884953) (lf 16711884953)) (node (lf 68727732068411) (lf 8781559997477323096102) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 270367) (lf 6862972507520915324956) (lf 270367) (lf 270367)) (node (lf 57729796874311) (lf 141303753916449) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114587355) (lf 9002758782482003574796) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 135253487173706) (lf 3416479) (lf 3416479))) (node (node (lf 26941189349415) (lf 9298113868637915480104) (lf 26941189349415) (lf 26941189349415)) (node (lf 990906280989720716) (lf 141303216979988) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 876619) (lf 127552879132686) (lf 876619) (lf 876619)) (lf 3473723))) (node (node (node (lf 96217938927759) (lf 3482023) (lf 96217938927759) (lf 96217938927759)) (node (lf 1531963) (lf 8855419039062914973748) (lf 1531963) (lf 1531963)) (node (lf 134705007206611) (lf 1157562556342026308) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135043461982748884) (lf 135250265948186) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 50031738724379) (lf 963883583041880142) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 8855392030659290234956) (lf 1564849) (lf 1564849)) (node (lf 138003542139083) (lf 107761266884616) (lf 138003542139083) (lf 138003542139083)) (node (lf 1135045110511911098) (lf 15570108458) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 15302295724) (lf 9150566931048665137180) (lf 15302295724) (lf 15302295724)) (node (lf 128107132035269) (lf 1157560353292206088) (lf 128107132035269) (lf 128107132035269)) (node (lf 1827025) (lf 8560172032700990390284) (lf 1827025) (lf 1827025)) (node (lf 3244303) (lf 137455463252086) (lf 3244303) (lf 3244303))) (node (node (lf 131404458745999) (lf 9371729710346070769708) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300559) (lf 1157552657918656538) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389238829) (lf 9002956941965119864846) (lf 8389238829) (lf 8389238829)) (lf 3162439)))) (node (node (node (node (lf 92369178460297) (lf 3227987) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879686313) (lf 9371873825534146887724) (lf 11879686313) (lf 11879686313)) (node (lf 5436448841) (lf 2105386) (lf 5436448841) (lf 5436448841)) (node (lf 131407411798191) (lf 13288128532) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 82209907429036952849072136) (lf 3375485) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094074909) (lf 9150503897146556252218) (lf 4094074909) (lf 4094074909)) (node (lf 14564384967) (lf 1157552661676752978) (lf 14564384967) (lf 14564384967)) (node (lf 139654621749462) (lf 1044926379994726438) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 33537051025421) (lf 7600842263873569800208) (lf 33537051025421) (lf 33537051025421)) (node (lf 1459212463857270853) (lf 9372081009808703979598) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369947) (lf 9002956938666584981512) (lf 8389369947) (lf 8389369947)) (node (lf 69827243663423) (lf 1108000964973576234) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 11879653543) (lf 9298077834343338311710) (lf 11879653543) (lf 11879653543)) (node (lf 129207314784459) (lf 1157560353560641548) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638241477) (lf 1044913185855012878) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 9076843030437243453514) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1206988891270283277) (lf 3473761) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 1396180759832100919) (lf 8043618181331607306286) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 1728595) (lf 13557309514) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804336) (lf 1044950569250865172) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 5704458261) (lf 927848735823216664) (lf 5704458261) (lf 5704458261)) (node (lf 1564735) (lf 9372062984415078187066) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 1157562559563251828) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 8560172046994641551398) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960966121102983182) (lf 9371864807339775852568) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 179226167279687) (lf 9372063002007264231514) (lf 179226167279687) (lf 179226167279687)) (node (lf 9298154428528259072156) (lf 6125012663782550487052) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1056893) (lf 137452107808836) (lf 1056893) (lf 1056893))) (node (node (lf 1342130966965354539) (lf 7896107275837910876200) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5167947789) (lf 1157555955648282638) (lf 5167947789) (lf 5167947789)) (node (lf 128108474212521) (lf 8781397854696597929998) (lf 128108474212521) (lf 128108474212521)) (lf 3309867))) (node (node (node (lf 918828892453732493) (lf 3244397) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8120639513) (lf 9298140893534214635566) (lf 8120639513) (lf 8120639513)) (node (lf 119861130453186) (lf 891820487016497220) (lf 119861130453186) (lf 119861130453186)) (node (lf 68727597867061) (lf 1044919782924959770) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 954870335869190202) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 8855419050058031251528) (lf 12819226783) (lf 12819226783)) (node (lf 67626206978075) (lf 7231817306008113594376) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243499579) (lf 9002956955159259398182) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 8855274910680699322396) (lf 1319071) (lf 1319071)) (node (lf 57730333745161) (lf 141296371138568) (lf 57730333745161) (lf 57730333745161)) (node (lf 14967038111) (lf 1107962482066276364) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 134154512400466) (lf 3547567) (lf 3547567))) (node (node (lf 25841409253391) (lf 9150566937645734903848) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139599) (lf 1157516374034399258) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449960491) (lf 137448483930126) (lf 7449960491) (lf 7449960491)) (lf 3375425))) (node (node (node (lf 113810124955787) (lf 3277173) (lf 113810124955787) (lf 113810124955787)) (node (lf 67624193450011) (lf 9372026952319524274228) (lf 67624193450011) (lf 67624193450011)) (node (lf 9003002018649834406084) (lf 1044943972181000225) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041811574325428) (lf 8560172040397571784730) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6107389979) (lf 981901280086278228) (lf 6107389979) (lf 6107389979)) (node (lf 1548465) (lf 9298140910026889052236) (lf 1548465) (lf 1548465)) (node (lf 122610245066907) (lf 127552476479496) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732084797) (lf 16778215466) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 161631296618535) (lf 9298239962830412316700) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595131529) (lf 725164211797442572) (lf 128106595131529) (lf 128106595131529)) (node (lf 1810641) (lf 8560181039900245147660) (lf 1810641) (lf 1810641)) (node (lf 3440913) (lf 9002902928456405270596) (lf 3440913) (lf 3440913))) (node (node (lf 1071961176731410574) (lf 8855274919476792344620) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532717255) (lf 91270269976614) (lf 131405532717255) (lf 131405532717255)) (node (lf 1639378441197944876) (lf 1044919782924828692) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3342663))))) (node (node (node (node (node (lf 22541666230281) (lf 3539273) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719377) (lf 9298059827641410191404) (lf 3288719377) (lf 3288719377)) (node (lf 131405532684431) (lf 1157533967026012198) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856700463) (lf 882796790993436692) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927837190414786698) (lf 3375481) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 104466222637210) (lf 9150512902146787754038) (lf 104466222637210) (lf 104466222637210)) (node (lf 1098999269854716100) (lf 1157559257941311558) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440148023) (lf 8781541976481743814682) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 120407194820747) (lf 1144052856904466556) (lf 120407194820747) (lf 120407194820747)) (node (lf 2105529) (lf 9372062994310682837068) (lf 2105529) (lf 2105529)) (node (lf 138003407855771) (lf 7305793433487435923464) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 909835981346619434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 11678318759) (lf 9371720695450234617886) (lf 11678318759) (lf 11678318759)) (node (lf 8560262142083443769480) (lf 17248124940) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1777825) (lf 9002956940865608237068) (lf 1777825) (lf 1777825)) (node (lf 3408153) (lf 9076743947946906239044) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10403029131) (lf 3473749) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 9298140892434703007788) (lf 16174686353) (lf 16174686353)) (node (lf 7583965201) (lf 141302814277674) (lf 7583965201) (lf 7583965201)) (node (lf 1144046262788145326) (lf 16375513108) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 97316511015049) (lf 3506557) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107381) (lf 8043735281518988918842) (lf 12685107381) (lf 12685107381)) (node (lf 135804116164807) (lf 1157560358258262098) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393833) (lf 108862791794726) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 121506572230797) (lf 9150485859658302554128) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840344261) (lf 9298276022413756923988) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241755165) (lf 7305550241306580729868) (lf 6241755165) (lf 6241755165)) (node (lf 115457138711704186097745982) (lf 1108016358136594474) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101716168335497) (lf 9371927861033094037534) (lf 101716168335497) (lf 101716168335497)) (node (lf 8043708269824413548682) (lf 1157509776159227918) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1908841) (lf 7231817309306648477710) (lf 1908841) (lf 1908841)) (lf 3211559))) (node (node (node (lf 95118293049483) (lf 3195235) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819292327) (lf 9371846805035894243374) (lf 12819292327) (lf 12819292327)) (node (lf 6107603027) (lf 17248698450) (lf 6107603027) (lf 6107603027)) (node (lf 7852679251) (lf 1099009158747635732) (lf 7852679251) (lf 7852679251))) (node (node (lf 46731190542357) (lf 927848736225869854) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309039) (lf 9298077857433082495048) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 76974940848136) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302006923448) (lf 7748524314949199642662) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 12819095707) (lf 8043492070646436053020) (lf 12819095707) (lf 12819095707)) (node (lf 117661167575234) (lf 9372081032898448162936) (lf 117661167575234) (lf 117661167575234)) (node (lf 8523604055) (lf 8781343810401557757964) (lf 8523604055) (lf 8523604055)) (node (lf 2105593) (lf 134153707094086) (lf 2105593) (lf 2105593))) (node (node (lf 4094009387) (lf 9298077839840896450600) (lf 4094009387) (lf 4094009387)) (node (lf 114912724033677) (lf 17247322132) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117024664621449384) (lf 1044913185855193102) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3391797))) (node (node (node (lf 43433863667727) (lf 3285391) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 9372080992216517935150) (lf 16711622839) (lf 16711622839)) (node (lf 64327672045637) (lf 945863682545041476) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936101522781667380) (lf 107762474844186) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 972878685320454280) (lf 1080973874818842696) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 516145) (lf 9372026963314640552008) (lf 516145) (lf 516145)) (node (lf 50033349713947) (lf 9127149576) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204713140459) (lf 9076897053841562697766) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 15369347241) (lf 8855355975473992138780) (lf 15369347241) (lf 15369347241)) (node (lf 119310502125765) (lf 1157533965012746248) (lf 119310502125765) (lf 119310502125765)) (node (lf 778273) (lf 127552744914956) (lf 778273) (lf 778273)) (node (lf 3178765) (lf 135255500439656) (lf 3178765) (lf 3178765))) (node (node (lf 91277957943850287122137102) (lf 9298275998224501112872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104534031) (lf 882790198017556506) (lf 52232104534031) (lf 52232104534031)) (node (lf 16040943819) (lf 9002893891570336563214) (lf 16040943819) (lf 16040943819)) (lf 3522881)))) (node (node (node (node (lf 1188989886728896521) (lf 3260747) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3288670225) (lf 8043699245025388494892) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125297806) (lf 1071947981584711718) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13503521126143666798638) (lf 1098969576328445972) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 9346855575561) (lf 3473785) (lf 9346855575561) (lf 9346855575561)) (node (lf 137451571470490) (lf 7527172404258653405242) (lf 137451571470490) (lf 137451571470490)) (node (lf 52232641470535) (lf 1157552661139882058) (lf 52232641470535) (lf 52232641470535)) (node (lf 13798732086666477846614) (lf 9002956948562189631514) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 981871590655615114) (lf 6862900443329807499280) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 9445588753034933305504) (lf 9150548944137946316878) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 9224371956933029675162) (lf 7748542312855034740744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975676) (lf 1071967769371164714) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 31338833174537) (lf 8043618172535514284062) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175328519692063703115) (lf 1157536164304470028) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 942187) (lf 693632409685622798) (lf 942187) (lf 942187)) (node (lf 3522841) (lf 9076897070334237114436) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13624369291) (lf 3473755) (lf 13624369291) (lf 13624369291)) (node (lf 11363716799950966136852) (lf 9372026947921477763116) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027448465) (lf 141304022384682) (lf 14027448465) (lf 14027448465)) (node (lf 7584211025) (lf 945863679390810132) (lf 7584211025) (lf 7584211025))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058221) (lf 9150566947541339553850) (lf 12685058221) (lf 12685058221)) (node (lf 16577716439) (lf 1157560359734657128) (lf 16577716439) (lf 16577716439)) (node (lf 66528306077785) (lf 130853024677926) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8117414157133615939724) (lf 9372080975723843518480) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026937276696404162) (lf 9372026971011221946454) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16980353243) (lf 693631310173995020) (lf 16980353243) (lf 16980353243)) (node (lf 140204578824383) (lf 108864805060676) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12416524425) (lf 9372080983420424912926) (lf 12416524425) (lf 12416524425)) (node (lf 1679437) (lf 10805690382) (lf 1679437) (lf 1679437)) (node (lf 66527500509225) (lf 9002704740385986658318) (lf 66527500509225) (lf 66527500509225)) (lf 3424553))) (node (node (node (lf 112710479126669) (lf 3342691) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825655849) (lf 9298077843139431333934) (lf 3825655849) (lf 3825655849)) (node (lf 7718232147) (lf 15972810785) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 7453232287984164061210) (lf 2007157) (lf 2007157))) (node (node (lf 14429905049) (lf 954870334929666092) (lf 14429905049) (lf 14429905049)) (node (lf 8523341855) (lf 9371873840927309676616) (lf 8523341855) (lf 8523341855)) (node (lf 14564368537) (lf 8559919828922833928200) (lf 14564368537) (lf 14564368537)) (node (lf 69827377979483) (lf 9076689888258703278118) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14966841503) (lf 7527046286976412385308) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 141302814277665) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523603999) (lf 7748380185467472363532) (lf 8523603999) (lf 8523603999)) (node (lf 3252619) (lf 127556905664586) (lf 3252619) (lf 3252619))) (node (node (lf 12684992653) (lf 9298086847040151207976) (lf 12684992653) (lf 12684992653)) (node (lf 936861435992506508) (lf 141300532297748) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1925227) (lf 108861181181966) (lf 1925227) (lf 1925227)) (lf 3359035))) (node (node (node (lf 1216014783430770703) (lf 3408241) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416524441) (lf 9371864822732938641460) (lf 12416524441) (lf 12416524441)) (node (lf 119311307530437) (lf 1157555959272161348) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905641074869) (lf 127553684439066) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50029859676187) (lf 981896882039767116) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 8855365009061525962828) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733439179) (lf 1098953083654062088) (lf 121510733439179) (lf 121510733439179)) (node (lf 1144052860663447770) (lf 13288128554) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 125356406571176) (lf 8043744272225569259548) (lf 125356406571176) (lf 125356406571176)) (node (lf 114912455614601) (lf 1071931485487112200) (lf 114912455614601) (lf 114912455614601)) (node (lf 106390194915959185433296928) (lf 137448349712396) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326221) (lf 137454926381166) (lf 3326221) (lf 3326221))) (node (node (lf 105015105872015) (lf 7600842279266732589100) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197523471) (lf 1157536165243994138) (lf 61028197523471) (lf 61028197523471)) (node (lf 8389533773) (lf 8560199055398266290190) (lf 8389533773) (lf 8389533773)) (lf 3227973)))) (node (node (node (node (lf 110511187435657) (lf 3457359) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702697) (lf 9371864818334892130348) (lf 11879702697) (lf 11879702697)) (node (lf 5436465225) (lf 1157560355305472038) (lf 5436465225) (lf 5436465225)) (node (lf 132507191861423) (lf 115454224187412) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 26939175837705) (lf 3219847) (lf 26939175837705) (lf 26939175837705)) (node (lf 4094124077) (lf 9371846811632964010042) (lf 4094124077) (lf 4094124077)) (node (lf 135804250415315) (lf 1157562556744679498) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672215) (lf 891803990382428198) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15944730714125) (lf 7527046280379342618640) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 9372026966613175435342) (lf 1728707) (lf 1728707)) (node (lf 1810525) (lf 9224281838754483224584) (lf 1810525) (lf 1810525)) (node (lf 69827243729007) (lf 1044950569250865194) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10920940892388331929608) (lf 9371783745845017919518) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 120410416455883) (lf 1071933684510367756) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925315) (lf 891790796242714638) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 8560235114981610897478) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 7896026214343152943150) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 13288874054) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 1071965570347876372) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 679957) (lf 918841536031588368) (lf 679957) (lf 679957)) (node (lf 16980091053) (lf 9298239979323086733370) (lf 16980091053) (lf 16980091053)) (node (lf 8120901719) (lf 1157560360137310318) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 7305793449980110340134) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 52228882915343) (lf 8043492068447412797464) (lf 52228882915343) (lf 52228882915343)) (node (lf 1468220762757857351) (lf 9298239996915272777818) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14832803997) (lf 1044912086343385100) (lf 14832803997) (lf 14832803997)) (node (lf 9445881518900173848766) (lf 130855037943876) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 32438747504683) (lf 7527172394363048755240) (lf 32438747504683) (lf 32438747504683)) (node (lf 6241755211) (lf 945833992576573454) (lf 6241755211) (lf 6241755211)) (node (lf 1621361843598065704) (lf 7453232281387094294542) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3162411))) (node (node (node (lf 918820095555379338) (lf 3309929) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639541) (lf 9371873826633658515502) (lf 8120639541) (lf 8120639541)) (node (lf 981902380739748034) (lf 17248993398) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 68727329415253) (lf 9224119719063502241818) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117659959279768) (lf 927848737836482614) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819292335) (lf 9298113886230101524552) (lf 12819292335) (lf 12819292335)) (node (lf 1794139) (lf 9126969352) (lf 1794139) (lf 1794139)) (node (lf 68727731871803) (lf 9224281855247157641254) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 7600842270470639566876) (lf 270365) (lf 270365)) (node (lf 57730333745223) (lf 141304022384673) (lf 57730333745223) (lf 57730333745223)) (node (lf 14967070879) (lf 9076545758776975998988) (lf 14967070879) (lf 14967070879)) (node (lf 3449251) (lf 137452510462026) (lf 3449251) (lf 3449251))) (node (node (lf 26941189349391) (lf 8855401018067335692328) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 141303619682324) (lf 1695823) (lf 1695823)) (node (lf 876587) (lf 130851414065166) (lf 876587) (lf 876587)) (lf 3506491))) (node (node (node (lf 113810124972175) (lf 3506545) (lf 113810124972175) (lf 113810124972175)) (node (lf 33539064422427) (lf 9298140896832749518900) (lf 33539064422427) (lf 33539064422427)) (node (lf 134704470319301) (lf 1157536168196784198) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135043461982748852) (lf 137449289236506) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3959676955) (lf 981897981551394894) (lf 3959676955) (lf 3959676955)) (node (lf 1564833) (lf 8855401037858544992332) (lf 1564833) (lf 1564833)) (node (lf 138003542139035) (lf 108860778528776) (lf 138003542139035) (lf 138003542139035)) (node (lf 1144052309766652090) (lf 15972810794) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 1368103) (lf 9298140883638609985564) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 639588115115261964) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105567) (lf 8781532961585907662860) (lf 2105567) (lf 2105567)) (node (lf 3293455) (lf 7748524331441874059332) (lf 3293455) (lf 3293455))) (node (node (lf 855780697969049742) (lf 9371765739143089799212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967751) (lf 1071945232335880218) (lf 131405666967751) (lf 131405666967751)) (node (lf 1639378441600843852) (lf 747682203089190932) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3211591)))) (node (node (node (node (lf 109961364504713) (lf 3277139) (lf 109961364504713) (lf 109961364504713)) (node (lf 11879686289) (lf 8043744281021662281772) (lf 11879686289) (lf 11879686289)) (node (lf 7583965261) (lf 141300398063658) (lf 7583965261) (lf 7583965261)) (node (lf 140203773255855) (lf 13556596756) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 82209907429036952849055752) (lf 3391869) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107765) (lf 9298077849736501100602) (lf 8389107765) (lf 8389107765)) (node (lf 16577667287) (lf 1071972170840522834) (lf 16577667287) (lf 16577667287)) (node (lf 139654621749430) (lf 1071947978161602598) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 85837127663781805736280084) (lf 7379535378184181071888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 178125984563269) (lf 9298140914424935563348) (lf 178125984563269) (lf 178125984563269)) (node (lf 6241820749) (lf 639588114242846732) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227999) (lf 1071984262045827114) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12416524455) (lf 8043708244528061857822) (lf 12416524455) (lf 12416524455)) (node (lf 120410282221707) (lf 1157562552583929868) (lf 120410282221707) (lf 120410282221707)) (node (lf 1908965) (lf 1071934784021889038) (lf 1908965) (lf 1908965)) (node (lf 3473695) (lf 9003083075740035301450) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1207006484530069517) (lf 3490145) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11437512784544570728486) (lf 8855274920576303972398) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 50033618231379) (lf 13557047370) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731607728) (lf 1071972167417741332) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 3557007381) (lf 954870333587488792) (lf 3557007381) (lf 3557007381)) (node (lf 4228341815) (lf 7600977402648716738632) (lf 4228341815) (lf 4228341815)) (node (lf 5973286937) (lf 1157562559697469558) (lf 5973286937) (lf 5973286937)) (node (lf 136905775456473) (lf 8781532975879558823974) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551960982613844549658) (lf 9298086838244058185752) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 179226167328839) (lf 9372081016405773746266) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376087639) (lf 84671790792716) (lf 6376087639) (lf 6376087639)) (node (lf 1056889) (lf 111063962566726) (lf 1056889) (lf 1056889))) (node (node (lf 1342130966965370923) (lf 8043681228427855724584) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 100344237589254090412032012) (lf 1157559254183215118) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803241) (lf 9002758783581515202574) (lf 136905372803241) (lf 136905372803241)) (lf 3326251))) (node (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 94300641405253634983526424) (lf 9150666020136072118318) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1744981) (lf 1157533969039278148) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 1071941381091835930) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774804) (lf 981891933633462330) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 17114325167) (lf 9298140907827865796680) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905995) (lf 7305604282303086018568) (lf 52232909905995) (lf 52232909905995)) (node (lf 67627683373115) (lf 9224317884044176670758) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 1319069) (lf 9150422815860589019164) (lf 1319069) (lf 1319069)) (node (lf 99135164195684672269221896) (lf 693629111620550664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114587343) (lf 107761535320076) (lf 17114587343) (lf 17114587343)) (node (lf 3383707) (lf 135254024044626) (lf 3383707) (lf 3383707))) (node (node (lf 61026049810471) (lf 9298140890235679752232) (lf 61026049810471) (lf 61026049810471)) (node (lf 52232104534087) (lf 141297579278362) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255266891) (lf 7305793436785970806798) (lf 8255266891) (lf 8255266891)) (lf 3408193))) (node (node (node (lf 113811198697611) (lf 3162487) (lf 113811198697611) (lf 113811198697611)) (node (lf 67623924883483) (lf 9372080995515052818484) (lf 67623924883483) (lf 67623924883483)) (node (lf 990910679573217476) (lf 1044943973859000390) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2023543) (lf 8781532969282489057306) (lf 2023543) (lf 2023543))) (node (node (lf 102815008792731) (lf 1117009268907638868) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548449) (lf 9150666036628746534988) (lf 1548449) (lf 1548449)) (node (lf 138003676356811) (lf 130851011411976) (lf 138003676356811) (lf 138003676356811)) (node (lf 8389615709) (lf 945863679390810154) (lf 8389615709) (lf 8389615709))) (node (node (lf 161631833489447) (lf 9372026939125384740892) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560262142083443769540) (lf 1157509776025010188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105565) (lf 8781541968785162420236) (lf 2105565) (lf 2105565)) (node (lf 3457297) (lf 9076707919149887209540) (lf 3457297) (lf 3457297))) (node (node (lf 8781505959783715618958) (lf 9297996777246626889772) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 141298384584742) (lf 122609439694991) (lf 122609439694991)) (node (lf 1957999) (lf 1071941381091704852) (lf 1957999) (lf 1957999)) (lf 3375433))))))
set_option maxRecDepth 524288 in
private def p33213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c0c14f89c90b561d145848a6f02e619742d1859f19590a7e3a18747160e1d14584874916060a7c56485a90be2285c0b2816714de19743ca85c519591e563a387450ced0a7e3a1874516121d24581829f21be29ba14fc7430f2a006c49e801912521d1c58387451612197414f4795a1c21d0c4788747160e1d14584857f061a0c043ca865d14de05944b59031025925ae2c4830d0616017402d802501611e5687080330e8e1d0c5838745161216242c2830d06160c1c85d892901620094871896b00b614a4152816514de095c3ca80c521a51e560ab8794a1c743843a1874516121d24581804d21b942ee870857f061a0c0404690bb02ca017402c8027025942ee3a18585061a0c1c53790d3053f1d0c870857f061a0c0414f80c512d604b4013874311e2000a14fc7470e862c1c26082570e8a2c2414f815b045e1f1c3aa90baa1c30c2c18081d10e861d24581874521ba2c2286fc16521bb17c450b50db8b3e1d243a381a30b8d436625b86baa01316448048390a1af1e4c4508786a1ab1d6443950d381ce24f2868c30b0602000c0b2802100860742867c7490e8e171c00d85c4a19b1d243a38cad16cf06cc2e64b6596ce2d941a88b6ca1971aec1b1888f100721d44014a8b8eba1ed2541c30b0602074246cc7430e922a2c3a28a8d11b22a0a864c7470e8a168433a50c79faa02c24fbc029000523663a28743151a1d2454585f113ee2364185830100960742862c02f00051d5e04f877d0eae1e24070404b8096000a861c33d21830c8485fcfe70fe92a0e2f78a82a17b13ac64650bb8f0e037a44fc8a1113d42e67dd81bc8fe320d43f848a3911a228a85bc75d0f1d42d62318bd6a1670c9433a4bd997b21a9c5e950b1863e1fae2c887eb112a2112857c1a1031142b664583e1197142ae0158114a1531d1c3a1869ca063009c0014ffb876a3fea3b0c8950ec11eb63d690310679429e254834897ab00ac00142d597aa02dc650410585aa04140a850a58e7e12dc29f856e86930c4c1a4509588624252840c5770e864202851c2f90aee0542850c02700b142762b7909d0e49427e2b78729213b22ac41b509b82be0aac168830ea13311642865097842a074284ac32507014216265848097170c442158553211e42142c6839709960cc2320c749086e19025c4cb8917160c3a849c5770af20c3a848c7490c81423e295852d066142363ef82ee9f7316447dc81baa11718b43075085885642142c64999839e0c3a4c4c99900ca018c4c4499993320184521508986220cba843c79705021d6c3eb508586ce102a841c3130005420620584110bce188a83fc5eb0b3141f63ae8842a0f71d5c44550798ade1e4c4508838a0ef2284411483f8eb620fc2b750758ae6102a455c8ad115541ce26886c6a0e31674197506f85ea0bc40e8506d8b861b223cac123045e1e543e4c88d0f9141ae2d283caa0d314e43895067983a306c1874bfd97fa2ffc187506585a20a1a831c3911fef3fdc0de50618a66121a3d3c5910f4e05f282fc06f0eea1fe282ecfb11015416e03787a90eeb220c3ba50598b4a166282bc72b0d451f3e45687cea0ab17942cc505386260d0a394c73b0e51414645087928fc71d0431a82ef10e621d43f1504f8e7a1d042fc489991062262416c56f105a22b441b504d8b461662825c7b710b7225442d50499fee0e4a3a5c74b10b617da823c7490e8a1d0c58e8605162941163a289f3149d410e0ef81e5175940ae32285908ff740ac19d47bb906a1fea3a7c8490e9e1eea820c1d3037d40fe0ee81be965b17541ca47bf8e921d1c59647538ea61efa81ec7bf063e1d4c3f9503b8bc640e61ca8ff7037d40de7f7833aa06b1d4c3d650338f5a0cfc818c7530ff91dce44b8772a05f0f8c80f502d8e921d1c2e285c70696063419d817d20571fec41a87aaa0530d2c1a8832d18e52cb62d685af1659407e2ea8fff9ffe1642406c8831019406e80d901ea04f17442c850259856118460f502386020be414386f0a0430c541e28330a03f2fcc05a8bd090373f9c40d501d88c20c8a80dc0b917c5208641a8820a0331644425881f90ce207a80bc5910f4f1e9c44b8846a02b32ec2308c72a02732dc1f08c889fbf1d1c3a18fdea0232f8c5e5c0b51795403e23b86749fb73f6c5fc4767912a1d9a806c5d520171d441c950099f6e2032803c025010d40163468a64a0071a1c58d50018ca22c527ffc84d1fc320441ca49f38e921d147f089f29fa321247e84ffd87663fee1c98ff99fd20c7a7fbc7bd102320d44084ff587660e4a3a8c8110b221d444264ff387c20e547f8c33f1fdf3f2c4054fed87663fae1c983231fd320247f3c8950fd5129e3a38743094e1a727f2c0250142021a7f1c18d02f93f863a487450be617d45304fdf89561a724f9c9f30bde27c27eec3e10c1d3f6e05a8bd48e9b1ee43a687a702f93f6608b80409faf165c7eac02500053f4e1d983229fa3190c2c84fcf8b220cfc7e6c8471f97225c3fb47bb8f7606f27e4c8830f753f1e5fc8c9109ce32827e2c8490b2128d63a38745146a294c32e8a549f8707241dc8a0e9f83165c7dfc4a908b93ef62f985f5166d3eee2c88fb98f763ede44188489f6b06047d9c7b91f63225c3d34faf988e191c6294fad83be17740df4fab984e077c6554fa9884608442d686349f4f16242c2834106fd) (ReplayFast.packedGroup 6 0x441c48285890afe2b2487090ef07a102463a48743011a00d40488a2e8127197412b822e81230594010400d8e921d0c03d875501262c942c4830b061a441c059892d0f261614183809901ce25040628a7d001a02441c48325053e00dc5648b5b02ca001c4f2400d8e861d2418683070b0a039c4a080c514fa16241859107016624b4573800d012a059401a8a2e81331d0c3a4858906160c3488380b3125a1d145a2852902ae15fc091803721c20f541928ae70e861d242c4830b061a441c059892d0b0a0c1c0738b5d00122502049c7430e921624185830d220e02cc49688230f261d145a2852902ae1d1c5a1857f0cb612e4049812308da00dc18c83d521c1024e3a487430b0a0c3418380c7012502563a187490b120c2c1869107016624b42c2830716b60024049c0e7128102463a187490b120c2c1869107016624b403d87550f261d145a282a50a52055c0488325053e00dc5e581208123436c2c48585070216142bf830d060e039c23f84a921ca036203dc7450e861d245a28157220e1d1c5a187390b1216142bf830d06161e1c444809114fa01ec4a084c104ba038406f8005018e02cc592892d000e00244f28ae702ca28bc04a83890126121a04ac3250bea0a7a049c64f0b4e1aea03dc889220e1d0c3a3874916861ce42c4830d0616025459784b700f624b4059910d002a005c4f285cd04b62e545e986b9022e024a03dc7430e8e1d245a18095165e024453e809900f6096c09d89e480f71d0c3a4809114fa025459787df02ae1d143a18749168a0a9439c809905de20e409d830d060e1614073808d0e861d24482802100061d0c3a38749168612dc3a28b450a52055c88387390b1215dc03d89ad0a920b2c2b78a630842106c8708b17174e01fc1cd836b081501ee3a487430aee0c3406588d9057e0b1c55c8a6300f6041209dc30d060e161407380050e861d1c3a48b43096e20e43bd8745168a14a40ab89050e72006c57384250ade429404e85491672017c4d690a3020e000a04ac7430e921f7c3a28b45054a055c3a38b430e72033406789ad11b2094c16482ef0e861d240488a7d0f3a055c8838747168616242c2830d06160c1c0738095013224b400a80af221a173402f8bd3172a045c09d40998e921d0c107820d13ca059451740958e921d0c00b801b125a083c4f240918fbe1e743c387450e861d245a282a502ae441c3a38b430e721624186830b04ae442c4a080990aca12dc59780cd019e26b446c82c905de050c02f80af125a02543a4874305ce02440a180cd135902563a187490e8e2d0c04c84bd15ce12dc59785650f0e442c4a082570fbe1e743a28b45054a055c8838739019a033c4d688d905920bbc0a1820f012a279400d8b5a81331d0c3a4874716861e1c885894104ae1d145a2865d045222243bd8157220e241439c8585061a0c1c35d87950192039c5928005000604f4886892d221e2e6c04c809ea21f441c3a48743084210948708ae7064a2e9a04cc0050e921d0c18582f9041e081c4f28a6300362b9c21290e90132017c0fb510d802a005c4e1413d861a1d0c3a4874716861e1c88589410f2a095c3a28b450cba1ce444486b70fbe1e741528157220e1624185811701262cbc06680cf135a2364164813b05de017c048910c812720e43ce87450e861d245a2852902ae441c3a38b430e721624186830b0d0e236406589ad0a9215bc09e805f01264436057892c8f2b1d0c3a3874916861d145a2865d04522f5c2d18794a217095c0ab84c1018a037a5eccbd917ad06560ca878b10ea1ec286bc15921ad403e3a387430d3d1f863a38745201d1e2617780e10fc222343c451098fc20bba873c30d004a439a883c7490e862414882c003004e4042881c59d0b8944063a4874306160be402f81dd03ee298a87fc7490e8616248408626a1fb0564071809f10531e24446877c8eb71d6c41450fb8b3e171287cc1e318211f2e45687caa0f341e40904ba78e921d0c2c4857f061a0c2c18083cd073e00b4017839b167202bc09790a3162e24b44bf89ad00c603bc5d350f7912243d6420878ca1e30d44639849318d13eae87890f306a23eac60650f3980e30840ef8c84a1e3307c63781df180943be0168002a1a716b486950ed8e921d0c0f98622a1c7320464783e119552d96125869e82470a940914b0396062d9462f835918d5270e3a48743138616a487149c38e921d0c4e18ae691e316ac478477f8f12223441d47598eb21dfa419c75d1065228e456879a904b228c412475f8ade20dc3af879b027d435e07190d70245220644b8880a1d708dc34a50e98342437a583c7470e862c1a873c027214543963a38743060e0be41268b0789621a72021c04300052c0e5b2835b16052b263a487450e862b245838b44a1c716bc4f250df8b4605ca86ecc73076632524e1c5ab1385434e0058b6ca1771d143a18747168e1d245a285890b0a0e2457685a900122db2583c5f314652b263a4874315912c0e1a98c80801b1d243a385cd0e862d0c4a089e515ce16bc0068b6c959317bc2fa8a2e94df0df41964a178e921d1c0d485c692531d743c148f1800e2db214fc7430e8a2c243a48b0321ba23c414f87470e9205ac2e3892893930cdc49ecfcd0b2124a63a38743160e1d24581829f139216ac626474f8de2164413a874e91e31d1c3a18b070e92)) (q (ReplayFast.packedGroup 6 0x1aec04a85850afe119c3ffc48716511f7e20881ff0e8a1d0c58e800d14ce181c3a28743163a1d24533862700ca2ef23cdc8770f2f21043c045658426109c04d42ed82b2038204ac2ed0b4e193c3a287430e8e2d1c39c830d0afe0c0404a80050aca04c44c081570f2e250c12e84c110451e5e17680950b46433a2b2c2ed012a1e6c2d18a17000a169c3a287430e8e2d1c483800d0e720c2c17c80330aca250c00b801b125e27ac0ad8213084e096c04f87810006210401287b310ee07dc0cc86352086299a2b2c7450e861d1c5a384c104ba025400281590c9e0bb42d38904877f1d1c3cb409585da169c32787450e861d1c5a38739061a16242c2830701ce250c3cd8565077e0e0404a87b18e861d144a18907061a16142bf8301206204b44c080c7165211fc254800321ce03521dfc7450e861d1c5a3830d060e161407389430982097432782ed0b4e1ce435d889110821e340ac80e10f36222c446883b1112228440a85890afe0c2c18083190eaa1ec41928b09077e04c40598981125e442c0038a7f13d61f1e0b28092877f003420f87450e86241c39c830d0afe15dc1808033206204b44c085270ade0efc1c5850d167e137c2708bf28f631d143a189070e72193c17685a7061a0c1c2c280e712861d1c5a385650b4615fc1808b290662031c4c081310092000a3cdc74705da168c3cbc7490b890116022800285db0c042bf830d05da04c409680270d6b1d143a1890700050bb63a18745120e0c342c4858506160c1c17686b501ce0e244a18aed21762c0c49790c701291ad617687430e8a26040ab8747168e00342c48585000a1ad412e84c10f2e16a42d58aed13d60dfc00c8095125e00cc10984270ead1e5e3a287430e8e2d1c35a84c104ba001449689808efb0ef41ea8b088d6b001417687450e8626040ab864f0e8e2d1c00687390b1216144a1877d06fe005c00d8095125e27ac0198213084e16ac12d809f0d6a1e0425488411666224486c477d8e861d1400287c71302193c3a38b47001a1ce457685a9097a1df44f5821104b61aec44788750f62066a3becbd30e861d144a18a7f120e0054001892f0efa02d45fa477d8e8a1d0c0138b9502ca00d451946b58e8a1d0c2c2857f08fe1e5c59442ed8e861d144c081570c9e1d1c5a3800d0e720c643aa86b515da108c2d484bd17a6327447880050fbe0d8c17282ed04a6096c12e87ff100a200454689eb128622b4420888d002a1e6c448877d125e033c06586b3013e2ccc4d78117092204fa478c00d0e8a1d0c3a38b470b52241c18685890b0a0c2c18380e716da250c004892f218e02ca35ac7430e8a1f1c53f89810e8e2d1c483800d061a16242c283070d6a039c1c38943012a25044b5816513d623c4021892e9283168c3a3874521651ad63a287430e8e2d1c35a87e184b609744f5801b12851ad61b580050eaa193c3a287430e8e2d1c00687390d6a250c26089410b5627ac00c892f0426109c4a586b712a22c241928b29018e2f443f08bce92a3055c01b87569297003421382130e8a1d0c3a38b470982055c4458891111a21043be878d013e038c01b80c716120c9459449418e8a1d0c3a38b470d6a250c2608005125b055c32789058e72208e35d889110821e3407046b586d600143aa81570b46193c3a287430e8e2d1c0068739002e006c49789eb0426109c2d58c9d19021f8435a888b0cea2234192877d161200dc04f47e18e8a1d0c2c285770cfe124c2598b328fbf108c2d484bd21951f1e2d187470e8a08a433b47c18e8a1d0c006879d8be62c223cbcbd318d6118c64e47958b3616623c9d0d315d91e1e25480d48ef700343a287430be200d44c0475d86260dac19647558b421f8204ac095210515960ac825d0982037c87b86ba8843229c1d0c8410f2d0e7e3a487470b8d050e0a1897912c603ec4a541438286265c0778ab2865f2e545fa811717a50b9e3a287430de50b1e19283d4845f0c4c7df422d97c6316413f8c1c812b0c2c18081d1012908363ae87a2812b0834016857f0b120252106c10506160be4541803101260e7c1cd83a1012207f42bf8301061a04bc00687450e8608344c085f112a1083618690a30b120c2c057800d0e8a1d0c10685f1125e299c58e803500ca2de2106c00d0e8628744fa89871452181c0778bf8839700343a38743157a16ac4da414381ea03b44d3413d8b42166209dc27f037902463a487430c4100363a487430afe0c341809107001a04c44bf407b97de0ee45bf400d8122003403d875510461d143a18749168a14a48838747168616242bf830b060204ec1ea8319064a1694592865b097211b40638941003607440b8413b853e441c185830103a22b22091c5a5065d04162c4857f06160c04017809983a202561e8809395920a7a048c07b0eaa1f1c3a287430e922d1415287471686024404a809314fa197412b822c812b003488387490e8624143a38b430b120c3418589c30b9a2e5408b802117ea2f540574093801a01ec3aa87c10e861d24883890502ca06845178095159243840498002812b1d143a18749168a0a948838589061a0c2c057892d006a08345c081cb22022de2049d1070b1215fc01683d0812300342c4830b061a441c3a187490e8a2d14294815700f61d543c981230e8e2d0c15287c7012629f4048892d015e241486887430e92) (ReplayFast.packedGroup 6 0x1e3452786d10ef51df61c5857f0aee14443a2877d00f61ad427586ba8efb0e2c2bf85770a2216241e8877d0ef51e361c5807b04fe1ad23c5c351063d1e0e0e48b988f030ee45cc477fa09206fa3bec9f90dba283a3bdc38b0afe15dc288858907a22e7c5fd8fc3039227e407d89848eaf2ab42f88ab08d7727ec3688a268d6b0ee45cf46718c12181c006463597f213ac65c456b804a07422b4c7550a8b309405b8bc682171d143a186f102161bba211cafd15f617c4507441f8b223f3419d43ed853e1d243a28aef0c06282c2f88af2877f290c567860515950e7e4c48924870b055c063825901c50e0e338859886c7176c3078391102221a21b0c55b09650cbe51c900514b10c361c1858307090846218852d0b1904c63a08634820b10e405740e182be04c2064c21f03a103162ce8a6e814f13142ac842b0b19026609f84ed10661e8a04ac25d098215bc3bf80de809f029c0d58020809332ac0ef8c0c806b00d435a8025005a011e2c4857f06160c0404c40458f5a05fa01bc7490e8e0da48814035808e02543a287430e8e2d1c483800d0e920c342c4830b006a24bc05880af006e2bb42d490cd008a43ec02740458b4a01141964037812a1d143a18747168e00341b583730032013c4f585ab195900d602380950e8a1d0c3a38b47001a0c342c2857f060200dc0248131130203141b58373090e013c5948cad17ae2e6c06485ab006a29fc4f58165146503163a28743060215fc1868037009204c44c0800d011a1d1c5a3890715da00842d481b301c20cba024c005001a109c109815b008e0ccc3a287430e8e2d1c019809f0f061fa4403804915da16a425e83608093011c04a87450e861d1c5a3800d0b0a15fc1b58373090e2ca4024804f195a16ac4f5801b0f61013e3a287430e8e2d1c04a85850afe121c594804908ca1e346348c6b0d4e129c639404997ae2f345ec8461094e2f4201bc7450e86241c88287430e8a0c34183858501ce250c04a800d0afe0c0409880491302031c0628b2914fe121c2d2804f006a00dc5198b0902ca0c944f5839f0f25013e18c87450e861d1c5a3800d16b604140038aed13d60c943e340478e8a1d0c18685890b0a15fc18583070602013c058892f008e039c0988943130201240638b29042242541c390db0a8a024c84b90fe8423011c3a187450b120c2c186804f016224bc3a38b47001a2bb42d4821117762db40478b94842308442d283be84231d0c3a28589009e1d243a3858507022bb487d8b0280932dec5ae808f1741011e3a28743120e0c342bb82f9008e26bc8188150808f1d143a18047130200cc2c4830b061a013c058892f0e8e2d1c0068585060e039c4a180490632041457683870b3a084400389eb07da2e845e7806100c640b486d8bc48423013c3a187450b120c2c18680b1125e011c4c080490b0a00343a38b4700660c1c07389430632041457683870b3a1d245ae83ed0b8d041626084270426056c2d48009013e0d8c3c187e9100d01263a18745061a0c1c2c280e7128602542c4857f0702121c5768b290012031c5ae40478e8a1d0c48380030e861d14006804700921e74519404f8e8a1d0c3a38b47001a001402785a90b562bb44f58211003600644a1892f02b209742608427020a1d5a1f6c7450e86260406380c5165229fc192816500b904163a18745001a1d1c5a3804f0b522bb42d589eb003224bc00d89430b1216142d3837f061a15fc1808033020a04c44c08035018a28cc0b28a7e820b00cc3a287430e8e2d1c04a8907020a26043bd803714662c240b2832514fe2ca432f8bd6820b0c342bf8301025e03860828002809f1d143a18747168e0fb43f083ed042203841be804f0e861d1420f892f02b6001421188410f02027404f856910f21fa43da819b036627aa2b4c033001a1d143a187390b1215fc31a878f0efa317a211c7430e8a107c49783ed01c20df40278211000a1d1c5a3800d0e721ecc43b86350bfe15140bb81a913d6066612d8198883f1d143a18907061a162418580af083e1f040218a32883f1d143a189070089013e00280950e8a1d0c3a38b47001a0c342c485850afe0c2c2b58569084e107c4978b09015e006400b8051009e00cc4f589431466260412d82a121ae031c3ff40e187da084400687450e861ce418685890b0a15dc1858bbb06fe32043c780e10c6a109c20c841f125e2c7458480af078a102a070c3ed042200143a287430e8e2d1c439887910ea1fa43da80e11286006c4f5825b033503863c58b4f0e8a1d0c3a38b4704ba13040704211801a1d143a18211042627ac00c892e87db001404a87450e861d1c5a3800d0e722bb421184bd07da250c35d8cad177632045e9878d06c6201442088770f1e18d47d4821313d60054497478f8e8a1d0c2c485770bfe0fbc2088b1c8f1b02543a287430b0a15fc18c84690ffd1aee3a3874916cd15162c4857706160be43ef43ed8e8e1d245b387450e861d1c5a3873904ba2bb425e800502b203843c6884111221ae433f800d08461e3c3f4880706c2210c483830d0b1215dc17c8bbb0d7615bc2a283ed135e2c740a890c5081515165dd87450e8616242c285770a9a15242a28137163a2ccc59f8bf50816141425946bb801a1d143a18aed084600143a38b47097a056412e80e10f1e1fa4403836306321ce43c688411122))) (q (q (ReplayFast.packedGroup 6 0x21d46a983b907220f5c1a44b178926211441e8591102220044218b171d4d2c9621f888c963b11943324b1b83920ee42fe4b178bca1224189904d06920d1c1eb834b072a0e4421f83b910ea3554559c6a70cc217bc2d84a2f87ae0e42450c3e3067a3fbc1c84897866e22561c88883869621f61d7832c90f702dc7064875862640c2433c3b90721217638a868e90a717945598629108f135c423484187c60cfa41ac4d715b102660aa8098812b056404a4831805e28ba1c2c4bb07091fa63a3906c8d731cfc35c46b38e7e1aca090c1570241047e0ab811e8e4b1cec39247278e761c9a391c73b0e451ade39f86b6813f056c04f409b82b6026a071c15901c5037e0ac80de8e0f1cf438347d98fd21f623ccc7e90f31206642088308fb7210440c47a190821e823b7c7db0edd1d963ed87648edb20d43b6481790ea205a3e2c8750f891f4645087d090a3219c43e484d910621723b5c8830ed5210e44b88528ec7225c3b1483d912a21ea41dc89510a1164642685908adf210c2b74839907a15ba41bc83b0add1f9641c856e8f9b20dc2b742ef8fca0bba12fc7cd04bd184638b85d90c212c461888fd4827f055409f414182aa050204ec15b01392c3e3a39072820b058c0824b098552425a2b2c15b0ac92bb6188908e95d70c448384ae78e8a41a256ec671208d02ce0b180b2815b058c05640b182c602c2096c15f02590cb6188832c815f058c057412b82be04aa094c15f025104be0af812e87530c541d4463f8e9218fa31ec7490c790cae188832a86630c441984459862e116222bc31708ad22362f18392868f0c4c1a3434586260d1222dc31708b50e9618a83a4875b0c541d640e782c2039a1d3c315074d0eae18a83aa8e271d1438946c98e8e1b2239bc7430e6d1b1e3a386c68d8b1d1c36246c38e8e1b0a360c7470d8105460ae81508e6b1d0c39a47338e861cca388c7450e211c3e3a2870e8e1b1d1438640c5862203121a1c3130c4a0d0c315834b0b611ebe44687ae95b31be437a4acf8c560f5c31247e785de15bc83e87e68fbb1f741774acd85de1fa43f34ac9828a021255cc02501420162559c5e50ded2a9631586229547101c439c02b10e52a7e54f8f750c9a3d7a54fc64b0c923d82432c62d0c16104e2c88fb710c910360f281e31d2d08062098575081907ee0fd82f5040123661d9831e915b176c1c8432f91b219c419747c390da22b43e14a9b8766317a4a1c64912852116422859095331d441ca84d7153211724bfc5db1ffd236646c87470e8625fa54cc4891f9d2a3626b845d862e1172543d0bf06792a167f783949507194432c8a7894ff19346234a7da1820cea537d0bf063d299e37d8cac94c70ebc1c84a5b828a42aa52cc08f00d9278e3a2874313c5295e1a8831c90671d1c3a1869f0d3a08dc24488328ef31f6c3bc4a53a0b606023bbc8350eed290e1a887f51fce0c72194c5890b0a0ca41bf4a399842309c1a88c1e91b31d1c3a18a392006236251cc6830d1a2a1a51bc62d1909222e3a4888b146e16bc2d58aca946f1d243a38b130b5a2b32519c19102fd28be28283ac942f1d143a185030ddd221643388849137219c44d49f18a1240424bfc97f1621222e3a48747111526f64de8c2c93c7142437749dd831a1e9a4dfcc81195e124c64e49878e8e261a411c82313c632124c3c98713ba16a44df47ad8e921d143d649ef8cea32d24f5c9eb03ba079461449eba1f22ffa4decc25092630823dfc7470f7e26f24f4c33f13cb3f2c3dc49518df600d2411c3e907de31da3dfc74712a21efc41149e387c632424dec95115b616ac4de49e193c242f45f949e189d213945f749db8e8e1d0c0068b3d0b5627824ecc7490e8a003459b86d11559275e19f860f139b26e43fc48498c8a176437d90270dc6226442443bf8e921d0c1df49c3803e2c0a4dcc88310c926d67d887ec935f1fac19149ad992a1c5c04946358afe15dc28887490e8a324431a878108451fde44b87f7067d269e5fa8c8f0bbe13ac1ca4997909240aa4c3c7490e8e2b7459a85af13b5260658d8a530c0a2c4a4bfca850d0a2c3a4a8c74912a125e623f867492d70f5c0e986268fff1d243a387450ffd258e3dd833e92a3275c3df8ad891131d1c3a1800d138622242d68aea9297051406d49438c9a329a4a0c6710e921d0c5518605154924be00680350bde0a7a425c84b0b2124b680b817e924b18b4613490786160be4183830120cd24162f187450e86295c52a88f18da21b3c81c488b939627342d489b891131d1c3a189c313d10cbe3a38743065e22243428683146d22263a18747065e23643438a5a90e705140454863912e218a427c7170c5a0032423c3d7072920ce8198180904716a44ec48159976329c3aa8c72900f405c0c04805909e1642400c8470b211ffe5a089e30b5e2b923f0c64918ad1f7e36e86d700691b6e36d86d500691f1e2f78ab08f831d1414f8a9f0d9e2a623dac3b317d11ece2f190628f632adc2f98a9e8f5b29442f88a548f4727c430189ee8f3b19247e2477d83922e023bdc743143a16241c5857f07a21d245058a1913de18143c047578d9e27fa023c38b0afe0c04023858907a21d243a2857705f20a34288877d0ef61d5c3c6879395361e3e2f88a9e8f1b0e2c03d84eb0d691d5e3a487450ead1dee3be8589071615fc1e88745036e) (ReplayFast.packedGroup 6 0x4c2b38b6f07220f5c1a283490726136426f8fc5109a2d1405c884317d607040e481c71f521cfc35586ad0b460d2c2628be902ea05c4119818d033a06842da83890c6216242c5830f10ea0af45cb87e696df0c4c1dc83b3206235da2b3c48906920f5c1ca839109ce10fe1dc83b31cfe21d46bb42bf968a413c0dd81bd0bf617f40e982c10c620a6c0c3818d0b6e1a9c35586ad19661f9a009c43f01721b2c0098bc5016e37fa009c591017216947e2884d1f922044400888110861d8c1c98391168a137c26c83d717d60d140e081c71f520d2c1b581710e7e1aac356818d0b6a18c462781bf0ace0afc3f3815b02b2004c5b74c4f83a6062c11b8695059a313c3f34beb9f8a21345a28fc9100222040dd81bd03a6062c11b85fd0536159a5e2c3b9016e2d7469c443f908a20f47e28fc90b222044400884309120d241eb8391077235f45e2843f10ea362a21fc48906920f5c1c8844d068e2f141d78b2906ca11ec21f4bc5872a139c738444d8b4a07042268ba7831a05c221fc313071606f421f8b7d97aa103a21fc3d7072a135c13a855f0ac21bcc088870b10ea0382173c1d71f8a3f242c88811100222044218fcb0bca40ac21f80b91f7e074c0f881f3037606fc0e48275174e40143538e8517d60b9c7448de71b5e0d441d988a085cf07042d1904d00022fa40ba8171046606340d08d0d0726135c1738bc5061e04b40b1805516f93a162f290050d4e3efc0f981f120562fb47428de7076602dc71c8c7d1b4140163498a2f046e06340c44de79efa21046f34e85838217942d1904d00022fa40ba8171046606340d08d0d0726135c173811302be37aa686c1c1075e0ecc2f98b890b6a01645818163061d2fb62f28beb862241625d3cfc51f92179440088811f7e074c0dd8591017220444218b171f521a9c7398b17039221d46b54b4f862619962f29058889b0ebc2f9832d069616d221fc59110221fc4249844d1a1a2fac3328b4f0726139c21f83231cf12d3e1d98d708ccb124c2f28845107a3f144268fc90b22204440088430b4a2fb43538d7d07260e4421f83d70cca2d3c5d34d7d8b4a0ebc594832d08be0d2c5594bed81723a225f5d02b0bca04f45f48d7107660e4c273843f17d62fb418e8bfb06b6337a6b8c0b91cf13436226849309121794422883d1f8a21347e4859110221fc46be8e8518fe0e4c1c8843f07ae2e9c0e081c91a1a35c46c0831d0d4e0d6c3329005199140ce0d0816c9a1b34343538665045205d480ec595206134367be9031063a16541ad817103423432742c4930bca211441e8fc5109a3f242c888111002210c18885a51d0a0e4c1c8843f07ae40c45d381c1039205d46c082291fe31a9c3324e858b4a0c441d783b916520cb422f834b156640c46c04d7da05617945f48d7d07260e4426b83d7012237ac0b0815d01a937ae14290329afb179409e8c7f87663cba226c4890b2220441a483d7089931f61f18ff107212fee87481a10466061c0c48bd785ae0c3a0ebc1d71ec5214e01583dd828a020a0ebc5e510a6075c1ee88011f9622047df80b903e62fec74243dd89263d0a0ebc3dd10a617947b281d7100216447e288810fe23f247df81d3037607245eb901d1e692f5e18890311acd0f7642985e5027a2f5c823849307b92f5e2f2813d10a62f5c1eecbe90b4640ac4008fc511023f247df81d303e206ec0e081750466312c626830e83af124c245849118fe31f45eb90490b223f141888b5d201a20447e4884d17aa35f426c83911bd607241ee81bb0bf620e40eb90d50261411e7bc8e850766139c805428585060a12819c5e50dee1bd4397870b061d2fa6118819f21bd2f5e2498f79209216443f8881117d1214e823903317ae072440085911f8a22044088fc910a540ce24483492066418e1eb9008a0b716940ba4435886a02c2142c285061d41261dc83b31afa2d747bc5047817202dc6fe501d87664072819c3b917ad40ae0f59027833a061a80bc3c9066140160d09003845205b2226c44d07293f3e1d9846106393f36047803e9f870d4c19e4a2f8d1e16cc38a862b0be628bc3104fbf8316061c11b86950e2a18a43118d55885a35527dbc3d70d2a1c543144fa98d2608dc0c4818d0b6e16cc1a585f3145e0d122b3c6950d261cec16286ad05021f3c3e887dd115e159c3934d55844a4242429c1bd037609d40e98852994f0ecc231832290a7214c0c58c1d8e2a43aa552c6910b661c545524bff846e062a5fdc33f07c636aa5f4c323087e0e4a5f1c4d70de92f663b687bc97af21d46b34bd383e6061a5e7c34506960c7a567c1bb072217ec0e98ace97970adc3894bc787ae0d125e2c7090de92e9e0dd85fb1743074c315862496db0ecc7fc839096cf06340e9818696bb009c5adc311000504f6188813c969f08a40e08174962f1794189904c90f721ec58b80b9016e37da5a3c2a903a12d1631981c30bf52c5e58b8eae967320fc4584b338df218ac2fb4b17962e3f147e4859110222004440884316663a9c59c888d0722135c1eb83e31b622d0e4398a5b167f074c13a81be96733a9c2c8881110023f2c1d98ea5062216945ea889707c636c2599c5e5062621d48268b3907220f5c1a2834b16661a9c7584b3987720ecc82c8d4a96671a3c597c5b10e2a18ac3104b298b4a0cc258bc591102212242498b171d96)) (q (ReplayFast.packedGroup 6 0xe2c127907306d21564091832d0a66446621483d11622103a692c59f169f0c4c82a4a638766111e223888c90bb068c0c343438ea2298a009c0131eb6074c2f28b171002210c4408b4f02ee0774692918b223237c46fa90490d4e0f5c1a1862909122172692c845107a200442185a523120ebc19691850c4a101c6f88d7d1be92d3e58b88011102210c2c887f11f8a21342f28b4f15460ecc82483d7068a0d243128629069612243158715063a1a3c7df85f70cb63b72551cebb1f02456c7c240139a4a004c5514daf86b623620ebc80d0725004e00981d69a4b0b9c551c87b03ba074c5518d251b4f02e47384d25962e34948c58da7076641247e2859107ae20343f88345111a0d2c273831d08c236ba8c5c5e5080e0d141a48625098a190421b8389044a089c00e80cd0111369e05c8da69a4b2c5c2f291890b4a0ebc19691850c4a101c40088450172210c41e8d24a30b16943208225044205c2692cdab1afa36ba551c1dd230a44cc0e98f3706262a8c2c88fc510223f244268c4f206234928c2c1dd03a646141898bd51bad46162f29185231316947e28fc9101a21341c88acf07ae07041a2862502e2461e1128640a30b0ee405b831323072d74001802b1a3d46060d8917f8462437a8bec8091fce3f4a8bdc3b90766352e6a58fd51b6545e658883d0a2ef11a47e95175839200fa8b9c59f03660dcc2e4456d8ada204a8b8c3910be6183a3adc3b31002210c7e289b9066618b40f585b3069612f41a2875b07ae1c7c305516f87ae18248b6c34909121a528b5c6ab222e16c28b4c1bb22cf1d4c4354b6f96de41228b2c4d708ba122486751639bd22c446bd516188be3f4a8afc37d15d50dc625490a7068e10ac1b8515d88be116a8adc6a715490dc61a3845d06e244728acc3f70719455e22c845b092a135c1c9839507660f5c6368c6f068a0db488e5155804a37928a9c6f70dde0ab4389515185661c4a8a7c2670d8945361eb83f706820e541c484d70996115a8a5c35311b145261a888d894c716741b48a630689451e1a4834707ae0d2c1c885f30b6145161f18894954b061c0c5818d046e2a9244ac8950675450e1a7848d06793ede7d88fb703014506252845c989f1794627513f81f601ba7dbc1d31f6d44f61d9913b9f8a164440687f122730e4c89ac4d7226944de244833ca26b116c22f8322a2670ecc5e744a189421632898c36906592f3e824859107ae1fc45e7512f8a0e116a896c39122570f5c853512989520d1a893c5a108ee0cc2892c3e3205e448419f512389121172890c4891519447e42d8844a23b13c427d858c94c70f5c531832ca23711cc22d51199d7607746f04cb39f8a164440687f11965111e2238322a22f0d2c1a251158b220f8c4b1511384860622888c12502193ea619983b3220e3f144008fc9101a21344dc8843110243a47d486ab1071443e1f09008a21b1a9c7d451079f8a20047e4880d109a22040dd81bd03a609d40c582370d2a1c543048605220e0e52885c7bb0679307640085911f8a22044088fc9109a0e4c0dd81bd0bfa135c0e982750df2062c60e86f2827b179409e510789ae1bcc37c85f883d718b42da41a583d606940c35105821e057c093858ca20702dc70d51018eee1ef287dc0b91d0d43e61a5831ca0db17ec2fb81c70e0d200e249906c8fa71dbc3f947c98c5a20042c88fc510c620447e4884d0c1a0e4c0df85f70e2a135c13a86f90de51d6e4008fc51086218c7e4884d107115b63a981ba88db0dac844438d86ca0d12127c369068908ae0ef8fc51f9206ec0e381c3037e164441080b9108a20f440088631f620edc2f985f50c1e200c306838d0e76114c05b87a703020a0412786850fae1f4c3e7875b0f921f74115856d0cc611b287bc68d0c191406015887314b605142808083085e1022875c1e3037543a626f83e5072920e6316835f1006070c0e38193876e064a401c1e10e4218321afc62d037a06ec2fc85fb05820764292829b03270ec43f388390d5a200c2d885b303260d7a873c1bb09263b2c2068db516223534870c3b9219543666da8b111a991f0e3e181e6a1a70d2c19b50cf87c20cfa866c3e1066d432e1c886070bf5431e05b8e0487cf3f147e481dd07ce40fa851d08f03010f9e05c880111023ec43b990a303020f9c11d823905021f5c3e887a1115e04fc39380690d1e056c39f908ca1831644408839509ce428a85ec7a105dd42ee82490b387ae21ca852c4d707293ede7e588811f6e0cfa851c8010b221dcc7d8881100de06041ca82c909be0a0409f87a10fad42560ee8180a11f08ec11c87e6908f39e46ef8a5b108e21ca83ec0b71a65205e1f88817107141ce1b48346a0e324f419e506da0920cfc75b506989ae37aa82cc45f066141261d99008a00b1fac46c4e898b3a2bac19684c30a661632742c3110b3a1662723cfe9072137fe0c887a69bcf0d2c22f90889b173f140ee8fc9037534361a8833c99670c8c2238392989f07241dc8ad909ae0e4a5f5c1dd03752f161d7838d1652117c2294b9786b20cf256cc1bd0bfa09d456c42bf816e3892009c59110221fc400980b9057e39fc1d9839116df0f5c2b3c3450696236215fc5911022004c2b38fc5109a3f24400888110862dbc1c9839109be13641eb834506962e5c15f8fa90d4e02dc7234b978b22204436588011102) (ReplayFast.packedGroup 6 0x3adc2c887f1091913661a18ea6892302dc70e443f87720ecc6af435788c2383a173c17302e20984157823483ab0b9c43d401383a6004c1ab859f10ba075421f8f991db607746f984d91f0616443f888d906960d4c68d81b30042028424844d983aa004c1ab843f1f323f1440684d88c6f088431f44d98622349c6d4443f83a63d0421f81dd09b2167c7e285911f92203442687f10c6e06cc799914b19f518de2f2817103822b3c1d98f3289b33f147e4880d109a313c6c2443f90ba167c21f8db909b23aec8248fc50b220f5c7e4880d109a1fc46278d4f1fca452c67244d990ba167c21f8db91f8a3f24406884d189e2c446a7443f87c6412475d84179f8a164440687bb228907560e9835710ba004c0ea8417092610fc6d384930b221eec19f83d710e6375a223c3b31f8a164440687f1088d12460b88173055e032221fc1dd07c631f482480b907723afc72a8b5d1aa5105e76581dd092237b41888bd521f507560e9835710ba17942cf80131f8a16444008fc9101a21343dd8881087e18dc24980b9108220b40ea91891f6e0cfc1a5841707ae0f7c31487150d1e1a9439f84bd0b9606cc5928e6707660d4c4468acf16be13640e3908e964b21cc551cdcd14c70d4c669482d8b2202e43f88fc5101a20b45318e4a905b16443dd849310821fc40e9833f07ae21cc6d98ca71b2118de0098357087e3f14406859103a618dc41680b90fe2298c73c4999a0920e542738e78905b3f1440685910fe22e8c85990491e5d18de21f85910fe2074c42e81dd0a333adc246cca71c1110fe2c888210f763f14426880d1f9217942cf81d307160c4405c843f0926451444b83d7178a18945678637038205c42e08123065a14cc1e88b5d1622369221fc0b903a6217475381dd1cd210fc6cb43578026074c1ab8b251f8a16447e4880d109a1eec3f88519189e17942468aa3176e31e40ee901113320f5c71f882d07ae179446c8d7318cb401c05280a3212218924ccd04907222ee419d8c651ae637841d780a106960094041802100b2013c0a681af133131e65db8deb066b200444088430b221eec7df8187031a068419a8bb9a09234241ac833a976f3e045db904907c637c2551c801108616443f881d31f2e35ec7bb904907ae34bc0c38625031a06843158d0b06b616d228cc5910fe23e8c7cc91491f05123607481d30d963f142c8880d0f7631e455181dd0a3242cc246482d86a20d646b98fe51a1112368248391072a0cfc6338c63076e0ec429f848d10592ede2c887f11f02360c73f904907ae3f9228cc5910fe21eec7e2880d1be237845dc8bb7076641241a8831d228622341ef83d90a3220b641684ec9547200444088430b221fc42f28ddf1bd640ac7df8187031a067c0d08e3f21da39fc551833587ae0cd4312862b0b692a8e400888110863f1440685e520920e546329069154539fe7c0914b1a3138fe6f891491bc137ae2c887f11d76452476c4ddf9002220442185e500be0f8c81790ff2092135c6328ebb154640ac5f48dea98f33f147e4880d109a313c4008881108616443f881d31f2e35ec7bb83b3209222341eb84d718f234be76381dd1bd23f946d78d0a98f331ec63c85e520562a940c386a7033e37ac7cd4b2580260d5c5928d2f1b533a3405a8e3e9a5f004c1ab8fc51f9220344268c4f1a5e16947e2880d0b221eec8a28d859ba62c446b24d2f9f8a3f24406884d189e200444088430622074c7cb8d2f1d8e07748b14d439fca342a697c5e5154a41343538f9a964b0c440098357164a3e647e2880d1a4f40c45ea8d851be60ee4670c3e307212c967e28fc9101a21346278b2499bf07040b84cdd9fca3392592c8011102210c18881d315b2337459281dd17aa40c46944cdd8bca0c44552904d0d4e40c46c34b25a062353a56cd0311b050d5e1ab82be892316443f88fc5101a298c7bd435786ae0b9c43d81dd03a63f142c88fc9101a21343dd8c4f15b2349c24880b9102e0cf419f83d7164a0d441ac8d411fca3372592cd451cfa3f941a98ce0902f16443f890471a8639e482483d71fca36bc66f44919f8a2034249848b0922411c59284e707260e541db83b30762316c62e8816964b16443f88fc5101a350c73c9049164a0d6c1eb8fe519bd349e2c887bb1a4e34bc859833e9a5f3f1440685910fe2298c7974d27a176124c7974b2587662c9418e4ba59b52377c2738ff495b33f1440685910fe21eec1ab82e710f607745d28ba3067a2b641a880b71b292e960ee84931747298c6ef435785ce0d5c43d4ad9816e36721abc1d503ba3f147e4880d109a02e46278357087e02dc5888d2e86af3f147e4880d109a313c4008fb10b2202e43dd85a50bca349c19683af0722223426b84df09b22b640e081c702e2063473f8da9174a36ac5d18493067a0f641ab908f02fd39fe18880b72305349e188834b2312349c8188da8993f0c4464f8bc51cfd4626249833c9cff16941888c9f112e365e05b8d96993f124c8188d26887f0c445ea44058bca0fe618885988027074c009885d087e349464f8ca11db607746f983f922663e0a1fcc24f20e60da41fc84051d1110fe0e9801310ba34948c4918b03ba10fa5a1c42d068910fe8c48fc50b223f2440687f1017210fc1c8888d07ae135c1a2834b11b237945a18e7e887f02e421f518ba2663afa8c4c59f0626)))) (q (q (q (ReplayFast.packedGroup 6 0xae4332801309be17947e288011f9220344268fb1037606fc0e181c704ea3cd41d990490726135c37a86f90bee10640c0823b047231243f142b98cca004c26f8a2f07663f148248fc9101a21340df8393189e135c1eb85e5076609d437a86f90bee18ac31282b907c63ab40f98dd485730ecc2f282750dea1be42fe81c11ace3ab47a183b30572202489642b983e640ac13a83b3062e1794826838b1fce216c56788af0dee1bc40b684f10df2068438985f7057218ac31083f701620f2c02e4acf8c3e159a517c01309be3cd243dc031000519960098a2f0cca07747e2880d0b221fc458e887a922707045d3487b89be3f144068fc9109a313c18b8dcd105b3f546af472f87ae0cfa332c4df0cca3f144068fc9109a313c4008881108616443f881d30bca20b4489887b076641246d78acf07260f5c0e084d70c521894397862b0bee1be437a8bd7050e0bf415382ab212205b4219843b031a01742da835116dd2f5e28b869117223304552c1a1030d21ee4008881108621ec752491383a6137c332882d1f8a20347e4884d189e200444088430bca017c55283b320920e4c1eb83e300ce019426b86290c4a1cb4397862b0bee1be437a8b6f0d22054414382fd212210cc21d891296df36048ad8d4c954b200444088430b221eec2f28b6f10f72a943538f38905b3f144068fc9109a200444084df0bca21ec75283b320922b3c1eb81c10c4a0d14416864102da2e4e17e830304692e4628b86911a412dbe8928eb6945f004c51784df03ba3f147e4880d109a313c2c887f1151a2c761d99138951b0c5c6ba8fd51bc528be00985e509be074c3328a2f1f8a3f24406884d189e20044408b1d1f7e12247e2880d1e6a0ecc5468392963b3af47648d5120920f8c1eb8c651b7528be40088810b221fc47e2884d101a21ec75e8ee1076641241eb86290c4a0d241a287150c5612241a585f70d1e196c18e487b830e3efc0d0882d091245341a3482d8c4a461c1a24691862e40c2332c5e50cc70c5c8264517862e2f5226fc3170cc90cd67f29007014606d2129cdd51622359a0eac26b04c2054406941a5855e08541874013802607547ad40138026069426f81a5002627740ea8335034a16447e28fc9101a213400981bf04ea06ec0e381c30382211441e88011f621eec2f2817102da094c2d182291e660ecc824888d09ae150437a86f905661c4c2fb85170e8210643318d2519463e6c8a190a28cc71d0464c81311f2e21dc8a1883e84a72c5c0e381c30382200444088430b221fc47e2884d101a17940b688af0e2a198c1d99049111a0f5c26b854106920d1437a848906961be415987130d1e1a5418e85f70a2e1cfc129823b0972106462187e68cc73e047c286a7228e122434743358b4a06940098ba2834b17940ea801307162fb419a859f0cc606940d1887b10b9198e2cf8ebb20923f142c883d71f921fc40dd81c102e206cc67288d906960d4c1a28ec6866b2fb42f281d50026198c0c68fc50b223f243f881bb0d2206844168a2f163a41246d78d0b066a0f8c0f98e3e963b16443f88a2f0f763ddc19a8bb907c607cc6f04a2f9cfe3e5a416c8011102210c2c887f11f8a203458b87dd0fb63e146d78d1c8fbb16443f88b6f1f011a464008881108616443f88fc5101a3b6475d83b320920f5c348878b1d8d1a462f28b1706923b742448a2e8cc72fb40ea80131f8a3f240dd81bf038209d4422883d100222042f2817102da168c11486632056061c0c481f303e208dc13087dd115e1c5441686910d4e3e146fa8f9b07c64122457c6f70de214bc8a8482d8e2a187c8b647dd9f02326c64e83b3061e40341598be28cc73b6476e8ebb0d4e0ecc331883520191f6e88686a70912451a3e8cb9317220c3a3e7cbf317e20c3a0eac1d5057d0d0e1578c6d1d7e21740c4821506850f9e2cf8c83190a3b2c0d1885d02e205cc0c48215055e0d0e1308bd683ab004c0ea84df0686075400983e68ce719cc37a43e789261b2c7e2859110021e9c7e487bb1f6222040dd81bf23120cfc05c81810386071c1ef823b04720a043e787d1115e1c9c347873f0b5e31243ee41d5802607542cf8fc51f9206ec0e081710346431a1a1c01306860f9c26fc59f17450f9e41683430bca004c63c8fc50b22200442283e71f9220343f88843107a06ec0df81c104ea137c44684d713ba1f6c653816d04521bd437c8e3908c2199a3edcf791efa1a9c0b68e2d04522c7226fc1c1076617d42f98f791efa1a9c2d9866307e3063480143e780260d0c41686cb1f8a3f240dd81bf0386071c1f381c71f8a20344268801110217946938391111a0f5c26b84df09ce0d2424482750d961bdc37a87150df21a542fb823b08320a041f887db0fad349e1d9910287cf3f147e481bf21820f5c1a4848907cd3496353866298f32c5c5e2c5910fe238746538f2e976f06ec0e08fe302e12e8e4ee848c905b0d0c009882c945f1a9c5174b5f8b4a4614112832d164b10cc848482d93ba1694246c17103823ee21a1c5e5071607542cf882d068612340d281a310f707c40c482e721b6068c2cf8795000205cc0b88be9055e425c18784d98b02162c0af81630796015a246cd2509190d0e416859f0cfe13641a181a50346436c0f8818902e605c4157826121260c3c0b0815d0b0e12cc06a482d8b3e217426c8b4f091b) (ReplayFast.packedGroup 6 0x20347e481bb21960ecc40088431372441c2448349068e0f5c1a5839506be139c73e419384560d0c0098fc5137220341ae83e7032645c41f08c7f0cc9064e1ae83e7038e070c0098801108616443dd8fc5101a074c0f0819307220f8479780131f8a08e485d8dce832743a40c3818d0342064c278c493219d0f9e074851886bb13c40e4831300263f1411c83e683270ecc2f98c5d1ef2316c68381eb06ba064a28cc0131f8a08e4426880d1f9206ec0de910703a6432c13a84930766211a278c313002620044218fc5047221344068fc90376441c0e990cb0912061c1d98347031a0d2c0f58bd51bc508ae00988011f620d0c36584f10a32077c0c0822b01721f24737422b9f8a3f240ef81bb13720ecc2f990f7045514662c887f10172392c6538df689e3004c7e289b9101a3f241a184f103be06ec8b883e10a322f12332c7c91e8515062ca80028a33004c7e2880d03be26e47e481bb22e20f5c0df8275038208e45d185930b460d2428c88af13ba05b228cc5ff0cfe1c542ad87370c1a0b7c31688731ba913c600985910fe213c42a083e10a3115062c887bb2092200c75b44f180263f1411c831309e207241f3c3e7000513c67e28239109a20347e481bb22f6432a245c3e1072110662af84088297052c0f7808a86e3132407343438686004c7e282390b4a0c440018371091607040e48171031a068c27884191a9e00946dc44f18172106469e80251b45122e188800306e23f142c887bb109a20347e485a50bfe06ec0e981df219621741d7832d06960da475590e70172433472643719f8a08e4426880d1f921694013802b06e207040e48171031a068c690841983be1e9a1b8c1bb03a6077c865885d077234821a1c0131f8a08e41888003068607241f3841906e10f9e013802b1a450d0e188800300263f14426880d1f9206ec86583b906860f9c20cc0251a7e02e46b243e79f8a08e41b8cdd3017202dc6c7434380263f147e481bb03be009c1a1436d8e0e227c846435f8c5a16c4341860a8687004c7e2884d101a3f240dd90cb0772413c11c859110421eec18c802b06be34a46958d2116ee0ccc1a1435f877200ac64f8d288687004c7e2880d21d22004421884d1f920d7c2459106847326e44068fc907d2078c0dbd1710375004e1a181b70b3e08e4009836d0e123f142c88fc9101a1fc40de81c1039205c40d9837108323d1479b8cff06a60f9a20cc66507220f5c18b83450696000c8ab845f063a45546bb43e791b23cda1b8c1b70b3e1c242d3823900260c5c1c5824f0a82000c5878025159d0db61a181b70472004c18b836d07ce3f142c88fc90f7606f40df81c903a621746a98003224a00946de436d9f760dc40df4343836e167c11c8013105e10647e2880d0df20db47e2880d0ed6106441781b70472004c1f38343076641241c983e301ea2dbc2788ace96df0724020436d9f8a203420c882f036e167c11c801306da1be63848b6f0ccb0c5c1dc83b31aee3f546f2436d905e06dc11c801323161be41b681c90cc90dc60e9885d06e10db618b859f0b320e2c1b684f1862e000c0128d6886db429c7e084a909f60d1c1b6840e883320bc0db859f0b4e08e40098317087a1b2c2788fc508321c245d38d471faa36b25d3c5170d2234b2384c1dd174513c638485a7087a1b2c1a184f11caa1064283845b0fde4582384c59f0346436c42e818902e21c240b9482f836e167c2d3823900260e2c1278fc50b221dac4068541105e07241dc839301ea0102417c38b049e20ba5b7c0fd072520be3dd859f105e45145678b11161f02d469c4acf816a367a417c0b51c6d15062c887bb1f8a203421e86cb083215047438d47228a2c446d645418a2e1a442a04419909a20347e481c907720e4420c83928a8334b48928d7e89db072485c44198a8206ec2fe85fb0a3a082420c84ed02624354417470985ae0abc10a826103fa0c3c28b8bf686e3303c60883708687167c6378ebf034605c41a18172849f167c18b824f20e60da42ac8123065a11cc88c46f98b3e0ebc1d986f90346436c0b8817322620d0a37cc3b31d7e0da443e41b7836e137e7e2880d07660e4c2c887f1226a004a0dbcfc51f9208e40db81bd03823cdc26f880111023f1440682390026169437c817502e20e4c13484d70e12116c1538477046906de11c81b71e6d28be244881988be11620dbc4df0df206da332cfc51f9219940dd41b79f8a20341c984d70b4a09d440088811f9208e400981b7037607040ba870988b6117423984770912454437987150d1e1a9c7b541b79f8a20341c883930a822134009843d0d9606dc16085fd0a3a0a6c07e828109da20643eb46f989be211441e8801108608e400983af1afa2ca423b8f6a8ccb3f14406839309ae06dc8918c1c89e339543488d5289bf08e47b144a18b4a07040ba8229075e17d4594845f0ccd0fc62d2831708ee048c1b38365161e447433a84570e12128211cc013062e179411c82b98b3e166211cc6650026137c11c85e51f8a203440088431102211441e8fc9037606fc13a82b9109a16443f88317209a13c479c42b983821a9c15c84d7111a17cc2fa85b307e23492278c3b30726135c37b86f50e2a1be427885f685731a9c15c44f188ba116c244845f0d1e16a418e42b98dee1bd438a86f90d1e1984244845f08ad08ee283845c8473)) (q (ReplayFast.packedGroup 6 0x1a9c3474bc58bba06ea5dcc461135d2ece3a4874307fa18825d8c7bb06752ea65838cb693e327c43774ba78b0a15fc22a847c974b07940be4ba38c8e11842294b9192862dde65e86430c8e32fc2538ca896df3f5c5e14b0f9fae103a56cc1df02f929163a289d90c0a291451e4a8d862616241859031015d29be44f87e494cb17146134a5d8fd60c8234aca5d0d2929163028a4493033f843de46f98df21d243a387431301297e3018a6094bb22144254a478fbe06f2522c6d114b929064108600947f32742308cac9477287485a8ca4943b11842348bd0927f24fc51d49f589620d2249fc7490e8624fc52049dd86160c1c18082f92086200c5fe49999856078c5df4969985e1c5c616493f8c0628fa453ccb10e2e32ba300c6010b2122562f19008908f200442185b6905f208c4174839a06e0e4240bc3e907c22ed23eec30b060e0c0417c87dd102e2eb45fe882f93d640b240bc803120a40b460c480383c6077c5d547dd984243cc4828c8a8acf1d243a185668f67077c7dc47a389ae09d4379475b8d9a1b3c7ff471f9f9206fa37cc6710e921d1c3a18a5f0c06299236ccc8f18ee0d4463046d39f9219447e246ab991631d41a88cb08d5320343668fc48ccb1b4c36c80348c13178c3a28743063e1fbc3f8880d0b22223432284d70dde32e22b3c5190f4627d229fc30b060e0c0417c8b95171a0d445c445198ce21d243a18a190c0a28721dfc7490e860efc3388a450c06291a250c351094113c685f833a89c31d4c0df44a194de0cea223c29f0d9e0e4a20cc57b0ae6133c264909887e314ac28843e5856a07421aec21b0c7d0cd64ce80ed12d10a5616e815084a7006c13780e6849f18b4115d11f0bf507861f481e3036d07665d88bb30b1906c60d88193002607840ec859f17463a920ecc0131f8a3f240c981b103c206fc13a81bb0392070440088431f6208e44dc81d9151a18b43068715045606340b8816d0b26168c457422b82f61a142d941d98026064c0d881e11f8a08e475e81d90f9107867e28239109a203418b81df03b2432c0e48d4a83b30c5c8bd41b1802606c40db83e107d207642d28fc51f9206ec0e48ba321b1076600981930bfe0e2c1278013036206dc1f48fc510023f2442181bb0392094c22687c883630d7400981e303be3f14406884d03620f846da8b111a9a072487041b18026064c1ae822b108a20f42c887bb1f8a26e4426880d1f9207640f181e103be16942ff838b072a0e4426b83af07720edc1d88b29065a03148938b9108be11bc2398375066a12840de904f04ea0f940b981750362039c5e586f30e2a182c2f786670cc20a5412b86a9083224fc0ac87e70a7e138444b8e4c87cb08a48a886670de617bc38a860a866b2254766422b9f8a213440681e303be074c2d2822b0722432c1eb83e1038207246da817102ea3534134833486bb0e2c0c980130bfe093c0f181df03a61694365867f1f8a2004406884d108608ac1c890cb111a0f5c1f283db0c0e182433881c10392135c2fb817102ea2e4428e818d04d20d741f88447091a0cd46a8448d8d4e16ca223c5f70e7a3b848368c1303d616cc45384bd107d0fc61f8823305ee057c0ae857917b60a1c39b814286bb19fc5d48dbb07e216cc3538dbe8457211441e880110860ebc8938ead1afa3ac20c9c19306ba08aa1f3c34b0b9106de7e28fc9101a26e40db435d834621740e9859f09190d0e13a87b28457064c2cf80130b221fc4115834320920f5c1f0835d0ace3b1a1a1c22b0026064c2cf83431d760d760ef8ba28457111c1a1910283270d0c009819306ba0f9c1d9904907c208ac3e484f0845741241f083d70766200444085910fe23f1411c884d101a074c86581c909e236bc1158de91a8635ea278c7dd1f2d0f9e1ae80130686064c40088431f8a26e44268fc91f02319c631862d07ce183c3e483d707c20f9441c916b1eed0f9e6318c670b221eec0e983e71eee0f845528bb887cf074c40088811f8a20340c58187046e06348b7875b07210d760098343032616443f88fc5047221344068fc907ce0d741d99049111a0f5c27887c9037e03f4745435d9002210c7e28239137221347e48f8118ce318c75d8de10c5a077c306860f0f9206ec38f83e1075e0ee441c81c11ae61aac012835c87cf004c1a181930b221fc47e28239109a203428c83e7076641241eb83e109e21f247cb43e79f8a26e47c08ebb07ce18b40ef8fdc8a33004c1a181930b221fc47e28239109a20347e4833306260f9c1d9904907ae13c43e481bb03922b62278c3b303a6077c8658db91db207246d78cdd1a9d0f9e40088431f8a08e44dc884d1f923e046338c631d76378431681df0056183c3e481bb07ca0ebc1dc8839038235cc355835d80b216cc05081911a1108ae8b781d317fd064e1a1822b0326004c7e28239101a0d740e483e709e20e4444683e109ce2e94823881703a61f22278c5910f763f1440684f107661462278c4f113310f9e1ae81c900263f1411c89b9101a0c4c1f3917107ae0d2424480b90cca1f246a28fd51b5519961d98e7d17ca2f9c7d443e7900222047e2880d03a6061c0c5818d046e45bc1c885f307663f144dc880d072a182c273873b1cfa2f943ad435d80263f14406884d1f9206ec86583b306ba0f9c28cc3e11ae10f9e1ca84e71ccd0d760098fc5109a) (ReplayFast.packedGroup 6 0xc2c17c85990bca1bb40fc85010e021d3e5ae847e8e0316242bf830b07a202bc1a5832d138519e62d387490b120c2c1838901130e06d400f903117aa02ba07fc7450e8615fc2bb830101fd146e01d85a9001a1a0420ecb0718ad03fe28690650de500ee2d4800d097a0d2c2d387490e8a1ce42c485850afe15dc185830706020be408180ff109621142c8881f10b620442fb85f9075e1074196851b0212070c0e4803b07660edc5c4839507ae152c2b78929068a2c0c62f8005205e027c0ec80a1125500ee2d3834b075e0cb43a48745166e1b64630831b16460d1c24484550076323207fc03902060d2c2d385890aee03fc1d785f5065a048408486790e021c6463083bd171e0d142cc85e5161d1c661d988050b221d4c40881bb072a25ac3388c6e8e031b64402859107661d4c4088c5f072a25ac1f08c6e8cf31d143a185970e9d048664b83b318e9042661183b3183d040e2ea85d7184503fe8058c4080771d1c3a284531746117c090403986961d1c3a286cb0cf200342e980390da21b3c36686ff0e021bec01d80ff0206042480581218cea324a084c7490b1215fc1e588451fce2bec00687470e86117c4ed869d15ee1a0c1918c728207422408481031096207c22f875502421224229900b1919048600687490e8e1d0c59586830d3a315a084c6cb0afe15dc28587550207402c64940ff801a1d243a385890afe15dc59a8ab515fe1444081810907a203a44bd89a900660b3c2a7812112061e4201dc0390cf2003436886cb0e921d1c01d8a31156900ee01c8679001a1b3c365857f0aee0c0417c803b01d2144414689d880770d2c33c83af00720cb42e9800d0076152c07f800d0eb6318207fc5a7069619e41d78039065a003401d871921ba1bec3a387450b0a15fc1d986d91926129c4bc403b86960ebc01c832d04ae146c25e841d0dfe1ce43f2803b20a203fa28dcb4b07662d3212bc7b517dd03fe365834b0cf2003401c86cf0dfe1c0407f86fb0b4e1d1c3a2825707661b64649867513b60d1a12bc00d0e921d1c3a2874318c231c41dc86750242276c34e89710d06437207fc3af0e9225cc1968121077a0ee4630403b80721bfc25e8739083a1f34451883f0b5e17d437d8679001a1b3c1a5803b007219e400686cf0e92095c07f810313420b3c09f4257875e00e437d8679001a1b3c36886cb06961d243a3874513b20cb486e86831556276c33a8aa9063631c201dc89111620034365857f0aee19fc35b82e504ae1ca42ff803b0a160c5c83f403b8e92261c512816514e900e62e98679001a1b2c3a487470e8a1ce42bf8577168212f401c850b166e19943ef854313c2211455b80e910b617dc2fc841d0a3600ec4be80ff0ebe26aa01dc157054200ec83c475f82aa0b3c3af4903914604fa106c20d0add00e63a287490cf2240c2cc85a706961ffc59e86cb0b1215fc185830105f217ac5448ab7051a2fb434881d107a228b401c8b0097db0d2c8944a898e8a1d2433c89030b321b2c2f585a706962cf42e9857f0aee1b6c3ef8845166e216c28885f70bf244a41a587ff00731a4428b87450e8e1d245a0800d0b120c2c17c90ff015e07dc495818300722a243428b9c967b1d143a489030ba61b2c1a587470e8616242c2857f0aee129c34e859914622adc36d87df108a2cdc42d89db0bee313c591831b0db2317c1dc902f0a7e3f5c0ec4a9d8d9628c618082f9051119e662086790b5218b42f886fb0bde28c459e86d10d9e2af4365830105f20a2436587470b1215fc2bb8a9d17da0f2c3aa850a967b1b2c2c4857f0aee0c0417c829f07962af43aa82890a162cf255ecc2b148e32d2518c6cb0e8e1d0c18082f90db61b341448abc8cf331042ef85a90d960d2c3a387450b1215fc2bb89e70cf218b42f98b050796313c518850b1676199427288051f8a32843a9880d15763092518c45f0b1215fc3a28747160a0f2c18c85df0eaa28c440a8805108a3f1441e8753101a198465a8abb185531763d38c149577177c3a48743072222341eb87df2082189a518c6cb0e8e1d143a1830105f22aec34e46798e8e1d142ef86cb0e8616242bf862d0cf22c142fe83cb109a0c646278fc50cca205459d89db0d3919e61d783b3065a1d143a38a3118de317460f8a4702ca191433c8c70948f177c4028fc50ea62034523896b8e921d0c0dd896b072931762ef845f18ba31c4322866118c720f44224c5d8e8a1d1c5188c5b82ca19da55dc9db16761f7c1448aba989f0c440914c438bc61d143a18c4298931914629479f8eb21e7a621c6ef0de2135c13a903896c3307c1ad8b6093cf0d2c3a387450ffe16b42d489e6983b06840b84c138ff20cea607c6430c8e32bc5ffc4a719392fde3218590979b31c450e8c6908ca2f325f9c7490e8e2b544dd8bf18b562b4a4efc1830d3d276e2bf857708aa142a4d9c7eb063915b62f1856c90b340d442c456d8ada0e420e5c9b303961f7c4ed49b38e921d1c3a289df0fbe1b3c55b8abb0b5626ca4efc74513b22fb42d589df0da226c25f6c7470e8a2cec3688aae902b191440a4b3d8e8e1d0c59e87df15792f9e7dd81b892d325a46144a978fbe1d143a18a970d9e2a5240ac6490c9a20525f2ccab06a232125f1c7490e860c2c17c81f903ee10043104bdb8c9e3eba4f8c7450e8627c25ebc351083d2f460d08b028d1f))) (q (q (ReplayFast.packedGroup 6 0x3f2c3f8833d18f63f3c62f40ff988200e42d387490e8e1d142c485850afe0b5407f85690796307c1bf83b315862b1450085ab18b626da07fc2d50b4e16242c280ff0ad20dfa07fc2d51882175401c87470e8616242bf86930eaa309419683d119be063439285b510862004325864d185a03fc34e47258d260c442f89031184a1d142bf85770a1a2f7c2738ade8d2716242bf83cb183e18761d9863085ab00e42d387490e8a16242c2857f05aa18743aa83cb06fe18c4344c5f30bea2b92318c7490e8a2b0c2f88ac68c3b1d1c3a282d50cea07242c2857f170e1d3c808451d8be6276228cc5e518860d560e9862285ab310401c835505aa0c5c3aa85990baa16242bb8fc50b223f2440687f10376074c28e84090a322c74637451d8baa1d243a185e5148e189c090906285ab0d543a28c410baa1d0c16a8fc5148e3f2440681bd12d609d426b86f318b10b561aa8c410baa00e42c4857708120b5428cc5a70b1216147e28fc90376074c2038387077d0d563a38c410baa00e42d387430b1216142bb835506fe0e1c18887550b3229fc62c85e508123144316800d080e06ec3dc87b71086218c42d85b1211617ec34083e120260ee434e80ff1719101e185830103a614640e88aa51fca200a1aac0390e921d1c3a2840706aa2ba43448ae486ab1d0c3a380390e8a19dc28e861d19121a7462086cd0c6218b434485ef06aa2b12318c7490b1215fc18583011406074407f83cb18be0ecc561440780721d1c3a286770a3a18743278c410e9216242bb86310d122b9436684070bfe0f842048aca880f1d24473859906aa2b0c196840707661794637468980721d1c3a286770a3a18b42d58689140e05944e046898c3a1d1c3a286770d9a17bc1aa8a010c6705944db43558e8e1d0c2c4857f07a20f2c188859901fe1a741aa8cbe81ff1d5418885850aee12cc62c900f206203fa318c5d50e921d1c3a2830b06022b8c5028ae90c6218b431981d10d9a17bc0198ac500a601444b289270a520a94383889d114a22ac3ac87230136151c450461d8e921d1c3a285890b0a15fc2bb867f0d121a0456d8ae315d212cc2f7875507962b1228ec7431112059450444e1845206340b943f98e8e1d0c5b2417983a6077c0c38c0880771a0434189c880731d243a18179007200ec2f286230c42074c1eb8c410b4e310c1fc8a38883b310c610403b82f20c2c17c803b0b1215dc2048c510df207f42d3857f083a1b648bc851c883b10741f08c38883b1d243a3862d162500e601c8c58880f0ebc196812082f300e462c8b4f18a22fb4623834b007610740d8864b02f106c62ea85d1192105e6185830706020be43168bc71f8a20044dc884311020d1c84585b30912074c0c68693030e05e46048bfd209206c21aac5e5196d07664f58bbc820712a407f403b8206076401d80390696316426b87450e861bcc18082f9050e0c4c2c48577068a2df43a4874306160be420385e503ee188a081c1d906960d1418985890aee1c9430e803918b207641a58345080e1c940e983d70076135c2d487450e861bcc13a835518463244081860f09c221aa1aac7450076135c3a186f303b20c4c1aa85cf0b310d5613a872503b20d2c1a2840706aa074c1eb85a90eb630a45b0832d075e0d8a3adc1bf0f721ef443188110c1e0e441d783b3065a31ba392c1d906960d142c485770eb61c94207475b80721d243a186230bca3162392c1d903160d2c1a28347080e1c9418984a917aa03fa392c31320fd0d561a581d906260d5230ec40f0c3a1662356c57f06020094015812e86ab06840b890d102e5076601d84d70b4e16a43a387450e860c0417c81d906aa1bcc377869f0b2e17943568677050e16242bf824b0e4a40c41e8472586160be40fc834b0e920cb45818fab21a227cc52646ad86aa1d0c3a2803b09ae076437785e50b9e1d1c34f86f304ea169c1a585850afe1ab47d7824b100a1d4c392848121111c9651c8fab037d1c060e989991fca0f42356cfdf03b114fe0f18a508a372c445de45018e921d1458a865120110d560ec85a700720d2c3a387430b1215fc64b86ab1916040c188832d075e0f442cc869d091231f45b741d9807231643a2803b09ae1d0c3778c390b5200342cb85e50a021a0c35385890aee10242e785a70e9216140ec8a39184630a461583e10eaa12cc58641d986b20d541a885a9001a1a0434186ad0b1215dc20487450076135c3a186f304ea12f41a585a70b0a15fc4028801108a16443a98fcb10b6204428d851d108206f40df832d0392074c58181d91fca14fa28ec34b065a1b6228dc00d0a861ce42c4857f075e0f4428d8b4d192217dc5a285fb0e42147415187e68a3721041c881bf07c2074c5de8fe516e114062c48577081216a4006803b0a8612f401c87490e8a1ce45aa8c95191232dc809835520522c541d7851d06c620fc16688b10e4900ee2d4800d007216242bf857700761a0428d8501197e32546168c8906a20d646398b750622166481485e5075e0f4465b840920260d8c0e981e31fca2f02280c51b0076163c2d3803906961d1c3a185890afe1a742448c410a021aac645832d075e0f4463e8b11178514067ef85008cf30684011450180761d0c3a3869d0d3e146c2d385a90b5e0d2c3a285850afe3ebc12580cf0cea03fc33c8501062211fa280c5850afe) (ReplayFast.packedGroup 6 0x1eb44f58187031a040c1d783cb064a0e44405884303d627ba081c30b05f207f42c48577081e1eb40e0810318520fb42fa8adc820716242bb840f13d60d2418582f903fa062c0e081e319722a9408180b12141076e2c4857f06160c040e883d10ef61eb40ed8b9903c62e0a0edc3b903920fb4614410986160c040e883e918521e0c48b806513d9004e32785d501fe004c08482d5080e0f5c8248b4f18e904262c480130baa03fc01c857706160be420781fd059a04241f48c6f185232e41d985910fe20c7426f846103b504262ea8109209231ba084c5890afe0f2c2ea87490c5a07840848aee859b1d243a282cc802703fc3a487450b1215dc18582f906aa103c0fe8013059b190c32381db0c5a0fa480086f883b732dc2538ca08027175407f81db07d230a465c80131751076e2ea9009076e0ec42ea87490e8a1ce47e288011f9220344dc8843072a135c20e8b49185218b437c886521162c5435886af0a860b340ed87050fcd10762ea87450e86078465c86f304ea11340de435581fe00e420383d706a9101e32782d50baa200444088431f8a20347e487490e8e1d0c18582f90c4e18840e981f70bca30bc0dd81c10fb605c44ef8cbe86ab193c16a85d51096214440088430b0a15fc80483af0662117c5598b4f197e129c24042d5969e2dda07fc0390b4e1d243a185890b0a31042ea82d501fe08141aa8407083a189c31081d30bca14641d7832d16220e1c2a38c2f17860f8c19d87f50ff220ec7e4844d0375151e3a487430c4e0c2c17c81f70baa19142a383e3083d151e5d68a470a7f070460e45198e861d2431085e50c4e074c2ea85190a362eb429f8bc28a370f8c41c45198e861d247eb8620883b0d5416a85890aee1d62203c2d506aa081407f8c410b4e16242c28577184210741d7832d070e14641eb840b004a101c0508c8b00b219140e08a468a3330842ea87490e8618842f2854719151076610820501fe31042ea87490e86107431085e5191619147e28fc9101a2aea20ec20501fe31042ea83d70722203420389971915101e3a487430bca188c0e9841c86ab081407f82d5188200e43a487430b1215fc1e8851b07ae14646108b8d080e0ee40e485e506aa15b228cc5d510721d243a183b9170615a428c8b9e8c67074c621456987722e0c2ea85468a3717543a487430c4e18840e985e50a360ee435a8b830a8f19144008a471086113228dc5d50b4e16242c28633070e146c5c18b9f0a7f19147e2900b1f921f7c0df451b86160c040e885d50e8e146c37d8c2f0392284c36981ba8a370c2c18081d10e921d1c3a2830705f22c1450a8b010b5607246178c1d0c8a1e9c5fe440786160c040e8874518422e3464581c907721bec50a420581fe310401c85890afe15dc204840707a208143ad83b917190816185830103a2169c3a485890b0a146c1f083ed0e4a08141c3451b86160c040e885d50e8e1d1439c8b990f0230a45a8868903920a7c1ec83df142a14fc50944078b1215dc20480ff05aa310401c85a70e9216142038387065a0ebc28d87250b4e16242c283870baa0cb41d787008a7f1bec38186a70d5e2ce4391451b8baa1d243a38745184228dc6428ae515c61d3c56544078e920c2c17c8569080e308451b8c8516222ed40fe83e90a7d101e102851b0baa1d1c3a284070be617bc50d8b190b56273c0b28a730676195449e44078baa1d243a387450e862c4c58a86a70ca232dc7e28801101a3f2c34e8489112d08161db83b10baa1d243a387450e7218b41f0800d16262c5435886af0bea19743828651143229c47e2880102ca26e47e589cb2116433410282cd080e151c5a487e68eb717543a487470e8a308451b8c8515fe2c04577874f8df6194433887c9215915a62ea8569146e321428083e916222ed2280c7490e8e14022b4c5d50ad21c06344851b87c6146a344c7470e8640241c88643101632dc7e5869d09120cda2b4c5d50e921d1c31683e10a03140458940ff9882175407f80390b4e1d242c485850afe15dc6438689070e1d3c2b48409196a18b41f08aef0e020d8a3a7c5a70b1216143448387188203fc6158c8705aa17543a487450aee0ebc1dc8b9b0e9e102465a862d07c22c542fa840722d2422a3a7cc2b190e1d143a185ff0e9e3f144008fc9101a3f2c8a28bbf004a028402c81c1157a06f44b587a319791d3e2c485770e9e1d66588840a8e9f1d243a186210bca312465e468981fe0b5462085d500721d3c43e85699856321c34485688e9f321c3a485890aee102465a87258c5a0f8456546899856321c34483d710711a263a487430c4e18840e985e5197a1b6c332877e8ad31d243a18fc520123f2440683d707c232d455d86210bca32f216acc4101fe00e42d387470b1216142bf83cb06fe0b54244856918e20ecc14f8ac50d0642a465d45698b1215fc1e585850b4e0dfc3a387430c660ecc3448c1f0ad2190c34e90dc8ad317543a287431f8a1c647e484d7037a09d43ef86f302410b5601c85890afe0f2c2c285a706fe03fc62082d50ad218cc349c3b318691a263a487450d1118ce3a487470e8a2b0c5638ac50c6219742d58a010c6629aa2b4c3170b0a16242d3837f0baa0c2c1808c8718e20ecc31888a114022efc7ea81d085ab16142c485a706fe15fc23e82d518e20ecc51d8ac085ab2f6c2ea88010b22)) (q (ReplayFast.packedGroup 6 0x1bc41aa828680770664180830b0afe02640e885770d9600ec80e850e845716242c28cb918ea32f46588bb308c20dfc3558bf2807715fc0cc85a50b0a02642d1847d02ce167c20381c70b261d243a18589007608ac5d9862306fe317c6438c8117c6118437d851917e508ae3a487470e8a31bc65a8cab08c21bec5918b270b56275201dc57f033216942c280990b4611f40b3859f080e071c2c987490e861624199837f0076188c6378cb519562f942308bf2807716142c4819906020c2c2d2859f06660dfc203864d00760744014859307560ebc0b385a3013215dc5f183f9096608ac37d8cbb195a124c3df422b8bae06640e081c3a23e17f201dc19906160c040e880290b260eb41eb87430e8a1bbc2bf85a50b0a02642d1847d0b3e101c0e387490b1230a46158c27185e2ecc31186fb0ba630841bf8a3917c600ec11541998332164c0e18bb318421d0c3a4862107ae02643118be307f226f4616833f0f76101c32580b917be0d542c885d3185d06662c981991766070e0e38c508333101c0e385930e921d0c0cc8c850bae188c0e98be307f232243258fb90b2a07244fb8b8c8333071c2c987490e860eec0cc84070132164c3a485890b0a15fc5f183f903860e5c24985f10b4a168c2cf837f08fa40544df90f115a50e5e0e185770b0a02642c98be307f212cc0cc84070e9216242bf81c90be217d457b8397173a0f142d1859f06fe31cc23e9015195e0d44568439783861d242c985d7080e1d0c32588011f960e5c3978620872f071c2ca89f70f05070e0e38c510aee161404c859317c60fe425981d30332101c3a487430c4210041eb81c30926123c2eb8bc103761ee47e4877300de0e5c1d8800c872f101c3a185ef07620a7c1cb8a2908963f121d8c407038e0b3c39488b10f4202e409f41c38e86164c3a4862103a6101c3a28a211446175c2f78a0d072e1bbc50f86cf197e192c7dc4199838e164c3a4874318a2188c2eb81990132164c0e98be307f20fb47dc4199838e02642c987490e8e1d143a185890b0a15fc1d885a50b46167c635837f08fa32ac51f8ad70c46070c5938b23069a0d4c5818be3026206840bb887913aa2a2c0cc43b18b261d243a185a707621404310862307ae164c5f185a7080e02642c485850afe16942d1847d06fe14642eb803a8a33169c5e889e6807700d43a387450e862ba456b803b0b5640544ef89c08a03101c0e380990e8a16242c2857f0b4a168c637847d06fe32d45f2846115ad0ec60e385930e921d0c1d883bb8c4631421d8c59317c608ae2d387490e8a16242c285a506fe2b945e887fe838f02641d881c70a02071c04c822b0c5a167c64e422b838e02642d18ca50e921d142c2857f0b4a11f46348a1d1645071e2d185d1076208ac32685470a3218b47e2884d0bee211441d800d0e3a1c6c04c87450e8e1d245a085850afe169423e8b23204a070c0e38bcd0a3e12e439c846107760c6c5a987e704b616d22a3c3b10df6168c62945198b3e313220ec0350e921d1452f8a5484570ec4115841d076208ac01a86fb0b36314a115c22b080d140637d85a31949101e04c8c468457101c1d885010c9a1d1c3a1869f046e17441fc8c030a3208aa292c84d0bf5146630288068a03164c1d7857f07621b2c04c85770a02143c01783a909ae19343a18747080e1a7424485190b4a168c2cf816b02ce3e9c29285470c5a31ac6568a411745151e2bf858508fa1d243a3874516822c8c53d87ff147e197c7c445258df6314a28cc3b10d961d2418082f90a3217bc368828913f914662c987430e8e101c34f87490e8a28b430289f304962f8a280c6cb0e8a0c2c18082f9075600bc014828d03a21aec3ef8756880f0ec404c840709be1c5c4a185a319761bec2cf85d1195e18b488f85f889bf00342f78034880f101c38b859f083b168c20e44079286101a20ec00d006a18b453344078ba22114127885b195e17f42cd86fb19750ec604c83b120350fb662b864b188d0ec662c83558b26278a16acbc317821c5c00680350c5a1bec5dd859b177d04be6148969025e00342cd8924825f30bc4b48951185502662c98a170b2a0c2c18082f901320244418828d045a04bc0fe8fdb059b250449f412f8b2a43ba04cc593142e10f42ca87490e8a16242bf857706020be416684a90512000c017802d00520e6c1d1822d2102054484b812f012602642d2859f045a0c0417c82890e921d141aa8ab7155a3e9c16a86cf0d5502664fc89ff129a27ec4c185250a861b3c07782cf01310d56116830105f20a243a283298be61e3a16ac22d06020be414487490e8a2a4c54a85ef151d0b362ca845d0746000a102c5ff0b1215fc2bb838b0812081416683e120d6169454d875a859b17fc1c582050b1215dc204862d0b4e1d243a38745162a2c4c32d865d161629c419481691115004e2c4857f07960ebc2ea8577081e1d243a2839110162024431885b059a18b4845800d162a14042fd900913321b342d08012859b16242bf83cb0b4a16242bf83cb075e175418582f903fa15dc20787490e8e0b343d681e3184e00dc2e28c210696146a166c5890afe0f2c1d7830b05f20c1c18082cd0ada309c01b90db184220bc5fe42cd93d6078c86d8c2682071d1c3a282cd13dd004e2c48577081e0c2c17c81fd03b603fc1a280130baa00e43a387450afe) (q (ReplayFast.packedGroup 6 0x6ec2b687bd07c22044608888d0122179460c84e509d6302c28b8bdc877f301c17c830706020c2c5fe81f7175643fc1f189eb0ad90eee3a4874514aa0ec62b685ef14a10e5e00c80ff190231045dd83e30b1216141c38577081643fc65583bf00260cb458141d9900607621b6c1c917390b3600c8b4e858b00ac56442978c921642090c4b1049900ee55880ed12ed006601d8c41007616242bf906b0031021e275827f2075006616685930e861d2400c862107ae188c0e98c43010e16942d1859f06da0a5c01d85930e861d2400c862107ae188c0e982cd18860484043836d0bc61d141d984df18e223c432282c5166e17cc52342c58766021c01d84eb09ca095c3488c68852f178c2c987430e92006431083d70c46074c62185ff0e8e1ce42b68391053e0704404881310b61d4c0df8297058a0e5c5ab8cb1197a2d140cc85430e4e22cc56686b107b62bfa1cbc2750fbe0b521b6c03b0b2a15fc2bb90310a210b36043901d059a00ec2c4857f0aee0c0417c839717be30bc288828d09d60b541e585a11856191480642d58e8a0a7c57e86d10f810b361d985a5183d04be2f986ba810f0be42c987430e92006431083d70c46074c0438c4306020c1c18590668133177c27586452015021e04c857f0aee00ec04385110b120f442ea82cd025e0b540cc412f813204ba16ac0990e86164c3a480190c420f5c3329008859b164c3a487430032188c180909683331d243a284228133021c3a185930e92006431083d70d6a1e340b585df072a16841dc8b9b0c8a1d42043c03b0b1215fc1e885930e921d0c00c862107ae16942d1859f02d60a7c0438099195a32f42ea819903631b34804409983620262102c85b101106c6043803b0b1215fc1e885a502d6066437d812f8b261d243a180190c46074c31083d7185e2e7c085c1c90ad902662d2816b0b3e1d0c2c98749003218841eb8cb10baa191480440878b4a05ac2cf85a3007616242bf83d10e8a059c0438cad172a32c437d8a150392309a043c16902ce16940b5859f007616242bf83d10b0a021c08581a1071202642e98645025d05ae185830706020be41dc83b3171104be3a185930e920064831862081331ad404c410b8b2a2f5418585930e921d0c00c862305f207da043c18d0b4616942c987490e86006431181d30c420f5c63885d507660e4440588091f623f9c6d78b73034205f460a40198b1200ec2bb8019081e40442ca8bd480330db40b58585036216f42c485a50712068418582f903f200640b383b10076164c3a287430602042c043802b050e1bc431a822d0599042e2c28589036205ac2de85a506fe16541dd80030216429c097410b8b26042a097c36d036205ac2c285bd0b1216941c4803b02d206841bf85a3080e0c2c17c81f902ce0ec40c68b91025e104c2e882d513ba08141f48a3518b9104e0d885a50b460d2c01d8593192232d463787810c11101e2c28589036205ac2de85a5160e0dfa1ddc36d0076165443d436d82d616140d885bd0b1216941c4801902ce0ec42bf830100ba42840964205935a325a0d8c16b02ce00ec10281b1192205ac0c685890afe15dc2d285a30b3e41ac0b48c611926323c31683bb06da0ef44228b8f107616d41ad86d916d20d1455c840e87db0f4458883ca854716242bb830b05f2103c0fe8566840b167c2d1820484b7391c7e9420582d600ec2c4857f0b4a41ac0b48205195632b463583b304b60a7c1dd8c0f160e0a8c453420582d605a42c4803b0afe41ac0b385a518a6081463783b301330eec1ed85a901310f6e3a38745160a17c4509420598a605ac0b48589007615fc83585a50b2a15dc185830706020be43168205068a103c1dd83b307723f545c443bb8e921d1c3a28b0115fe1974536436d8e921d1c3a2836d14f619545a043b1807616242bf832707950e5e3a187450b26408a1b6c7490e8e2a0a1aacb11172908ae83d8836838f18443248412837344ac1ca4179907621120b5c589007615fc835859f0b46169462885d10e921d1c0e38c611926323c316822b037217d40bc86510cb228ac0b58a788373323c6498c610e921d1c3a285890b0a15fc5a087ff0d4e0dfc64a84a7191a11f42308b2282f300ec2d28c610ba216242bf906b0b46324c2cf8c8f0c5a08ac2c987450e8617d437d8c970de209d47e28c231f9205e40dc422b8e921d1c0cc8aff138a194432d85af1365071e2c4803b0afe41ac2cf85a30b4a31442c987490e8e1d143a1822b195a31ac1d9829f04b6303c5838caf0e2e32c437782a316022bfc0e38683174e2bda151c7430e8a164c37784d70ba2180c3a8838e84b7162401d857f20d60a7c2cf85a3195a17443a487470e8a15dc20490e315e60e445788aef10221944300422b8b4a1a4c316800d0b1200ec2bf906b0b3e168c2d285d10e921d1c3a187390b0a066457f89c504b616bc561837f04562d4c1aa8af5097214841518cbb0d6e1a744488fa715de152c1ed883e8547096c38b87210d02093c151820b06d90d5663885850afe117c23e831d094e1fc465d86810b2108ae3a4874715fe16142bf86a7038e194432d847d108a129c7f3831d18e5071e3a4874715fe196c57a41998e921d1c3a28b01138e16ac58240998c62280201dc199080e071c04c85930e8a1d0c2c2857f06020be42d285a30b3e059c23e803b0456) (ReplayFast.packedGroup 6 0x2442538c2d037201240488093003200e462085df0e8e1d143248c2b0eaa19d460f845f076626ca0e5c19102f906e602480470122129c0498019007231042ef86450df630b435388011096210c42885b709c234920d8c3411661024e0248c268123012462085df184a1934272804718820064048845f20160ebc1d98331183d021e22f90c9173611945bd40498092310404384e509ae19943ef80190072177c365874503623f144008fc9101a210c0de809301fe072c54b818d0b6a17cc0f5832915760c9422d8ca08127021c2c4857f07a20c2c18081d101260c042c4857f07a21f7c36582f90d9e0a243a487450f6106c604386651882177c3a487450b1215fc1858301079606c40b581d1053e1b3c50a8b011f8a40247e4880d0c062aec3c141b18b1215fc1e5808709ae1f7c62084eb09ca1b2c07f87c1025e1a4412b412f876631a207fc04706260c0417c90310519021e62085df0d96011c2bf8577010e144428584a701fe04bc3248fc5101a06e2097cc41008e0c4c1dc9031173903fe02384a71882177c3f0900a810f31042ef87450b1215fc07f83cb010e0e4c14f86a915f9021e07f8c41025e177c1d98c690c9a021c38c82750a3904be02486cb188203fc51889d9008e129c31683b30be631bc40a8a4681ff011c6208319036203fc2538815025e09d42ef8086825f0c2c0d883af03b20c040e8874513b204bc04941d9836203fc365874514622764348822d0f8d06c6365830b06020be40d8819905aa0e5c0e841b180920d540d8832503b106c600c80391882177c0238745068a2b7c1eb81b083b331042ef81d920150e5e5ae828c83b300643a3874503b10d5600c8049007231042ef87470e8a1d0c14f8ae1064a402c0ecc675189103fe00c83af20b231042ef830b060e0c0417c83b901fe1f440ec8a7f010f021c7e241d986160c1c18082f904fe2d743e740ff9882177c023864d01234064229848906920f5c7ff408791323f240de85f50dc5012662085df0d96011c00c804907ae0d24244809103b20c641aa8397075e0ee45ca833108be276c1d88c9d010e114c40e8fc9113203fa1d8d0a7008d0e5e02381d906320d54048900d18810d563268bff10290766048804700920f5c1a2834b1882177c7fe8c6a812331042ef84e509d61f7c3328c9d17ea13b43488b94809331042ef804907220e544d383b909ca2e543488c9c809331042ef86cb0afe15dc404880f1026216c44d87530092142c64e864d09ca03fc6208c9d09ca19342ef80910da2021c58d8b9481ff1b2c18082f90dc606f42f8828913b1021e023831304fe021a048cc410bbe011c18985890afe137c372829f04fe0f44043d03117e901264068c410bbe011c2538354808f310400c87490e8e1d0c07f804702ee02440438c27190232c42f1839703a6012431383d703b2202c4068fcb067e122434e83558f3a32ba0ecc749072e074c3a1804702ee006407f8087184e012431383d71882178c0ec835507210e5e00c80ff0122021c6588c27008e05dc62085890aee0c2c17c8397081207e48718904872f011c00c80ff010e310461385e3012232c41d8801901fe021c6208c270bc6024465881bf072e1b6c3a843b18e8e1d0c3dc87531f62060411b869f195e192440243979882006407f8087184e024465881d906aa2aea043c1d9010e40420ecc091008e05dc62080190e921d0c2c4857706160be420581f70c4e0eec1df81d90fba30a2048c397008e05dc62080190b1215dc205809107760efc0ec8c21105e2eb20ecc17706160be40fb87490e8a07645288a550be20ec21dfcc41102e208c5de43bb808e05dc18582f903ee16242bb840b003203fc6208c2721c601243d683ba872f40441cb8087805600643a487470b1216142e385c503662d6c1c0404798821d243a185890aee0c2c183830105f2021c1eb84090816011c2f290ed0c4618cc5fe4047808e0e5c86d8c18808f0e5c36590db00321d243a383970b8a171c2c48577010e102c620858506160c1c18082f917fa06cc1c083111622000c0e8807d00fe00ac0234397803203fc626435598820ecc1dc835518d5021e00c80ff077e30341ed8397010e101a1ddccab184e0c2c17c8bbb03fa078c1dd40918bca0242203c01901fe309c62087490b1216142bf830b06020f2c1bf8c6b07660a7c505856d15de2afc0e881d30c0a2f945818fe521fd0e5e00c80ff190231043a4874321c60f8c31381f31775021e18883db003203fc6408c2718820c2c18082f9072e307455281d103a62c448188bbb03fa2fd41f18086872f006407f8c81184e31042c485850afe0e1c19683af07a22c445dd839707c6074c2b643db803203fc6408c2718820c2c17c81c103922e5460e83db06222c448188bbb072e2fd41f181d303fa021e04380910bca32c21edc5890b0a0e1c00c80ff188215fc1e58c6b160618721dfcc4100321d243a385890b0a0c2c183830105f2171c2e290db17fa06cc1c083bf0efa2c44603830b05f207dc5d590ff07c627ac3d643bfa1b6301c17c830706020c2c5fe8c41077e07dc5d590ff07c627ac1dd43bfa1b631041df83b917021d1c3a480190b8e06cc2c485c50b0a2c441c043bfa1b6301c3a387490032310417c830706020c2c5fe85c50bc60d2c3a183bf07b6074c3138c1107c220e21edcc410bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1162148c2710fd10a3e2ad82db0d361cca146c5d703750a1615b871084af135413980e6845b131426980d884231e54389420d839245d45ec81ba83ff135436441d98b3e05ba0d2c50308b50666296853308b5003600681a482f700345fd416b801a3a220aac00d220904be006911c821300341424103801a0842053c00d014d024e0068b8a8123003484d4087801a163203ec00d061d01ee13f8dfa80270a3c1788290801b004c00685e913e1011e4f2833a806f0ebc1eb83a8806b00ec4d2401981de2582006c013062a00642cc800d0026179c628400d80260c5400c859918b200dc3ef85d3008e004c18082f9006a1b3c006892f0be20e64483828912822f9a01acc59006e1f7c3a4874506020be401a80870bfe00d403e896900321d243a3874506160be404981f900f629841eb862d01222992049c7470e8617fc01a807d16ca25a2048c7430e8e1a742ff830b060e0c0417c81f917fa01ec4198341184101f662c80370fbe17fc2e9804700260c2c17c809100fa07e403d8399208a07045f3407d98b200dc3ef87470e8601f45b2809280fb1d243a2830105f201f2049c0350c5a436c453409198b200d401b87df0e921d1418082f9010f181403ec289156d01ee56e841c806f0c2c183830105f2419c62c80370df600d438b830105f20a242e987470e8621241168c570d3a1a7c244807b0c5a181462680190e921d1c2e3818d046e011c402903502f6436c601407b98b21bec2e98047002600644ec85051f8a1644623884d10422e8c2fc8453186a072422f9021010d00de62c87470e8600dc34e8c570e861d1c34e85ff00260c5400c830b060e0be44278717125e01ec12681f9065e0e642cc407ba1b6313201bc0190e8e1d1403d8c530cea117c62c807d0b0a15dc62b8c35109e1d5401b8c4c80fb31642e9804700321d243a385910fe2315c4278717189a137c87c85c4806f00dc259407b8e8e1d0c34f830105f20a242ff857f0aee0c2c1fc81f91fbe1514068807b00fa143c1168a3c80fb004c18a857f060200bc086903101c101ee0ef8c02808f31643f08fdf14fd00e62da89130bf5004e009803918b1004e00980470626310400c857f0aee0c2c183830105f2000c04980250056074408183b900f605ac3ae807d0a1a1f44273809080fb011c2c283070952429c03e80e701a9040e00c80470626000c049802b0b3204bc1858301004a07443568013125e31043a48103214e3f0403e86ed03322dfc5fc8bdf03920552081c0470626000c049802b160e04bc1858301004a0744009892f18821d242bf8577060e0be428680911f8e04240aa81c906da1f44325810282ab07645084109984a139c5ef4093808e00645a78092820731042ea8b8303262e72049c09306160be40fe804718820c0443a8a8d03a204241dc89f30f022e0c0f18b788127011c2c48577081e429c17c87450e8615fc180850d050e1bca009c12f0126011c2c4857f079600dc62085d50aee0c2c17c840f03fa004c1a490a7177a2eec5d684b10df218b45e081550019004e02385890afe0f2c01b8c410baa00642bb830b05f2103c0fe8013068a0d248538c2919560c942588103032632da0edc54f059e4272009c3e90025076630186050ad906e6400884303d506c6283810e82130c2c18081d10b1215dc17c840f03fa04245bc8bbd054607245d641098b1215fc1e88c410212076a0ccc7490e8a06643c987490e8a0cd42f8899b01da259a0ccc9f9129e03b44c241558d02064a097c2cd008d03fe03180610ad9024e2c4857f07d901260c685b6807301242ff85890afe011c01c803707960c2c3658c410aee0be449787170126055486e816b094e142c09784e503f203fc5224155812601242c4857f008e00e401b83cb125e1c5c00c87490e8e17141a585c7031a31042ef86cb0aee05540cc850b094e31cc60b831f0fda1fbc7d8880d02fa19c41c74155812601242c4857f008e00e401b83cb125e1c7438d85ff00321d243a385c518821d1439c830b05f2136c27586cf16022c14302862f0c06293c57981ff01020d0402f899d15f205540a084b70419066649785ff0e920c2c17c8afb0c0a07e45254093a1b600e2048c7490e8a02445078a270bde2892048c1c10e921d147de81988093011c01c803700321d243a385c50696310486d8049012602440d880391882192400c87490e8e17141a585df200906c632487470e92006401c85c7031a171402380371882177c3a2874318e2301437d803510021e9c7d881d302fe189c34686850361024602480390b1215fc0238037079600643a487470b8e1b2c62087450b0a15dc0488c7318e2129c37d850b08fa31a42728afd166e2cec58f85f30cbe289c0b28a768123310401c85a7008e00dc00c87490e8e17142e3818d069616242bf83cb00920ecc04885890afe011c01c8037079600643a487470b8a0dcc3658c410e8a15dc5ba8b73094e1bec2858b6b09ca2bf2048c3b30bbe23643f687ef0ec62034008800f088e1d243a387451602024458240938bbe32d463786452009024612e84c1084e084c35c813121aa223a024c0470072436c87280190e921d1c2e28373060e1b2c3a28585009219d4073822f13b60362024c57f0d9631042bb850b009213946234049808e00e42c4857f006e0f2c6208a9d0d260b5201cc049008e) (ReplayFast.packedGroup 6 0x3bc06380f500320022077c8df02ba263c0af82cf0592050c0768a80818f057c01a895b02ba263c17f8581053a0a9453480ef007500260b0893b02be256c0b1892102ba263c2c3815305de423487a889f00122a4414880fb154e12ec06380de801343d43cb84bf001103ee3278669007614a438340f582c624841078213136203ac55640ef8cd61c4a076c5870af20c1417b86990d8e1d1c8a7409f8b160c2430a863e8013002421280e3022e027a01ac0f10069035e3738794806b05740af80f7128d00662bc815d05ee058436580350e66006434c869701ad006601a858105fe1b2c388815d02be03b400c80fb01ea1b5c4a440198d9615e417b87330cfe1cd40b1815f0a9208f400c82e501de2424213841b12ba184c4ac401984fa130412e858105fe1b2c38880190e7a138c26e816302a6057c2c58309045620fc2d3889121221adc37e87e705d203bc484821312b90ba60b1815d121e084c4c8423d8b020bfc3658711003209f42bc82f70e6a1ccc33f82e9047915260ae815f132603bc4af401982ba057c00c42e982c6057c17280ef059624244aa84270c2a2572172c16302ba243c213841b1322184c4c6427d82ba057c0b0893101de24d211ec2e505d2138c26e8153098220fc448854881db1b2c2bc82f7006a1ccc33f858105fe1c440b1815d02a6162c1848161047a424435c80ed131e2484558893b155e2ab439e82a504ba130410985bf125242dc566813504f3159408b80de81db058c0ae815304f209f430080ed1346269448a861f13411ae60b1815302be05844ad897712ea242c499897304f209f430fc73d04ba13041098acd0b7f224c2a4c6fb0d6d08f6365857905ee00d4399867f0e6a160417f871102ba057c2d385bf04f209f4367823d12ea03b44d1423d8c0219fc0b1815302be1cfc12e84c10d72221c44788930f96435456686d104561b74076854d0a92242c4b6896f047a081c30f869b12a51b762ff816302ba24543578207134218544c546d18bfe058c0ae86d101da2454357841b1342184c4cf46d18bfe058c0af890b0d5e106c4b9861312d91b3e2c082ff0d961c440ae815f0d9e1bfc4bb46cf81da14a44d2460182ba057c0b0893701da24ca115c73f04ba130411586b88b7f17fc0b1815d02a6057c0b0898f12422ac44ad893b155e1cf4294825d09821ae4447889121aa1abc55686131542153420d883e81d7162c18485bf212100d60ae815f0286160417f86cb0e2200d4300815d131e057c075895a806b05740af86dd0da200d2300c15d02be1b3c00cc01913290b5629882d482b71d0c300415786a241c201ec15702b600f23a8c26b0e9f133c073474983c6177430747478e660a8c39b405380a6146223cc47908f6021a3a2c34902060d123a1c34708560d2239cc3ab08520eb2369c1c907721b4a397c36b068d1ca62ee85908acf14b462784310acd1c96282845c8e470f141d347218bd2454a38ec36721110d56214819908ba0d5422d471b88de2baa38cc5d110891c0e2f383ac8e033f144dc908a8df3068c2e44121860a057417b816101a6048406a46ed8e561882338c4610ce22e8a372c34b003d1b6e0ae81610f0d1b6637d864503851b4e44685e31fed1b3615287068d83166c35e85ca80f310bc03c426984d209840c4454b88d20d6c35383210a9616da35dc02b028a296c086853101c11ad61b983448d63008c00e84c50872021a245c5db09151abe109842702611ab612e84c105da20a404e46ab862e0c4c18a85590816160c25946a98a720f2a349c263042e060c0da468982a212942ab845c8997132c26183468d0f07340e7807c8d030ecc1b1467190360c822a5c7f110ad048e18983410a960cb429981228ccb0d2431286270bca0a3a32ec6411686424232dc3b51ab1196626386c08cab091c0c54651a05602b231ac1a1183a2a94815817303e2182400646338342167c42e8173183a18c60c482d704c20032317c5a502e518760368775182518262de8605803a041433c46038e1e1c4c2b8852f0e6e1bda300c389068d16ae2d585f78bee0fa41f78f3e8bef3d441f18f448beb14bc38845f1885e02ca2f7d03304c242ba2dec265031116ae6eb8dcf07c237422c6c1a304ce062203cc21900f202ba2c4c35319c5161626884cd024515fe16d87328aef18842b4c6290437086c84845678aa2021c26284c30245152e05385590246130c04345478b4a2ca41d5832d0996154c295842b010d040e2a881028a8b18b42fd4543876a0c7a28fc55d05291476537870684b70ed412d45198a760382280c53701c113860ba826902e1137e0d7817089b706bc0b944b986b60c7a253c08f001d124e0d08446891f07cc0c5447d9e860d4c79a44538a66021a223c171055e05ca211c4b101b110760d1818887a70a9c0ba43cf87a615f41e744138abe1cd2203c7650fe50fe63b0877087db0d4c18f41a7834e06121b6c36d0b6d0f6e15b807c87a3140c22e4103898a040a1dfc3e907290eee10e82a900f90ec623483208733068c2e5439782c605840d0801c871f0a24086436d8f76215a1aac4c3066b1564043432f8e561a72194c6230c5235540c34325807e003c3b18768861f140c1d5430b87660e42183cfb11f960cf4343817e860300940508ab905f3015c16ac2b502590b3626386c6854717943ca429f8956)) (q (ReplayFast.packedGroup 6 0xa2c20d44e789ce3b5a209c4130d3917e642d85f88073174401c47e7872e1f9a01cc62d007119ee35e867a8fff077c5db47e98d7a1a720a1c67b028619da3f3c493154a068460e818902e6085416b826900f918c642e81a302e618c40b847e19df6192477e47df9bba19146ec400d84d200323eec23302e918162f386048fb717a42cc47d99ebe190c7ae47d39bb619246ee47d19d6a192475947cf9cea192473b417b983a2a9410a817a8f9b163c0ef8fad22ce183a3e4c5d51fd91cfe3258f5481e71cfc07947c789621a823e0c2a704691efe82585fa8f6b174484546418382190214ed17d05391ece2348e168f331e6441547b18bb616421d5c50907551ebe1de81170f060c8a3d6c64d1e951e8e29283228f43175c7784193887a192c0c9436387d20d8a209c6a105b6104a3cec49b068d099e13386c88f270f8c54288408c830ebc55c463b850a15a431d86408f2318ac142478f9fd21e2a3c6c7ef1f9209723c4c1c90e791e1e2d18f1a8f0b168c72047838fa601023c0c72b0ded1df62d1877c8eff16946af477d8c8e169479c477b8b4a3a023b8c5a51e691d7e0e48fd88ebb092c71447398e7221123adc01d020a008a3a0c4630e811d662e88f1e8eaf118c2308e448eab118c2308d3a8e8f1694780408d869602323a2c3bd0f151d062308e188e7b175c0de47399fce1e2a1d6c509075913c61a984f0811b0234010473583c60fbc4eb47278e660ca2391c0a100a91c7e0d08bd28e37191c7b247138c8e389a386c5930aed1c062e885d71ded13c627883ec8dff0d4c19d46fd8c9a3772377c6471bb11bb61a983b08dcf15c42be84088a4b14943f746e386a6346236ec35314f91b6610c807c8ad3164c395856905091b46261847e8a77015402c853b025902c6058805c886b015421a805a8d9f09b436446cd8fd6054a243c4c3090d1ae637d86e28d6f0b7c34f46ad85a201f2335c2d10cd5125624a84cb08b11a662ea835320091a5e275900a866b0eb439c83348cd70b4c0c546698ae215cc24346518afa160c24346358e561bba30ac4590c2a1172319c5d10b21187e12581888c2b14ac24346138a5e1c32306c1d30e3d18262ea87eb194d18161fe83ad0e8a0ea217cc2f900b118061a98320873314ac29983aa870b0e641c28df48b7f178c1ca439988c20e622c2c0dd00210d561a990c284e7140c1398355075915be26684588acf14ac04345658d4a0cba242c4b1068d120e242857b090515262ea8b1c8a8f175489e451d876632ca28ac35114b9144e1d98dd089c713942ef8fec83af075c3f744dd8d4a1a8225fc3fd13e912ee05b8d928837143c003439988d2366a1c2c46108c63682187c5e30e110c2e0d0860482b3174438040f382b203ca127c5d1049d06e62e881b8836f17540db41938baa064a183c5d520910556013815485df068430442ed85ca1942174c3110acd0b961cb86348247169409142cf8a8e0ea2165c6431a490ade3218ff08473175411c41e18baa0782150c5d516350a762ea830a852314a436642858bca1bb213ec3790e3509e6014872284e717a4187425d83920a3212ac59f0731094e2f18390847f0c5c4184053856a014a11ec3970c6508ae268829083ff09cc0ff421186221612107c5390509076e2698252838f1694196419b860e16da0a9c35b0641050e15b85350e2104e61898598826b14542b885128237092c0c54119842a07da07ec209026103ee10b82d7030607da07cc2ed047e1f2c3c240f58aaa1cd2079c4c104ba1e22077c5dd0f6503b63ec88a881d717640e340df8956117206bc47708b5001e0ae815f0222001c5f040c7805a0c54001409f836605c204ac59b0d7a171201dc59b0d7a171a01ac8630c1900662e986d880130fa40f1856c800f002407e80068013001c0ae815f001203cc4a2400981f2001e0ae815f006a263c0038aad00120b3c1658143013e28f2004c15f006a256c0ae898f11be162c1848007155a18fc848809500760a9429485ff02c224ec0048aaf098209740778163124200640a980c70286153c39388b1116620fc566841b040e2a8430b8a3c818f162c184863f02c624840ae898f02a6027c3098a3d1542081c2a6841b0fcd025617f85810e220a8c389400782c200d449d8009155e130412e80ef02be256c0b1892102ba263c0a982ff0b02084c213809500761c4438980d7018e0a741508119023a29a44fd90fd000e05944d840d791be058449d8163124205744c7815f059e04d416582c902861ab451e8a8101ae001400386931361031e063842704261f9c177811b21ea037a063c213018d025610984c104ba0a9404a80c7827204dc177879721ea09e204ac2a50a52109c10984c104ba1f9c2b781351252159408b8094801303bc01a88df02c224ec0af895b02c624840ae898f0032161c182815305fe1604063800904b2094412a89b1150229a407580ed155a050c213854f01ea1c4c3628291007619fc5488529097e076a07ac1611276057c4ad815d131e054c327866f0cd62a9c01d852309761472077c03511be05744c7801902be0bfc2c5858106121d0439d873d16b22ab40a1803b0dce08448484009806a03bc06380f502c224ec0af895b02c624840ae898f0032161c182815305de423488490f5113e1ebc00489b1000e0e1455380fb0d92169c0cd4009806a) (ReplayFast.packedGroup 6 0x23862f388ab878a0b3a454c64b127a4622452c42f01652226215808690cf12b4043484999ae20c605b8cfa905f33d41a88cf68f6711f467a8cf706a233f223ec47d0f030d641ad8f2e8dcb157425943f787ee021a36dc42900b11b6645281508843108408f46c9817237e235cc7b31dfe119470a46b18e823c12356cd6f04fe34fa343c145021919b6109809c8c63000482a41b181aa036c26781b08c0b051406a45bb88be122444742ab821e0aac14443958bb20fa44448394806b18b401a88008b1717943c04587885216061ba832c8af31564196842908a515be23b800680870c4c04f81b300860dca0b5c59d065a0f1c0b5437386e600822b5c4e51ffd159e2eb85d30baa3c52003c00708b11426215843705090a2e4708598845f13d40434103851608ba003c00702050036003800c89b3001c36c4453800e114a1edc00707b5125600388a8866b001c19a4479800e1ab21e6c0070add0eee00388aa873f001c4174397800e18c20bdc00702f509ce0038272871f001c4244389800e1812184c00708f10c16003868685ff001c35842e9800e0ba2091c00702450bde00383ba859f001c167416b800e05aa097c007025d04260038108814f001c0534093800e024a043c007010d01f6003807c851712a400383490aa61d0c22c84950acd091633684cd03fe1b2412280d884e3092c0c486a10b7609c433684cd0d91096e2c7825a84cb05144a581b581aa06c613280e68327174c2c841638c8a1ae20b0c5d50721057e408848a82bb0ed444641558f7a217c0de85fd0daa1ca2090c5d11061046e2ea886680cf0ebc0e34007851613640d880070b0e058c0ae815f05fe162c2c082f700ce046c1cb8287187a05545b18c33170a043c01583cd076a2ebc20d808f0712312c1ad89228237058c0b0811b003a06cc0da411b82ba057c0d8811b021e0e7a08dc0010235019e14584d9062216940b880670346027c08dc28b0362001c2bc816305fe162c18482f718360a1c61e8155180204845b18bd5170a102c61b8baf03ee0f8c0ee808f1239019e14584d90b4a05c418881b1000e057417f82f702c2034c60d8289050e30f46258bd501f62ebc0da811b072e31545b18067186e1b6c0c98c44836b0c141848c01024206d41c78c36851706c4003815d02be0bfc17b82870ad6043a0d8c4d702ba058460d839f051630f42f186e503622ebc48380d485171414284828a920f122436d8793186d1b9662280b7179106c601581b08837167c20d456b85fe0bdc0178286871f058c0ae816101a6035400e8237091206cc372428b851605740af82ff05ee0e3c144802f02190a2e2bc828a82170ee40ee810a8a1b0ee40e4801889b3143417f83090ad61362286c50d09b124162f181ba8a1b07040ae8161183630f45d785e301aa122448281d303761ee47e5850d108230da286c2ff06121432482cbaf120a0e5c5b182ff061221746258067186e143636d850c80cf161c2bc858b06660d64205838700cd241626c830502ba0bfc18482f702c2034c06a824d0956143628681d08dcb0c140b1830902c206340da86e50089136618482ff03a22d6c26c438f8af20bfc2c082f70512142c00341b182ba057c17f82f703620e3a286c5790b02009c28649038bba43aa480c98103751436286815491e30fbc19f406782c60574033480783ba05f21cfcbc9016a2f82033c989073e246c0338910873f058c0ae839e82ab161c2bc815d05fe162c17b800702aa0a1a367c1df07c215b2115c59f100d0846108822b06d21b3c31743db8c5e05d40ce83da916716742e548b184221b1a455c21703160b7403e488f86a2430a387c3b51fd515be31783bb02e90b3636382cd0add085e0c48217031517d638785f5111e1c42111c4c9099e1162059c2230165027e2cf809e9153130c29a8086914f009c0148510914b0b6406c48a3862a4312076c0ed05011b6616b86d8914316940b840af887602ba44ec21d07c9225e255823a91270ac4070489185621402447c47508b51ab613086ac8f7f07a4813461783e21952274c7bf0375139e243845a87330e6476f8e5109d63b421ccc39909d21394727439989ce395a19ac39906690d76216861706b9222e1e086509113202c1abc8630c21089e1138ebb1d8211947034227844e0d5c705422788d2118c76e40af844e02ba24ec49d01ce034a19ac4c3066918d62f286348207040c8444887876a0e4a081c3310206116a229d089065a130c229487d878a0cb243dcf0303ca3a52435c1dd03c63b6a3d9c4610f6521960ee81e51ded05ee2d1817a841b175c10647db862a1f6a3bdc5a30ef509ce2f4827285df0c0c17742e985d22ca2347c6430d1d04ee2f0813a903b166c40e43ab805e0eaa1d6c02f0759215e0508020909f0c4c7ea484980521812112c2250cb920fe1548286906f0ff41a44833886e18da318c59f0c6106a60d48188900f06cc0b943e7900e0f9a418d08b139a0cea1f3cfcb1f620cec1f3817c875717a41d543ad8bd20eb2417c17302ea067c343482988662082411c5cb1043089431f481f8bce166240ec6bd0ce91ae62e986b89037206c7ca85e31e11206e2f085df1e0d01e603c8020902f06345d248158bc6176c77b43e7831a0f9a407c2e10e6d201e315860e900717a4826441b834605c20dfc1e3037d0a2e17b858105fe))) (q (q (ReplayFast.packedGroup 6 0x1a3a10ccd871ab635cc69a86430bae11a44d7412b87fa0d1441b84c509120d2c1c783ad0bce17641d783a509ae13fc27a89ab0256021c21b836f0a12188432c871510fe12a410c8d871b12190c2f64219843235e43388d8c8433192c2f6821890ff0ef448683bd10fe38d405a8e8290ff192c43f85ed01723a0243fc0b91cf917b634786a710fe221441d884b0bda16c2486cd091f0a39ec7c38de11f0238bc08b86a7011e24324f3c0b7017237ea4f2d03d04b9278e7768dcd03ba3a922dac1910b6927866738cd303ba338a4d9c5e7136620da4efc24b153d277684b81d1044218924edc1dd039527660ef8fb512d1275e0ce819f00f91c5e0ce819f0b460e7c1cdc23300f901fe03f839b006119de3858676864b023c19240358c921c5c01a49d58172350210cc0b71a7506060c083d70431273e32285e11089273611186148433074c439410588be430a038c7fd0b0d008e011801d00e2086408249cb8bae20020dfc3ef13d206fa139c02f04e512a641b84a90712360c01780b91a8915363f98548850f0b4c0fe8286858f14cc163413f8a9a04fa4e4c02b0115271e18a89f6938b0d6c25349a7839209424c1c59322a525ce1dc875e87ff0ffc043435784fe0d5a459c19115b11e76880806c86cf0d9c3ce45bd84de16f201ac5d100690f26323864d1ee50cae1e4832a90f70fa40ac460f90c6183a414c3e913250f9610f804d07c917162e588290b89208e41185c4905f20bc4d38db2905f21ec0ee81e31d7d1f1e27780868c730ecc7e9831f08be0d2c3e340f58d7a1fa435082db01e90d8e0f28362893b127406d419b86b20644421819a8a7718e42e34215842a086429d44e986a2260c52b42518bae13a207cc25101f111963278464901f176c7f947818f0220ba1edc5a507b5108615284208bfb175c2fe4735862a207a1e6c5a507991aa62ee873485cb1c7c17240778ac201da219c4330d5106fe2ee81be8ac7158c40747ff8bba1ffa33dc6bd0b3619d4159867a904307741f1817d20ba094a04ac32d12e6025435e8575104222ca4e1c4c7010d270616e82d701a526fe2ac855b0c5126f61de820c936715642ad8620936310b4314449b8ab2021c24d8408934f269c6f2412d856204b24d6c01501a526ae2628439010d26a65678dac8993132406949a783be370a480c5e31201269673889a381723d6a232c98d08ca11a479944cf899e0362210c2910a5210824d0c12f08b9267e05b8dfa904b135406d8557010d207629088248f8f207459980948a8b17442a245c3890a092c30f85c30f8d26762f48503074905061f4913f02811766016838886af17640df81e306ae1ee24cdc3b9049d1d2e1a581b88e33174438c862d0e9526660f189768ecf070404f474d82360ee404788090ece45d2308c1dd0e9a2faa268cad91f6625a21dfc3bf0c210e062688380868f0da41a340678696019a4cbcd33132b02d469f45a18b4215ba4c9c1e31206459c3da407786260c5403b840a932302e46fe498f8492415a39dc73b213d1b6636c80d48d732e4c0b746b18d721ac478d498d9c42389c2308e1a9317202c7e590ce9217021c097914087e70f04043438d86a20ec21afc3f3071909a62e8835e842f085c0c58269121526260168272930f06c422c42d588e6021a15bc64318c60ada02cc05705aa01624c2c42b087202124b9d089012a10cc18449438c660fbc4b1458786a2250c68643478b3a0d1c1a285870b3a25ca4c1ca2f0679238601488e09303036412b86a087ef100c1fb456b8bbe0f8c2b5497d888e07424bdc3c5038d064e32281928cab07bc32a497983e20ca416d818a836f0f8c0f181b69277175449d497787de04823cfc31720a90efe4e6833e83db160c83a41418bb60efa051c025028a028c03e81092221028e01281ed0146020a04dc09b0f3e0502412c707104a11aa23cc2a708f125d626886c492e7156422942f7805209ca131c2d102ea05cc13182f692e316943f3496f895a0fec82941f785e20bf40fb45fd877a07242fe496d87c60cea023c90307de011a4b5c3bd07d9211e32186a7108d25a60ef8bc48d2f177c34b4867868a0d241b3886692cf023c1dc820c92cb1ddc0364123868a0d1c214812292c317a409c4295852a036a4afc22d02b5257625583d092b7020c452808a92b3195412382dd01a525561de89ae92a7008c00e843906fd254622e845909ae117c3e44945928a16424a7c3e3153125362ea894989560a7c1d9894788be117426b8fea928b1eec3f8833d1287122440c832089db175c2764941891224ca49fc5d70fd524f62ea83b30e7124ee1d9851a926f0f841d984a08f630f845d887b0806f1eec3f8833b006e0c7a49ac35106b6342a19ac505066a1172138c4ab04e20a7a499c351150e1e2a498c35922150cd62c98505005e0cd2497c351150e1d12495c5d71e15249e22e8335866a116a483c72b0bca188a070c2f101c240c40964341898a0d0448341fd85e20bf40fe492585be1cca491c2f50e65248605a8e04923718c41c4479b8d5e1e6c33649178b1e31f248ac6471a010b0e818815082830b0c0a049118aae0542336c4270cd9243e251845c90d736e44358e9a92170a9c169807c8ad719342b546658cca062a484c187031218bc450800d85ae003236bc46f010d06f60e482a10dae06f2483c42b070d) (ReplayFast.packedGroup 6 0x3be20acc6431bb103ae52680eb02b23e2a526c1591f19292e1588234948f11a44f64a458c923d5a520c6431ea525d64ba85c6947f0f5c1a58252947b1eac3de87fe8d3b273436c440f881e1a7251dcf8f0c8a3e4a44ec173113a05d251ccf6b0c8a3dba51bcf690c8a3d9251acef90c8a3bf2518ca311dce19247744a318c8a190c7754a2d839220a2515cf3b120f192479e4825876a2f3a30cc9071e75103e2af8619081d1b462f18cf28b7316e432286431ee916e67b886491ee514e637d86e080870c4c02180028a6f16942dc441188de1042232c31908c90b1e21882c6842b0bf410a420f8a72083a070c53701c114ae29586d08df3167c37c4077885e01da0dec5df037905562e98154812b166c04a47fb8ff62092090c3510241094e7fc825290b32b6442c81ea945302d4712498da0aa3cda48dcfd51acd1b063f6891b100100ee3608833007511964c6846508c63d7215fc2bf1eb5289e2448237129528961518f36944702dc66b4a2193fe3bca4dac0f1008124fe2ed89b5127d199e0c68666823b047440e4a1f8a5a0f2a50ed05519fd286e05b8e229433175428e449189223d023a4c62b0e91285e7a680b71c3d22b61f488ac925b0f842ed892c9363190c7a449078c863ce2197c5e50e5626c44834245862e4154255829f048a0cba50ac0b51c39284e216840a9423192c3238f70941f191c7a346398baa18e2506c5e51d091ad62ea86b49417191c6b54a098c96376a503c1dd0ebd04b6096805c940b39a40958e709407175c40249ff816e384a4fec353006d1e9e0c887a693f7175c4fcc1c91b1515962b285b693ef191c79c49e9816a388a4b4c0b51c351c861f789e912d1156e2ad872093e70ef4694435587a20694244845f06a916ee1e881a50b763bd24f8c0b51b2502e605c84a893df039436c47a783be17743d343f383320fca4f6c5d712a925fe1f0897e93d70cb44f2c3af091527761a8892c93ab0d643d849b587c226d24e1c5db127d203e23b880e936b096c22f880e93670d4c49649ab89aa39d24cecfcb0dfd26461f090cf131744842df46eb89561baa4a3c753071124fe1f085911ffe1eec8b2492d867629f43fc845f101a429422d45558aaa099a18ec31d08b11fa61e3832c8e7b1d4c39e44138d7a104c09c89f5096218643f4441393ea12c420944e388c6138a492ce731247191473b491b88920c82486c6471ce522261f084a0910b135c3e4488187c213c21f3c86307cd21fe0c8892c8e5f1cbc1b585790689203e22d845909ae122440746b587663382333c34b10ad16166d28fd51a7d147e2ea913289ab190c739437381a6147c06c41238246071a057c0d9031a1612039c0190df60ebc82c8666808706cc35a804322e60dcc03980ae82b712c4211815b09aa1a82375c317053e092c138845d0d4616642aa86eb07e11bb63f586ec906f3f2c5cb457782a626d40e541398b3604e2287c45d0b76116a25fc3511275112e1eb8576888b0dec2874441897e0b5218ec72b065e133413341d78b1e111419e84410896075c18e44458fea1fe47f3880d063a111444646d188aa1b423fdc55113851f1e2aa86a285570aac08a4289854e0a223e0c5570a211e667358787816a387a3c2c4e509d639b23c1ce590ef702d47094769816a38aa3afc3590ff6072a3aac2d9020e2442133c69d04ce1a8a388c1c111410ffe1fc806c80b300a402c43f587ea0ffa381c70303ca078c74c47039b6e077c6e246d78ae215cc24046c989de446a0dac1b501b51a3e29986d6871f11bc1c746718c5a077c4d3420f841e1c44159905a8cb33bbc734827f1e9518ee5c985cd855e07422e0c47708ad16e682d84e10f81130e218837e844308842e642d589860b5210ec21d168d16d6053887c8657021c2a6832b0b3a0e1a195c4730655153623990168a1f0ddc0434411878611cc4ce888906590fce208899c87870f0c1f944f58f32047a25fc37706590ff614f84ab128d0e964c5848a8713204c2a6422f8c6608961f78bb082570ff41c48703068a20dc2f383a5086200a409584bf095a13d411782250b7218ea254c0b51c410e260958389005e12a441b85510a1e15f41fe83450052179c2da84bf044a18ec2cf870d12461972112c5c1044918ee0b8844713b917b61de89e48a4b0ef429245b5897e13d2292c525063d15de0e58ba10b6913fe4da84b889eb04ac1fe85e70c4a18844d9892489530ff4853438f89f21f1a117c22f0aed0c9e79e8eed04fe399a117c9250e66189417a8b248257179c18a904d0255045e1de81c9022e1762095c12b0b3e246a10cc0b70d9104ae1fe8345106e13142f3891b02560d7c1938577074a1cb4117412b87fa0d1441b84c502560694830899c82570ff41a2891b0c7620dc244838f075a179c0958345069613d410c864b0d1e19c42f680b7063e13fc3f684a9132117b62f6811709fe196470a45ed9cfa1dec2f68e5a8d1f27543aa831d016e1fb469d84a91a6d19c63258345069602dc27f86c90392176432cce310bdb12a44e545d98f060c7a27fce331c3224fc18f44f589ea02e405b8e0089eb3c746c48f871c863a4427a8fa48433086427f8e7b1c5e3bfc7c28f81022e07242548769008113fe18f87ed0fde1dac27f87870f0a1d7c74744ff895238f478b8e8b09eb11a40e487ae8953220442186a7165e)) (q (ReplayFast.packedGroup 6 0x1d4c1ef880695531e8447087008e371c6c7ac46ef8dde374a553cf6b0c8e3d6a550c91519f52a7677986471df12a6e8188e6a92eb370420b8ef09167105c6e047798e12374238ec7091b9d132e40087091f62334c6eb88b31ba90fde8ac83f709961c723b2c7ff1bad1cee6ea8dc119a61e9c6eb46e182ea18bc44e821d022513760c88359172e13742db469787721a5a33ecbd51cd516fe7a38f651ee2066c68044dd89121372039c17302e208a40e0807288c3179c16743df92262faa195c5a506550ede2d2830e865705d431781c1031a1842164c64708c105ae081816a84f7040c195420b8b4619f20e2ca411ea9063e4ba8ef2829700ac0a540738c8a01ca0aac1c902a9058e0c988110df617843228163201a16fc370827b076e0f7c39d40c38d4e0b2c0618660827f07744b3400f811e07743b28779206a1d4c007806d00d242545f5820b031e0b240e2813e9533097482585fc8ba7174c4aa4071a06a01c21c1c31720aa179428181a50a6a0e0c31a4a9787c62772368c643129d17462e885d71e31177e54b85df0da12a5e68b85e119d514d6395853508b501c63f98070952b27c46d24a939c56178470949e993d239ba514ca291ce12a46141858a951f00bc1d44a8d8bc6253a544c3ef1c7525a64b48e6682b305646ed4a85a062348a540d07d1ac9156e6b586451add1046239850307a2156c20847a18baa1e82254c4a91cd926762eb8ef2902b205454040af9f961d8c0574741a26e1172300c7411de508fe300899d047d2a0e7a6864d1ead2a062e88f5094ff3d4c3228f568d7f0f2435f4a7b8c963d6a50dca1b1eb129e62eb85d31df929de67d864d1a091cfe39f8f4c930733ec3258d028cf729344af8efa8beb1af433a867b0be902be19e8489015d14d631a85351305258e1f789630e5105ae2ce816a94eb0fbc1f18f9e933b0f5c4ce46018a0a4574300499d933a1fb20dfc3e306a62db207bc1e307de06fc19f80f720bd26d63b689b48f3b0fbc0f1879d1205289679e8a251e6929ce3218e28820b069408283d094e3173c4d04927938e0022392c505005e179c49345b58a0a0cd4392911b0b6a09e23c8d1031e6509461eb879104a1285650a8e688a3f092c6ed401b8036147a433c3bd14e10fde1fb886694e3078c4d34a6f9dde170e0818a208a3f170c28f4a6d88ba041422d4a6b9ada190c6b549d599ce275477a4795862e1e52534c35304760414897427d820609f41954a45948a3d52533c7eb097108162a282050915046e1f0811a8e7b1cf450148a583e6051401589c9010622940c34a659f3a055c7bf452d8a5a142a4bac64d1df9183e3078800904725d42e4452b8a5603d235fcf610c8a3d721bcc5830d7e0de44114a618afa160c2404a5f86a20d4c688467d846619f24cfc1150122043a446cdaf07661fbc406888c82d7001c237816b08ba13f41958581878e16020b5c4a3133e05aa01bc353006d11862308954947f15cc2ac856103692866072849f0c09284628280de93430d4c4a2492d862e43ba1d6c353125907160e290bc820b122408240af849602bc30f43ab875a0eac1eb83af09e118761a9808f07de078c30e494b86e2252a3bec6430ef9267e1ba82d493031224869495f849612ac4c043bf87de078c1df49198eea1dcc3fc880b228917e64e786fb0bf1035e28280d6921b1bec0e4808f123122561eb827890f711bc4d0444b86b2112a3d4c3510f5113a62c887bb0fe213a23d4c7a902ad112e225833a905340fc7d98806883f0d6420f4037806e164240bc3af00311f662318a5c8f5328bc52e477d83362002397c3ef03ca1d7a2b4c24b0845147e24284b10496257a0a0c811028111263be848481730ef422440098012040c50b40098e5e002405c831300061ea440b8569105240c401580430fb2147c50d477d947e27d228fc3b50efa147c37e86ef162e19c46eb47d99ace348c50c86470c9a35ac6b78b170fb235a2414c0b9133d1df62f1821a8ad31ea418980031cce40c40158d5f1b9a27ec0218f35062619343be8f3d0ad2263240bc0b9001227fc3d4c3130006010c0818e6d1e663d64818802b1aca3bcc6e9851f876a178c224c1dd039217b412885ad0c210dbe22884490f91086e1da8cb280f302dc71540098e5e1ea405c83130006147c2f1821b06de40c401580791a9236c41da8009102e191c3268eb1162e3ad240bc313206213dc6a440099d5e07240044079954a01e40e9834b0d3717b483e436f9c921f9c2d18e73121a0ecc5dc421b8bc60c4c00180431cce3a9479a903100561f9c55281a100f2357c6e685930b461df40e9818906de3ce443d821b087e07241468f370ada3f241eb8fd10692188434d8f3a8a3f1ea47768e9300363bec325851e8f5302e408183131cda3aac7998aa503a640c46b2807914223bca397c5a50e5d15a6414823903821ea440b817089ef0ed42f18591112a1fc41eb91170a850e562728394868715f42c985690e5613dc1eb83430ded01e603c83448037121430f824b0036108a03ccaa5034201e2456c8ad102228f24d3c62d134d28461a585ec8fb30ecc1b1c62d06c502e608180b88da728443ec44eb89d609fc3694a578c923e42519c0b51c0513fe27f8a3294ab07240774a518bc617847ab41ab835605c24cdc1c913351d2e0c6874a949f07ac67e4a4d8c86) (q (ReplayFast.packedGroup 6 0xed40ad44139ade19346b2415b80f2040c35f8a9f0632104c0ad8f58847f163c7778d611e9638743d68f410c923d2455f8f3f016a24ac06f41398272003c66b8cf7020620c209cc00f14de08fc0078799020613dc540812b020604e43d380b70f091e9e7ac87a71eb504e608185e90272205623289ec89ef003c11f879902062a04007823f0f32040c27b8a168f3338743cc87eb816e02d47a082731cd11e666b08f3f0bc61faa11fc00f047e34cc6b08103016e359211fc23f001e1e6452888150206285c4cb821b1c41265e0818a17076a29443c1481594a23cfc3f5c7eb1c391e66221810302561e1405b8a551eb51e160958a551c49110e7a58e1d0bc202dc7a0892d13f2373a11fca6f001f003c663800f047e110c3c2879919ae33e41da80b519b608ec28b8489122e334a3ccc58f1a0a33e432483b507fa340a3c2c7851a0a335c3248d03016a284466d400f847e110c00787990b1e0e4c6b1479986a61b7e69986df1329003e1a9823f0b1e110c0078a6906aa29b426b8ffb0f31003e1a9823f0b1e110c40a899714da135c7fd8a7f148a387c61f8c3b016a39ac14f84ab08be11c419082650fe6003c6e8499786a629b4282892b016a38ac32286491c4e38a439a829f095628a407a845f03be15dc711492b8a0a24943e78735053e12ac51480f508be077c2bb8e6e902b163c3f08e13102a2afc778481586a6183436fc50514d908fe36f8cc70dbe08fc22188150f0a33e42f183b50f3e443c67f478584e61e1466b481599ce1b7e11f84430dbe205434c8d62902b09cc4cb46df847e110c36f88150f42268240ac1a508be27b236fc23f08860c5c70986ff0bbe415440a45df84e6183211fc23f0dbe331c2ef8ce719ae33e43f5c3b50f07255450181c901821dbc02046df8dbe175c4d084428dbf2b4c11fc23f198e08fc36f87830bc234123c1c6df047e1e0c2214785816a336a3c1c92d13f2334a11fc6df08861e0c11f85e1152602d473b47838dbe110c3c1851b005a1c2454a4783805e146a36fcd5919ce110c37f823f0f05183605a8e588a3727f42c844438886183436f8785144233ec6b283530b1e12a47a683b504a63fec2a1851b07ae135c3f78dd314b63f2459f88728f0b110c30686df0f0a33ea36fc6df14421fac1a98a228fd702dc70f8ab51a651b7e51183ab13cd18363068cfb1446183651084430c1a1b7c2f1892b0f0b0eac25446df8dfe3592306ca210bae02dc37f8d328887110c2c7818f00f23d846b28cfb06a62b8c7a683b51ff6094c2a1851b0dbe1e141eb87ef1ba6183443944439442110c7b08d6519f6178437fc7eb12d5110e57080b71a66335c4aa84431f861fd47f3896a83033f2c7d881810dfd2b8e1a987351eb6077c2f640798c9a01e2570c0b715252b7e4f384a88d630c643588a5c95bb1bb477c4adb8bce0fb256ccf3d0c8a3ce23b2c753206a1d946e0465b8b222044187865b19c12b5e0b88447019200721f6c3170b310e4e1d983ed0fda1fbc7e5880d1f8644841c94ad39de21a646734ad18b72156c55f8a7e8b9f11f42a18daf1acd08fe2e7823e959f16443f888011f9626842c38cec94e33cf479c86450d49251e1f1894693fb29c44fe42b9862e0ae24edcf470c8a3d2a4e2cd010c8a34124a3c3b509e121a61f183e91ef51c3e7a08cfb0d323d322aac5730aa21552300c4370b8d13962b38efd1de218047798d5909ca1c3a42cceef1e86358405c8dce905b223c7b247218a06037c7b3438382063cbc79c83d10912262417b86431e763bb43bf8dcd070607243908f36880f0d6c4e284070a851f360818f4308fa0644446885909ae14d47a24497820635847778f471e7e251c32181d303be3d247a28535063a0cbc24b812e8f572a74507871b0c8e00244278aa10dde276c3d587f11b5d072e507871b0da6191c00483b31542056e27f823702b501c603881ca8f6b0d447aa8d631de224bc2f6848903be0c747a8414187c2077c31687b5105a1f344348dcd0eee05020bfc77f087e3cec77681c9040a05fc79b4acd83a617b20bfc535063a05fc27d849703a60cbc0434ac995922b2e321879f1ed52b263cf8f6c92670ed41a8893322423fea563c3b3097e15b43b38f629583415477b415d8fe220440ae43e78bfe0c5c2c78ef107c22b046ac8fd51b8221944fd84bf10160f9c77a4ac588be2b0e8978e589583163c55fc3b507f92af60ef8946957741545534a099412374a55bca3d07c22ec2505ca0b1ac92ad61da81d694f729ec7b6415f82be28f24fbc9f71e65290e5218d0c95670f8c3af4947928e097248dc91b1ba905761da913502b9264651e87bb102226422edc5db221d2ac682a8e708acb3bd42b28ef6955f002467c4aad8e0204ac3d049fb8d6a37023d2ceed1b9a27ec3bf46a582ee278c67a8dff1e691a7e2eb8eec8acb167c82a436d860a05c2128c14501a505fe128856c808b0d443958045046e415c34f84890d4a0db4686404582fe01143d2848910761592555c1f5029a020a507ca0f1e8120d682a8f44900f023c0ee8a3d07d22592207c8071ba1084618885a50b3212144fa84b104220d942074275900a1d4c3c482750bca3f1442683b9201620d415048ab8ea640d43ff448b8bd222aa033c5a507c228f43dd88110676019c24546479ea6191c7a648078f421c2477843dfa06a) (ReplayFast.packedGroup 6 0x6cc01d809e832306cc04f8079007504e60158283027104fe06388a31b5904e615a868680f301e404ac09f0c7608aa03cc1b3013e1af4223853b03a1002e005807919ce331c67a85a5027204fc0818a77154233ec58b864b19fe340c0ef87db012a2abc67e83b9134d04fe2d2831119ee04fc5118cfb0b420fdc67c816780ce287209fc9c50b4229da09cc079001633d42d2831119ae339c5118cfb016a168466d8bd519a60edc24b8cf881af035c24b4079801604e403c85a50b46167c4fb8ad902060e0c18683cf0efe3bb479a847d1e6207241dc81911402059c4db40798272002c03c813f1442384c2d080b5146a293472c88971df504fe005813900f2163c0bb813f0462040c2d0800707ee101411f805f03ba0cac2fb81fb04022e4c4488751127202b44ab891d0176023c699423f82060c4411f8dcf17aa285211fc4b909a23742118c311001e2a040018631057e201c1ca413f801604e403c8231020616842ad813f1472077c51e8777047e031c24b87df142a023c1f7806c847f002c09c80790462168409f8a390ab6110c53f88070fbd04fe09c800b00f208c42d0855b07da179c2218a7f027e1f7a118c3110b1e003c20986bf153e0774195808f046208fc2488265057e28f41f7896484cb1cd44b38a1680f305dc6af879112d20994139851700f109960bb8ad9120e3cec14f80df095611c4282826500f301e479843478b420fda09cc00b027216941a381030f210d1e09c859f0b4a002c34f8f2f1dda3cd44e5887f03363f2c421823709ba3cea09cc00b0272040c207812b0f22031c51082bf068e1774265440f8272040c1898a17144208362f181cb8e12003a09cc1390396104420783f70419103e0e5840f14423bc47098d591dde02d472c851704763704244808f07c621043fc877500da1e7c432440f8822072c25485150aee103c2e7c79f09ed15de3cf84b88a2b12a479f8a150bc6145c38e44f7876e13460338dd689730c4420080670a2e28a2258c897142912a61888a17076e003a208c1cb0016386c6af84111e6202dc799827312d110460bb807912d2145c3c843f7882206920e5c13900160fdc25481cb1442384c24b860c839729e406381cb092e2a54195863b11420634308882903921ab2254c7911e7a357c77685e1125a27e46e644978d92141401786e10c76224c29b811287ef002c1fb8a21062e159c7768e131dde02d472c8bd512e90fde09c800b07ee110c224840f076e37742868d2288f735842868f4a88c30edc6c944499ea60edc6ec444380160fdc188836708022f5421180b51c56143469944239a7e143473b44019c3e02d433e43f79e7a357c79c850d1e610efe239800686cf389c5ea81e1816a39ca09cc1390626040c1b38b1714420afc00781e1072b285c1b4c8a315bd0d9e09c81030626000c1b3802f15bd0d9e0818a210626002c3c8800f03ba0d1c2b38a17065608c411f88b106ce0da415f88071ade0e546b2436987ee11ec198820f0ce90d9e0ee823f06d20fdc6b688071ed908fe1b380e7047d0da60ee857b01ce08fc4b38d6c847f108c4fa84b1046e0f5c0da813314a502561b48094827304e42d0820d9442072e1888491001e07741db8a1715020c44007808f039602dc4f3802f039208343ce83af08c238920e5c311001e12a401781c9041a1e741d784611eb504e60058177039625a43c8827302723cc20e5c00b02ee25a47978eed1e7a1e4409c8f310a0a24b4331845d01be37342f384891e760efc79b4139862e357c5ea80799dda278c4b38dcc808b179c331400f801e02dc4f38bd51b25003e2548bd51ba5002e00785a30b3e01e400580450272040c5504139922a339c6638cd71a0233f467b8cfb08d207241de8a430f5e122411d8cda808b002c663800f0b46167c0058045020620546734045808a339c66b8a471a0101166628cc91986334466785d708d21452005c079001e167c2d1831902720114199810303962a74505812b00162a9a022c0451a6635845058a69132901162c780451c262a747778ef50bbe24cc7784045863211f42c78045047e29b41aa8a6909ae3fec4f48a410f6908fe2c7849713122162022ca0f0da61c6c0058191008a2a9a09cc00f0b3e168c11f8103155a04e211fc079001e167c2d1831908fa10047098eef15a608fc2ef80b7133910062d184011a6635846b585d70dd9100618c859f08fa168c40a85d704a716444d087f11e8e0ec470e423f959e1ac203cc00f0b4601e468289c5198e335c680815b88d2174a03cc00f0b3e168c2c98a7900f2040c35f813988ca1b344d783bd1acd01e653c8079146a384c56e8eee80f30c6423e8a7900f216e451b855b0392002c2f68191077a14943088a3903a612e427f862b0fbe1fb411b86251f96210c26e83d70802094c79f4079863211f42c88a5d0fe211942e789a11e7e110c6b0400f801e01e409c8ce7198e335c67b8313020633ec50e87db03be2abc3c68ca6827301e409c800f02b6040c510896102062a040818a17076a11243698b17001629ea0adceef1c3a1fac6b08e1d0b1e3cfc1da80b71e820c5c05a8e6907fa44bc28b8f4908be373c321825b03ba17dc7a3857705463d0a03cc139001e01e453b810319ed01e609c800f047e040c0c7841302b62a0c09580791eb6002e0ef81c90bda26f400584d082b7))))) (q (q (q (ReplayFast.packedGroup 6 0x3762077c0c302060c5c07080ef1e8e3cbc70e9177106a1fc451e40ef8186038418b8fd51322040c18b9055131a375c2d581dd158d038608189db15b20c5c0708fd50fbd03861d984bf03ba0f8c51b87670ad9030e07081030bc6040407080c3062e3f5482a84f681c3030c0258103062e03847a1883520aa3f546e785ab115a264c11c8855089903860618067062e3f54003846f025e1174565879f09123db46eb84a3122e0ebc22040c38bc603bc4258851061e012c18b80331faa246c2248d931bba1bec06180e11bb503be077804b862e012a077c5b901c31534003853b08de111202bc05701c2167c2d28103062e178c077847d0292094c7978a8d04e905262cf85a5020605247a38f2f0c861f347a441498b3e1694081847d029203a44f48969111a135c53641498b3e16940a48a6913d213fc4d541499cce225c30c40ef820633dc67a8cfd076625044a840e18b3e16942f18103062e066c077814908fa094c0b1805f14e1015e02b81030bc603840b38e1d19ae0e4c70d41678206178c0b3827b1e8e3cbc1d9846902fe26ba13dc9910bc61e7c1c98f3682cf040c18b8cf719ea0ecc0af8a1c81c3015c081809902ce09ec18780e10aee173a13dc10307920c5c033827b159241547b1816b145109ee0338103080a2c446eb85ab140d059e081831702ce33da02bc1030132015c7158e2703361914588846080af040c18b85e300ae03bc18785910fe2052413a8f4722ee3cba13ac69902c737345ea896882933414680816319e903be2dc894915b103865888dce80af03bc02b8099076e0c5c13a858104fa2c4454a84a50292009c27e845705560384087427596223752077c057013216e451b816b016a249202bc05701dd066e70e8e2b19ae389c70d86450d3103be08185e31c3a38ac66b8e27032619144e7887f0efa1eec41d823709ba38a202bc0570206178c0778f471e963cbc0b1c3b309a103be08187810b4e178c55b82750b2220043dd87f1067a12240b180ef0b7e066c1d88cf482c7178c2c887bb06760f64425889b0cfe11744a2861509ae3cf46188f39096a058a13ac5b9138a13fc56c40578b4e040c2f1809904ea015c33f85b910962004428819b0b7e163c68242758206178c7a38f4b0c8a0406588871c80af026402b8d01162209d422440578132015c2dc83b71622376a02bc0990b4e178c1be83b700ae2c4439d4057800e11bc2d385910f763f1444c854d07da14ec13d83c7065a0d2c2158439067a122422e826709ae144445387150c36015c08080890a7237721bec9c5162209d63ef823f83ba2aca0bfc64309623d2204ac0951c4503be7b8838d1e75026604c87a101de28846ac8ef1001600247778ef91c260c5c0bf8eed08d2255412d893307c215920bfc3171ab23bc41dc800b0b4a088477a8ac11c260d8c05a844b1b8103be0778a1702fe0f3c077800b001208fc1be848313ee283c21f8465021623b4007423f9a66359450586091abd05fe077800b0132285c00484a902b716941888abb00ce283a077c7a10132056c0778d631c3e3cc47a98469016a25547358897038903be0ad80990f4208fc0bf85910fe2204407785491c3503be21f81c904ea03bc3c18f3682ff1e840ad823f02fe386c71383b50c860ff4714417f801600243d0815b047e026405a817f079312c41a1c9b11e8d05fe0e4843f02161b3c0bf859f053e2b220bfc423039210fc1e4817f126625442558f6682ff3cd430c8f371cce0d0c0bf44238cfe135428b815887930c5c558898d0a2e24cc6ea423f9a6635ac6af8469087e3fac4d784d701be29aa0adc3170016002404c85a50442056c6b18f4f0392415418b8f51080208fc2d5899282b70c5c004815b0b4a0c5c00483b9079222b408588348793169418b9055047d056e2d28d6100ce41546b440998132056c1b383c882b7002c04c856709ca11ec2118a351c263be477e815b1dd913966b18f571c3e29fc798815b1ea5108e004847b09ca38ac7a58f73021602d46ee85170845139623d84e515a206f2272cad9037911ee6998d6f1ad6357c21f84d087931394776409981320f2421e839513fd026604c8ef30016002451a85a50ace3bc47778d591dfa22cc34b844b8a2e396204cc00b01320d9e35f8394813300241108567013204ee79f847b1e8d0266188813b100a20043a988430896145c20083670132108c05a86971c55112e2d287091a461de4224850d1bb904ee2ad8a7f02161f7c28b892509d61da2085c3e3021502666b78d671ad6358c69f8099089a04ea1cec805108a200481a883b08950cc61ce8aed065a42141984519877a1e0a27fc3510766236427f87ed046e3f2c42184dc843b416c10e862e8a03169444e82b10a02146419841bd877221147e2900b10b63f240de458f8df6030a25cc64f097114ee2aa890e8a2b1dbc3a984e7808203c6078878889a311a432289ae88973f2c2254445888a1fa404344cb85a6103a25cc6431475104601284108887139c22e4411862e000a097c54d09f604bc22287e8881f01f418281aa8097027c02580c486fb0df42f18a1687ef1c246c9439586d22a04254856706fb1e4450b821b0f22285c1da87831c410cae0d9897d013d0a7e04f822b032218ea141c96f06110996198908906f60f0a110c1b3013e08ac1be915f0c76173433782208463) (ReplayFast.packedGroup 6 0x215c1a58ab7057d059e02585670822059c6e089fb07c620241838fe710b618e43f0416788220c5c04f81c102ce2fac3a9813882ff04fc0bf80b7037f33ec1a981bf1276374a0dfccfb06a62b7c0c087ed11b106067e58181144e3f0a0bfc13f00ae05fc67383530822066e49d8dc082ff04fc2b3805708220e4c0bb8cd313c20ecc05c40ef827e159c02b80ef02fe066c05b8f59097e374a0cdc0a1016e2b7c7ac82c506a20f5c1d9883882ff04fc2b38057082205f46e08a971de905f602583170b46059c1ef813882cf40c454a40ef827e159c02b8167144203bc0ad83e303ba02dc7ac875f19f503be02585a300be02dc0078f5919f6165c07782bf073a13fc54f41678ace059a0b7ccfd152e334a0b3c411072633f425f8cd282c7027c182802501422aaa09fc0790f2201e402b869112d104e61f187fd1026262c42040b987c6012c2d1816280f3015c188813f20622b7a036cef300ce3d6a02bc0571e7e01b402b849080db015c0b38f2f00da012c2d1879f1e8a358455e8eee80db059c02b881b1ac23cbc7a5806d09c63d02036c3b507fa3d24324913a80af04e402b8f5102ce3cc402585a300163bc405a88ab147a077c7358a170ffa1fcc3bb85170b0e37442d58f4f067601b40d9808c80af04e402b804b0b4602dc3cf8f4c80af04e477881671e62358c2b385190ace3bc40058d630096168c5418a45062e01e47a780b900ad058e41089130ad904e605b80b502ce05f43d0804b0b4610fc09c89691cda39640af878307fa28a43cf87ce8273059c21f817d0f420f3c02585a302ee04e428b816303f616ac1008a4902c221943b28812827310fc00583cf0096168c51081c90216003c6e98597000223340a2817f02de04e40649097010505fe0a28f33053e28647ac8351051626141bf41638096168c28b816302160f8c63e8eed060e28bc12d4163862e058c6e083fd0f061e7c3e9417d8f42012c2d18d591aca357c21f80b5071234fc1fe90350a2e35b4691865b18fa1a2c84a416f953e0e520b5c1af22fd059e05b813f06223bcc7a08d651e9a042c007413f8b42012a06bc3c10d1e0992061c26f02dd02562cf873480f70f8c36e405788023742025c0570096384a02cc5a5068d012e02b804b1146183202bc05700960164014854080b3175c025836900ae012c06380590b3e040c19a885900f625141a889e880f701ec1e881a50912117c416888f0c861c8203dc55b0fbe02e451b40598b4a012c3d289f707062b6202bc0571c4e175c02c8e1b00f638740818e2102ce0b24699884f07ed01ee02589c71c36175c713804b001634cc1de82c900f6388406187390129030e713864312ba38a202cc0570bae012c18a80591c3a040c0b381ca80b3012c02c834706d1016602b8e27009638ac0c987bb00f60164061407b8bae389c71586450e12364c7e28fc91a660d9c28b807b0f11030e01483c510fa0b3c1a58331112a0cea02bc04b0fb6015c02583150d7e29e40e540578096015c17b8a790096015c019831501861c2405a88a30b09030e2dc80b51422249202bc04b06d2002c02b804b01861c0409f80d704e6140c05a80df135504fe38488011f8a3ec47e480b50ffe04fa06bc5b91472156c14f81df077a269c51b40c395b6012a02bc05706d2012a02bc04b00ae01642eb80c30e1224b46e640c385ee2b6202cc04b0052040c24590211552238443e834b00b2035c06189da81af1c243b28804818728e43ef82251479016623785b50d920f141fa8279071e029402c40578096015c04cc8a312d1015e02580d703c2012c1a38a7901ae015c05a892280af1c240638a948097015c77880571442015c77c8e1300963bb423481031dde02646e083e314fa0d4477a859f0185026604c812f0187015c77c8e1300963bb423487a1076626bc02b8a4d1df628d40818eef062e012c77683e71581012e02b8ef10096015c2e1404b8186169402b8eef0f42012c54e89748097015c6e08e130b4a0c4404c87a112ea293451a8ac11df607940b5804b1dea25dc441836282d7339c3978ef5016a05ac72c414190ea2b7a02bc057142e0c5c02b80990f0e2a6a097c5951fa904067d88fcb0676199c0be40c39622026202bc09900ae05042ca85a50b3e030c0048fd50bc605fc42288011fce3ec408081dd212a04bc11b85e310021dcc88a83e3091201bc09980da82ff27dc38d86ef097e283a061c1410b3e16942ca80570bc60264061817f108a1a947f3819a82ff27dc55086ef037e1eaa0a4c0250e45050602b8141029200240bf85e3108a3f9c3c8819b88ca3f4a0bfc4830bc61afc4fb86d3141e11941d9815f15762a9c4768feb09ae2b7c31a8a9115cd059e3898e208293178c0a4830f001e0c4c0b38e210a3a386a0b3c791016e1c3a0a4c4830d7e27dc369846507663f4c3e4829d0fe2135c22883d7147a3d6c55d82850c6a10cc476414180ae05040a4415b816e374a0a4c311041a1afc0ad82110da5050602b80e18622030e02f800e80af026402b80c3062e3f542d281030bc603844228fe702022a34097cf471e5e45dc70e40e1862e3f542d28103006603843488a150b3e178c54a83e3025e27744f4412f8b3e169418b87710c32399c12281411e6d030e02b80c3013103be1a88ab68187030c18b85e301de0c3c4228fe71faa04066e68d9322ee)) (q (ReplayFast.packedGroup 6 0x1ca106c10b0b2105e60858179091907d608590b083e3042c40041e583ca05640818dcf19a6373434c81dd0fbd07960858159062e2a542d08ddd1bb21f7c422885b150a1bec1508dc083c315043f341df821636546ce80671b31077654a810b02b2002c6d881d50fa607742d0913d1b9907762d08159001636c418b81d520621f4c6e8850508b6117c6e68dc113da348a0eac27103c105062d085b5092d040618b85a1000e000c23981410aea040434883c7038e10e40ee81cf03aa001c2398141078e071c317839f03b625620eac23505e607520eed05b09c2292c02e4101800e11cc0a085750b421e7c01885070202416c29b84e11126044411a856305661bca080d06f020218ec39b821d0de5035e06b845c82b3040c0ac8dce83af068430f415983ba05646eb41bf86760d2c4f5415982b2270c0eb8dd082b307740eb81bf020637440ac85ab021626cc4ee8cd3047a37520acc1df02b207746eb880f1b99077e0df831703ba075c6eb81df0b2607863f3895e83bf37441cb85991baa16946e68513111107760eb81bf0bca0e5c33181dd03be37541a88159063a122419e87f51fce144c3c541df83ba06fc1cb81d703be151c6f741df837a07763cf85a51b99075e0df810300b2140c1cb8dcf1baa143c6e641cd821618b40e483bd0f45057e0818503034a0f44487815f0ca2121c31a83f28397179429a83ec837f002c6d841bd82161ea20d6c1a102e505064858499028106ae40c86dc8187034c06d837104d6030a0c7d02b0c2e01f4121818e83231a4c4ad418f8c2e275c0c441538056054c10f83dc830309ac137817282a721cc2f883dc8217175c085800b1d25042e1cb87010f42042c0958eee821729e40a9810b0f42060477683ab04323bca0c0c1530f420c542d288a3043241542e841538f42042c0d283d108be12240c08b970fea3f9c0a987a100b21a7a0c0c7a102161d643cf83550e8d05fe0f8885d12f105f62d18be90e2e0db20b7c49913dd059e0058ea882bf057c328845a82c7126406a415f88b61174334849482b71cb4374845b08ba194424a410b801629e408585d719cd042e3d0810b03421f9c55281890a82271c4518023019e0f4456f414190f61162085c5d71d25042605b8e0282032f2c8a8905a8093012431740ffa0aa168c29a40ef856e379c42340d789f61b6205cced11d8e3aec76c84bf1b71028e2828a14813339c413f8f6e80f71bf46e9405389ea11aa021c3150085012e0738257093e1a82022ca3b0972295a021c59b103d002e02989c7001500e60b585a3060a1f74207400b8072014c025812b0146386c00580430089012e02983690072012c6998e13039238747148053114637ec04c8e25125a29544ec8d930d1603da025c07b00a6012c2d18735001608c4022c0391c2634cc71180451c4901ee005803900a6012c70d822100f60da201cc0530072040c1b440a38096168c029800b06be11b41b582828133014c18a804b0b46207a022c3bd0ce100e6029836900a6012c2d180390016027c115832b05ea01142f482730a0620fc33981a4808b00e40258053008a002c2d181911146183405a8a291a7e1f3c52a40398096014c2d1800b00f6028c04c80b91dde3bd46ac8ef706a20ef43a287ed0fde210c42680388173014c025800b00f6028c04c80b5018e228c5148da513d2219c69f40a38096011402940998132014a03dc16b0b46449c23b805901ae083c27c86750b82128c458406786a22f5c3d883e31b3d014e0298e1f00ce01ec05180531c3638740778e21009603fc7119181076617542d18e130a3a075c0af80b906a638946c9816319ad03fe1d98351127a075c70940ef80a6387470d83b30822384c05c8d9280f7014c0338e1b00f634cc2ea80ff1c5203bc710864b043503be0778e230baa012c18b893f1c4a0a8c7158e130c9206f207fcd330baa2534710836f043503be1d985d506a21ce44978ffb0912113c26b845d1c41019e07780a300a6384c029804b0b460c4470e80671c4a415471585a11c42193425440ef80a601ec0298d330622012c2d18e13021615bc007407b80f63872051c1030281014e02981030282014c03dc0090015015e6b2864b1ad9014e0298a1700a6015c05a86911cd501e616b86b68077168c01d817080e346042d1830506da05d40d6839a80db0c140d581f880a7015c0b3807100ae03bc03680b7016a0404025918100f2027c0e081cd060a01ec56f8791004e04240a3903107660434367805307ca0afc45b88c502c603fc6e9407b8822028a03cc079037e1e4203cc5a70d96012c2d183170f3e26445148cff14d22892036c04b141a02dc2d0806c80e3015c0b3805701de01e405b80b500e201ec080ca210d22396203dc07b0146374c3c884bf1eb1028e2f1817c80f7012c0b58025082202840808adf07ba3d6c0fa80a280e302d40388ce714423bb472c8411225e370422f807a80e302dc0bf818100e233ec0ad823f1eb101c62f1816f06a601c449d8dd480e301c40ee8a69152906060bb8f3513c633d45598dcc82ff104456f8cfb0f223d640c087ed1b5d04061f081df0bc604043dc880b120a19041c840ef81de015c0b3c4910d22285209fc353127503be02b813f01de05fc0b381cb031e182477941cb839602dc6e983b30173077405c41cb8366012c8c085a302c6) (ReplayFast.packedGroup 6 0xe942f986a88493168428b824592be26ac05a8a731c4d08c602c82450b4a06fc11841af87c2078c0d78a58848b002c1cb823f82163aa20dfc20d0f7617fc0818317037e33e47a78359067610042d5423180b216940058103062e3a9c4af8003020200ac50a41bf841a20443dd81be844f2754778410b844e16847588eb50c8a040c7538e0502160c445ea822b816a3922113c5a50622089c82a8eae844f089c40887bb02063a9c2d281bf87c206fa113ce050b423ac405a8e49047612ac0748eb2844b3fbc596422180163a9a0d5c4111b61042e0fd8db081ef03dc1f78489035503be08580ee80cf042c033421f82161bfa10ec10b14cd0856085851a8423042c36842038216105a01bc10b006d0806085841e83f7042c4a741f98216183a0fbc10b0d2907b60858a648387042c2fc41bb821613a20d7c10b1231055e08586c0829f042c412414d821625520a4c10b14b904d608586ec824f042c1fe411982160ada08ac10b0a49043e0858bd68213042c67040f98216221a079c10b052d03a60858bf681c7042c42340cd821622a205cc10b0f45029e08587928143042c39c409b8216055a04bc10b0385021608589ae8107042c82740818216201203cc10b108901b60858fc480c7042c2fd40618216182a028c0b51ca5012622f8c4f069608a432f8048809b042c3ec40398216268200fc10b03921e8c19187ef0ed63f248ba8fcd03761e2404b86af05821f0a00ac0011fa9001600289d313a216a44dd4005800a2c842d68ad4800b16bc5f84001806600142ca8311062e06540058001035e060426f816b09b6007402680510906089c13688c1117e23b446588ff0a4e130405d80e2800316540058317032a0c44000800500da007c01c836d060a103c09a8081036605d414981f705621b0c241822700aa234c46e88cf11fe0054160820301e622fa00fc06d0b2e002c0ca8313062a001415e80791b62007c0a3814f05ba0b641708061048a18a4112821111a223ec46b88f502121a340f18ee280c336c418b83130b2e0c5435580cd0dca18a425a84c7044a23e447d88d7117a1a1407c401f80da0c5c189825700c2007c0058317032a01b403c8db10b2a165c188831300020c5403180db135a034c2648171002e12cc028804d0ae21544087847f010608543148221044a238c475831b11e5020e18b83110002165c18a86f70106237c47e88ef11ca0c6c19340639b620bc42cb84d90c52096a030c01f015601b403c82f50b2e002c18b819506220c4c000831503da1aac20580db01aa15c42a9855f05a2005c23f81190dee020c47288df11fa0f2c193831b11dd007e0058317032a01b403c8db1062600042cb8315003e036c16b82db05a2018c1008623085a102c2a9808311aa232403088ba80c70c4c2cb83150c52021200fc06d00c60394262801e80c71aac0058317032a36c418980010b2e0c541b084b30aa2018c0418215137e021611288d11172018446340838dee04541cc406391ee232403188ba80f302840a6821901b6132410e406d800201e4050806d155602062ca8305081e05240ba406d80f202140418315062601e404286e707ae028402f800b032a0c4401981d3010201b410c82df05a6036c24d80a7082a10a4216885706022ae40d980e914b6070426b809b0172049c1a88eb912023a52093cec512023a5a05cced312023a7204dc8e7116a23a446d88c30426153c04d406d8b2a065403640798016065418983151b6202e403c820103f6089410888d1045608c42b58ea303c63b9203cc0b9062e1654000831500f207e401c836d060a103c09a81b302ea0ac409385550a5a016a0fcc3130b2e0c5412487310d4618a431189bf142504d62ca830507a6103a093c0790172002c18b81950b2a000418a812700720c142078175056208fa093c59704921cc435182e30c52051c12940798172002c18b81951b6216542cb8001062a07dc10a840f05ea0b7c16e807904921a8c2578127022a094c1cc862111ee232410f80630d7a22ec0559090824f0c5c0008315026a142c093810c8173165c0fc872b04b2085405c86f684b307e439583130b2a165c18a8259065e18a42c5863508160ab44df898f081d07e60ca81f8842b16540ca81f7099507e618a800b1b620c4c10a40b9862a06540058db1062602e412c81f884b70c4c18a8e931d523a9c1f18eaf03c6234212cc3130b2e0c54395832f0c52154c20540b9862a0c5c0ca85950b2e002c188831303f607dc395840f0de201e412489c10a5e1fec0558509004206cc86380b8847f044c11f425785b6095c06d80e506c1095e17082db01a509161898001062a0912129c31300020c542578245881615f4217842905f10466000899f01b502061898001062a0b7403b80810ac2046436d840a847f0e6410f408386260c5410080a10dce00040418561081210a41ee8300842b07ec0fcc225218e0842042c195000202847f2808505ba07e4162821484631034765422b8e063b52112c2251d8a0fa4765422587de0f8c76a422183f60c4c18a82011b620c4475c882f10d2234210fc3170622089c24188fc843b0c5c1898001010a036c2ac84b28437042c83841498562052210cc00105ae0b640414211862e0c4c18a820110d623420cac5950fcd038e12c90d701c60bac0ca420f8b061b1412a40738b4a))) (q (q (ReplayFast.packedGroup 6 0x7241de802d003200fc501873d029a025c3b7875308ce11a4382804104ba014e08f82c1210d010e01e81c9077a00b400c803f00163ad40318507007a014c016803f03920ef400c800b1d6a018c18b8043059203fc49f8eae80a700f4016803f00a6018e0058e4880a707241de801900163ad41398ea8808707241de8019029a117c897800b1d6900f6016864f007e00f426b8043077a40343e48ac51469010e01e803f017500f601e803f1cb100f622d83bd08be0c8c01e802d0fe203a40938efa807b00b41de845f06461fc407480df1e2609cc0c98f2c805b0ef401f80330632007c031845f06461fb43f78fcb101a00b47308083007a3c44017845d09120cfc1eb83a70332222c1ea403d803e0ef4031845f06461fbc406802d007e398418b810917aa3762016c3bd00c6117c19187ef101a007c016838b0212046c0a1803f1b92145c72f402d807a018c1de845f06461fc400f803f063200b422a80530a06010c282852b1cca03cc73140539cd6014c28380f31e26050c07a402d807a018c1de845f06461fb47e587f1003e00cc77880431dee010c22e84890b3611d4238863311e237041fa802d13120e9c16385c50d7a1f8201ec063077a117c19187f1003e00fc05f83511cba030401e8f0d08ba09cc79180f309563c82060c01f007e02fc1a88e5d077a018c22f83230fde203408485171b8d02fe1de806308be0c8c3f7880d0fda3f2c05f80f909ae1d0205fc01f007e29b405dce590a0a3bc2031c01f00c5020e26b850501f23c42031c03f1586087a029c50703d100f678685051cb9007e1de803f0392007c01e85d900820d341a8876b0eda1ef442f825d0f1217f4031829b0a420824029813110de227c38386d500d9014e29087bd04ba1e24160829b02aa03b4383403d803e0ef401f843d007a17f442f88610fe21d4c18f8789069e0a64029403d807a0304210403d854a07241de80bb22ea00f4041811481770a941de876b0fde02ea01ec2a5077a00f405dc31f01070d3c029c0c10a46014a01ec2a50a460ef43f787f11f9205543c486d501421abc43b83a10182047a00fc1c9077a00fc19180b90fda1fbc3f88fcb0ed63f244269175007a010412e87890bfa084c21382a50a520b04078808302aa1b5400580a10d5e007c3f1886d10ee21e4438879b0f960e84545907b00ca047c05f80bb0482065c12f86b3096e12f419c4083854a020a078c2a501e6020e0768290807f020c0e483bd007e0c8c3f7876b1f92139a01fc08301e20ef401f843d08be11642448117150e0c7a08bc117077a07241a7813710c217f408e876d0f7a1e2413b80b5103904767ec811d008104de0e48514822f0ef40e4864301d226d439e40f1826e075404180f1047a3d9c7148351022d03c604180f1026e075468140f1877a07244b583530fde17647e480f0826f002c01f8eb5026e3aa44ae8eb2826f0ed40938eb28107002c5198397010616ec1de839703aa3bd47788efb0376058452683e102863bda041cefd007f10f43bd827f03920ef43c487b90f7a1edc3b9876d0fe2216c01e803f00823f643a2896b063e0c8c2fe808300c61094291834f0df6084c235882b104e41dc49490d50fca19b409883eb026e078c037421f877a002c74981d50fc2028477a821f047a339a14fc29f1ea50236023808d0f390b3624482b681df345468980ef1a21057e3658ea90546057a164c6431d6507be75a86451d6107a62828f1480fb07a40f7807c858b168c39a42a39d52262475a429d826606c20a1c143072e002c2d08ea5062e050c151816700160ecc09387d10a8d050e00582c5053a0b142d186eb031e1e7c17d823302850b162d18691058a063c3cf82e505f608cc4af8143859a050c0ba42c5801616840b385171b623a940818ea7097e3ab209fcea7027e338a161c10304410af629585f4856f1fdc0f842ad8206373a112c48909ae0892131c47904c50aae121824700f9077e48784a30f8d053e0a78ccb1a1e118c0a6414f841a1fc43048ccd1a32150c0a7893480cf0c640338a8903bd08ee21b863e841f08ec2cf81a3104620cc10786368543160c362423b8b3e08ec2c6883304a90a7e67c8f31026a387a112c225067d05863c78160853b248472442979a923a9c10f8ce284a715ec221423b833e094a06bc23b01ad050619a814082df15cc0b742858b3a0de2000c0010585095e2d1828482f70bcc12b416b82d605ea149ccef0b4233a213ec27d1d29059654f8f4d075639b2006c165031200340c3425984b235aa145c30305f60744270423984722152142c2330ced0a0e2b0855d069109f62d08eb084f70d64071427982461d2c484427588560222138c103142909be00590c684b73d0c7a38d611e923cbc79f87810c86096a136ccf71e863d1c7a48f2f0a963872135c19d0d71099637c83810b8d096e1da81f482333d1c7a481191e8509666b680e31acd095e17882d90775092611a81ac848b00ac34341bf8bfe095c02c8231049209140df42578b42106c0d1862f088e18ec5c982350b0218fc129c58d0b8d09262d285a1035a124c11a81810cf20dec1bb83bf121508c62d281030f3e3d14124824504610926081800b12e23a9a122c5a102060f2412280590b42002c0e2895f1d51091611885a10016042c33d85a1049205640f18245027208ec3a98489051a) (ReplayFast.packedGroup 6 0x129430a4035805a0b140a1402d807600b420e804500ca056401a800b008e016417b806080cb00d4022800b007600b44c4841d1d5e3aa40858ea500320ecc6a4888100d9011e01a806f001600b40818eaf1d52078c09c810b0ea63a944828767027d0116037800b007600b401a804503523abc75a859f0366027c0e080651d4a00646a480151b62011c1f7890306961ee42e488630e9101962d080c5102e3ac2022c02d00ca01142f582b880cb002c01d802d083a338a022c071001600d40818065008a0a5c014821480cb002c01d802d00ca10747524065805a0e5c0324071807600b4038807315b216e436481df050a0f0c0438375038d01ce005802d0b420e5c7524071806a0c641a98a6d008a002c0168eb50fa21914758859b057901be005803b005a1074749406d802a338a01ec0cf139900ee0058045005a00d4749803d007606cc67180651d4a00641a983ad1a9229b475485051c9203dc0d540658016018e0858e051d520504115403b808a00b401a800b1d2600f42cf831702e605c422382610382018c01d824d0b420bd475281d11faa36c4023808d0b11018e016859f05cd01866a480191d4901161cb802c806b00d4161841d005900d616181d5058600b401a85a1058600b4081804500c218dc20d4061834608f42cf8264808b040c161802d034600d4031804505ea0bf40388187212e0764337845b014600b43ca81030bd6141c50a4045805a0b0c01a804500c1018e0d1859f0c020952030c2c3005a068c86f8034808b08cc15540358346167c107826b03b209844118035054218fa021c55308110106044808b004a02ca01ac8230476172a016c103005a3bbc081802d1e8a040c01680351e8618b42d081031e8e08c47a58645139e1bec0e1883b089a1c6201ac02d0206010402180451e5e3d0c0818f450c5a0c5c7ea82ad03c600d417b8f3f0b561a0201ac3171faa0ab40f181031e9600d40ea8f48808b00b402282ad0082040c7978d611e8a219c7a14045808200b40818f2f1ac23d147a181c9077a07342a2845f10be218422d815d0ea63cfc3c489890a0a1962021c02d0585010601681031ddd00fe0fd81e4805b010c0308045005a01642d281d5020100b60208061008a056401f8043005a075403185a307de040c79a8993133214fc3c04063808201840228159007e00b403180650c8608444b1848907a23cc2032c02d1e71018e0168f3a808b010c0ea8061008200fc01680450b4228ac03281dc808b0184020803f005a011403185b907c21ca44bf85db0f76135c1d7845d1302071a022c0451b9a01960f183ef01d5018e0318061008200fc08183172062271c73585ab1ba23d541ab8f5680c7169400385b9008601840328041007e018c2d28a95092e3742033c1b108ba1d5406c40638e521ddc0f183ef12c601bc244829c80c3018418b85a500c6031c83f40658b4a168460e863b0359018e0308043008216940df4061808200fc01683171faa018479a8d5f1e7a07244c48f31087e0812030c3171faa010401f802d00c2192479a8d5f133624b47984061808600b40ea8f3a808700b40058ea50086002c029c10b125a3aa2021c00b005a010c020803f1b62014c75286451d6a016411f405387de078c394806d03f21eec7e4833b12060d2c0db81c90c5a3aa475e897b1aa1010e016800b1d621684752404180a6010c020803f041a1db427680611bae07ec7a8805902820262030c31717aa031c7388f5112e63892029c043008235a45888dd703f6271c7a840418082075401e40419eda010c2d08040808700b479b40418c863daa01fc03f00823bdc00580431d2501265268efa808716942d081bf1469010677b803f0b4a0104003846f0b4201b44dc8ef50c5a010c1f7894300c2122438a8266808700fc0058e9312e237040638226808300fc10688111dea0c5c02080431e4e372c7ea80c71aba046c78940439dea00fc020802d1dee01b44dc8079107608343dd85a10c5a010c02985b100921a9c1f08f11018e3762029c62d0b4a0d2c1ac81c7075e093c0e088a1183a06342468292809309a419b40438c5a01e441e883b041a2044005827d1b621a9c0bc85b1031a0d2c03981c713ca0a8a020c00b00863a7c0208ea0808707ec03c883d0b42010c7938f2b1e260fbc02c82011e5a33c40d08072808707ec03c883d107616840208f251e1e1a9c02c8f290df60b2c0248660808301b44dc807910760fbc11789430c5a01841a58683038e16cc1d7818d0e22093a01fceed005b00fc0168317206227a201fc0191ace00b60168351003235a449b86df1ac500f60058eae805b271c1a88317005a3f540cd8ef0805b00b418b8fd503ba0d4449d89991ea100b61a88317005a3f546ec893b138e3c441a8893b14ea3e7c0f18120805b00fc2088351062e40c44e380411cd627c4016897703c63bc2016c1d51f42190c01e802c80830d4449d8937135100fe208800b06a236c449d816705ee3ad432281bc807b0d4407487f1076100b6033810e803300f40e4802d077a00fc00c804302ee018c029832301721fbc3b58fc9109a45d4020825d0f1217f41038427054a0b0414087d70faa1e5c3e290d500ca02740f3860709e10196213890300ca128407e405383920ef432b846708d22a642fe885f10c21db43a980410f120a640294063807a)) (q (ReplayFast.packedGroup 6 0x242409181db033e0d9401c89591162275c11983db0cea0c2414184ad01a90106484819f033a19ac1318217079900fe0008a20807b431c0008eaa807700042484039890a187c0ed8568806b068c0c3834506ba1be2016c3151005007e0008dd31aca251c67d40199faa01f410c818a8027023c25383f900d10006000802d0016007c01c80131d52179c04a80350076383400c81bb021e34c41d783d700520ea201dc035005a002c00080131d5202543928039003e06f402840358016000401a8ea4802700e40008013001636c400f81fa80730004161401f8002040c00f80390441007e016800b0002007c75485e7006a0c5c826815f03dd00e6000800b005a007c75485e70cc6002c000801f1d5200d47588a310c860bdc76180191aad007e01a80010026002c6d8802d0716050c75886450c863ad401c803b1d86007c708403b8002004c0058db107c600b42f2838b02860ae40e58225063900e60058001005a0e2c0a18eb1006a040c75b8e091d9e11a444281ca806b002c0008062803f1ad47f491768027002c000805300023a9420880011a920064161400183aa0002003c027033e06744eb8305024a10d2000c397006a00b408180070f3e1694000803b0026007c3d9803d03ea041401c83b319f100f601680070f3e00d42d280010026007c0408753020600ec3d98eed1e723cd46af8f3b04ba2d9c071401f809229ac01e8643003e3ce201ec0191e75004e01d803502060d0c009403b800200b4003879f0b4a00d40f08aa5034200ec0114013800e00b43cf80010b4a004c01a810304b608343f88103034a117c3d983208027040c79740018026001c016879f062e3f540ac82f70b4a179401a818f0c2e40c481582fb039e00fc06b80010d1212240b680d3031a08dc07d803d06521c540ad806500ba135c0e2891708b61bd41d78651012202c201fc02d031e0bec009822301cd00f60098007005a1e7c2d28035020609b2009c3171faa00b4003879f0b4a00d408181a10d2206240b7803d12a5001e01a8103000e004c4b881a10312117412980cf12a5004e01f84a50082001c22d85a5005a185c3998489002600d408186510e1a102c451806680830104016818f088e00fc24c801305f60c5c00180e700da00fc25280131146011c0c18372808300b430b8001073d00fe003845c8027001c22e802d03e6123c5e98007006a129414780450b26116c0308651006a00b40f9848f051e12945e980450b26001c22d806101a2122418b8fd5018e16e4081804107ae1ecc12d820d0f760cda003c013007e00b418b800300b2001c018871f130e155c1f8845880b3004c01f8691062e3f54016818f0c2e073c48880d50832000481981b4802700d4309802d062e154402c80030d22229c0098531031e073c00082ba80b30c5c001803f08aa0ba40378551005a040c03880730a2200c42be848f03e602cc068808907ae285401a803f09ae16e402c4073807e001a038c02d062e000c01f8bd300d901be016871f03c201b60038030807f13e4277803f00da068417f80cf031101b601f845505d21224282806782060c34009802d018e00d42dc87b32056271c056821b0cb20ab467b8d61011e247a01fc50509f2031c01a803f0b4a1a7201fc4f9005a179c01f8044808f00b42f38045805a05fc393403f8fce0114349803e808b00040b9403f8a0a13e40638294800f0c5c818802d205600d45ea800712e20684185803b807a0622003c31717aa40c400380350b72040c01d813b1ddd00ee000862f031a00d401f8f4f19f23d5413d8f52800f0c5c8188bd5006a040c12d80350b7200fc14f4001805a01143f3803b000e1d4422f8735006a1e7c2dc8001091e08a41cb80d9031212240c68047007e083407789311e9d011e0818118807700b402287350fce00042478035062e063c30b803b083a003406182b302a240c401a802d008a1f9c000848f020601b412d4045800205a40c44001806a2e4c0168103048e011c2d2859f02d200f401d8bd3008a1d6c4a9800102c5011601a8047005a05a45e985a5007a164c130823505662e4c23c8237020601140ac88af0dea035c38a84d70a0e140c2448a1500cb167c2d28035014e071402ec1fb03ee07b2022c02d006a011c0b4831700062f4c2d2803b0b3e164c130823505620acc1578b93045216e42bf8065008a1c34310843b164a01740334045806a16e41eb8045059a1172022c3d7006a16e426b87550746261c244804480db00b417680350f3e16e43f3806780ce00646998d6b026a331a033ceed19ea357c79c8dcd121a3cf2032c1031e8e387479784690231011e01680350f3e16e43f38261046a0ac41578b9308f20e5c0b88693008e117422d8489051e0344252811100c21944848862707ae0adc1384061805a2d7c16a8627085615e2023c317000600b439a87e70f3e011c0038aed0ea2115406a80670c0a1f02023c02d0fce00d41cb8261046a0abc0b88693062e000c39a879f1726040c01d857f00c2189c848857d0876011c453851110a6096c01a802d0f3e16e43f3829f07c60792030c03509ae00b439a879f0b721f9c1eb804709e609c402cd01f053d011e01a803b072e135c18b8003005a1cd43cf87e70206229c2888107130e122412d802d0fce00d43cf85b9008b083480f87bb1e62297c19b403b8ae6) (q (ReplayFast.packedGroup 6 0xc0008027002d000600385a500022d6c0d080530039000600080070b4a0c441cb828b0012071c594834b045a29843a7800c801300040078c4f14c214cc004400f872e1694145800706220d2c116843101ce00361c380d30312062c2b48133031a074c000800f003e004c12c40098002001c2d286d7210a120422984ce800f0004070800712120634091834b072e00246ea800d1bb2038c28f400d8b4a0e5c01c40098002001c0048a17007e0054003800d0022078c484818d02460d2c1cb83e90036359c11c81ea8037023c1ff84a6802b001c004800d00220e5c2d287e7155e33f46638a2d007d0046188801a801b0004188800d20622694003812312120e5c0ed819d0cba0c4481881830b4a1f9c332840306821b62006c00712120634091834b072e16940088039001900460088007001224240c68123069616943f3801519fe3d441dc8324802b001c1cb8909033a197484180090062060c0c681230696169402087e70cca0f5c0498501022204cc01c824b002a023c25383f900d5005667e8d0101c6340a008c03f0382416c0e48007072e24240ce865d210600240188183031a048c1a585a5008235a433280930a02044416c8047001b092c12c4009807e24240c6812306960e5c84185a50fce0ccc095802f0052004400681c91ad200fc000838b0392359c0dc8009005a104a008c00102560e5c6ea8dd704f21bbc016807a801b00fc00689030f721d8c4218a4f094e07ac6b3400d8002268c502400792e200fc0008b5b049600ec2d28311000e003400f800f002e00bc50b820300ae2a7c0d7813d057d0036000824b0da62d6c01d85a50622003c00b8203005e285a003c247048616941b68007002d002600086bf0fb6191a002c045009200140068011001200ec00a8353003f00044244015800200ec00480150042008c1258cfb007e00040158017016a091c0be8d65003e18740b28a17004a0afa015c0011c4100960178036804702dc066875c8043000401d802104962822010c00114c6008425d8d9a804300040268dd2802b000400480150dde0e145518148802b000401280010012005c10687bb072e008400a8019075e0d44087896d07ae285c2f38a8e8023003400280450092004401f80010056168c00480230066258458b824b1412260c39f8a7b07d21d32019c00113bd00ae000802584961b4a011c313003600041258056802301140248005000200fc008800900460d2c01a8025006607241de802b19b234641278d1b0256053a015c35b0031009618980090022008c1a5803500360004666835b1b05008e008802300020c4c00b90311ac9008e1de81f4802312ec1898011003740c400b4011802204ac00d80b71a6600fc00c88671c49006e01a885d0696074c34d803e8023000401f8009002221740e980b71446285c4b38d328023002400c803f14460d6c00880b7031a061c5668d32802302dc69984071c3d00360028049008a00240c4818d033e068c008818b093a0a0c00d81d302660b741dd8151000e003401180250032288c1ad801320f900960c581d301021d4c02840238002008c6f88cd513e60872011c03f01021d4c14680b70392347a008c189002212ec0008dd28023000401d81a3031a0024011802506a62b7c0158489067a1fd43b084a70022037406981470032000419e87f51076026c86185b7017a194c720817d1a6900ae0d1819f031a036406d80dd028e00444eb876303e2012c0064025800233ea011c03b0012288c1a980cd016e055c0578e288043000415f801907de043a00cc0011435005600080a103ea02143ab86e2801b00043698a9f04ae1c2c36384cd0415001602280490002001400a800915be252c1284005801a00540048005003208cc03e8021000208cc56f8247031e051435d89c910a60a2451f842f005a1022010c00100be0c4c0074019800a005411a82a70562091400b4005800200140d181d9002a217403e82b5001a2c241228ade800b00041258019001a00540048adf00560514452819102ea168c3df863d0906119436986c3143605241a580048033000456f801905520ad41224019801a0054004807d02a6005e0008ade801b04bc0068655073d0036000801515be003400b8025042e062c03e82b100aa01d40864017825e00340b887bf004a271c0c18263002e401c0a580a513ae0ac402d8a1f0225005e0978fd5001a05c401280170562015403b810c802f3f542cb884f138e275c00c817b02fe029402190aa802b067c8894009802e0054004830305f607442f74009802e00540638009034208f40eb80210926307456b807d03a203240728185009e0dfc06582748043005c0638009047a168c01040178342187c000816b0906065400181a1047a005c177801d0b262a94857802305ae033c07280210e860d24004812b11460fec1d1807f03fa0a1c30181290a7a021a010c0010da600ec03c8fe708ca0c841a88a1a803b124c1244017800205ac11e84830342249c00b8679004207fc05580a9212211940028a1a802f0654818823d003a02ac00b837f0ae6131436c401d832a40c40d0823d003a134c1bf84c30afa2a9485785bd05ae0c14096903280a7060401181a680a3000401f828d03923592024c0010f21011e5f4839a808b09bc02240378256179c01b803a808b00040058eaa8073) (ReplayFast.packedGroup 2 0x5001600f400388a10002416c11989d70b4a30745f4800312b1001e00085a5000e002401d841d0071002600481c1007e25c40008be9000e0e5c0c4818b0006074c06c828d09121ee441b8018801325c400f400383b61d3c62740018622)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33213 : (runProg 6 (evenMask 217) (s33213,get4 s33213 0) p33213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 54] [15] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [63] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6689 := (m.poolC false [54, 57] [15] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h25 h50 h51 h54 h66 h67 h74 h75 h82 h85 h89 h115 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s33213 := ⟨⟨⟨⟨⟨⟨(R u65 Z30 65),Z3654,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1200 u85 85),Z5464,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2019,(R (R Z6406 u25 25) u89 89),Z2019,Z2019⟩,⟨Z2789,(R Z7200 u74 74),Z2789,Z2789⟩⟩,⟨⟨Z346,Z3852,Z346,Z346⟩,⟨(R Z1489 u25 25),Z5658,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R Z2185 u74 74),Z6580,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3000,Z7450,Z3000,Z3000⟩⟩,⟨⟨Z648,Z4696,Z648,Z648⟩,⟨(R u96 Z1651 96),Z5812,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2337,(R (R Z6836 u25 25) u89 89),Z2337,Z2337⟩,⟨(R u54 Z3167 54),(R Z7646 u85 85),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5192,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1866,Z6052,Z1866,Z1866⟩,⟨(R u112 Z2480 112),Z7006,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3397,Z7748,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3704,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1242 96),Z5495,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2045 48),(R Z6460 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2834 u115 115),(R (R (R Z7241 u25 25) u74 74) u89 89),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z380,Z3875,Z380,Z380⟩,⟨(R u32 Z1533 32),Z5727,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2226,Z6640,Z2226,Z2226⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7576 u85 85),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z695,Z4854,Z695,Z695⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5847,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2360 48),Z6888,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3229,(R Z7676 u85 85),Z3229,Z3229⟩⟩,⟨⟨(R u82 Z1018 82),Z5303,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1907,(R Z6104 u74 74),Z1907,Z1907⟩,⟨(R u113 Z2556 113),(R Z7050 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,Z7813,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3763,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R Z1386 u11 11) u25 25),Z5541,(R (R Z1386 u11 11) u25 25),(R (R Z1386 u11 11) u25 25)⟩,⟨Z2086,(R (R Z6504 u25 25) u89 89),Z2086,Z2086⟩,⟨(R Z2892 u118 118),(R Z7275 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u9 Z466 9),Z4164,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1574 32),Z5754,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),Z6713,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3099,Z7594,Z3099,Z3099⟩⟩,⟨⟨Z748,Z5053,Z748,Z748⟩,⟨Z1796,Z5869,Z1796,Z1796⟩,⟨(R u48 Z2403 48),Z6936,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7698 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1095,Z5380,Z1095,Z1095⟩,⟨Z1951,Z6164,Z1951,Z1951⟩,⟨Z2673,(R (R (R Z7107 u25 25) u85 85) u89 89),Z2673,Z2673⟩,Z3528⟩⟩,⟨⟨⟨Z308,Z3817,Z308,Z308⟩,⟨(R u96 Z1440 96),Z5582,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2144,Z6540,Z2144,Z2144⟩,⟨(R Z2967 u50 50),(R Z7431 u85 85),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R Z590 u11 11),Z4556,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1608 96),Z5782,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2310,Z6787,Z2310,Z2310⟩,⟨Z3126,Z7620,Z3126,Z3126⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5146,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1843,(R Z5984 u85 85),Z1843,Z1843⟩,⟨(R u112 Z2436 112),(R (R Z6983 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3351,(R (R Z7717 u25 25) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z1163,Z5411,Z1163,Z1163⟩,⟨Z1989,(R (R Z6306 u25 25) u89 89),Z1989,Z1989⟩,⟨(R u49 Z2699 49),Z7130,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨Z159,Z3661,Z159,Z159⟩,⟨(R u32 Z1210 32),Z5472,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,Z6420,Z2024,Z2024⟩,⟨Z2807,(R Z7218 u74 74),Z2807,Z2807⟩⟩,⟨⟨(R Z351 u67 67),Z3859,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5703,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2189,Z6596,Z2189,Z2189⟩,⟨Z3011,Z7458,Z3011,Z3011⟩⟩,⟨⟨Z660,Z4757,Z660,Z660⟩,⟨(R u96 Z1655 96),Z5816,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2341,Z6841,Z2341,Z2341⟩,⟨Z3190,(R Z7659 u85 85),Z3190,Z3190⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5225,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1870,Z6062,Z1870,Z1870⟩,⟨(R u112 Z2484 112),Z7020,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3434,Z7756,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3713,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1307,Z5502,Z1307,Z1307⟩,⟨(R u112 Z2058 112),(R Z6480 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2839 u115 115),(R (R (R Z7246 u25 25) u74 74) u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z391,Z3879,Z391,Z391⟩,⟨(R u96 Z1547 96),Z5734,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u75 Z2230 75),Z6652,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3055,(R (R Z7580 u25 25) u89 89),Z3055,Z3055⟩⟩,⟨⟨(R Z718 u74 74),Z4875,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1752,Z5852,Z1752,Z1752⟩,⟨(R u48 Z2364 48),Z6894,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3236,(R Z7684 u85 85),Z3236,Z3236⟩⟩,⟨⟨Z1025,Z5307,Z1025,Z1025⟩,⟨Z1920,Z6118,Z1920,Z1920⟩,⟨Z2645,Z7073,Z2645,Z2645⟩,Z3501⟩⟩,⟨⟨⟨Z282,Z3769,Z282,Z282⟩,⟨(R u75 Z1405 75),Z5551,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u9 Z2093 9),(R (R Z6509 u25 25) u89 89),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u49 Z2904 49),(R (R Z7412 u25 25) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z478,Z4236,Z478,Z478⟩,⟨(R u32 Z1578 32),Z5760,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),Z6722,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3104,Z7599,Z3104,Z3104⟩⟩,⟨⟨(R u75 Z763 75),Z5071,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5906 u85 85),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u48 Z2408 48),(R (R Z6960 u25 25) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7703 u25 25) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u54 Z1105 54),Z5389,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z1968,(R (R (R Z6190 u25 25) u74 74) u89 89),Z1968,Z1968⟩,⟨(R Z2677 u115 115),(R Z7114 u85 85),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3824,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z5603,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2156,Z6544,Z2156,Z2156⟩,⟨Z2984,(R (R Z7435 u25 25) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨(R u32 Z1631 32),Z5786,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2314,(R Z6819 u85 85),Z2314,Z2314⟩,⟨Z3134,Z7631,Z3134,Z3134⟩⟩,⟨⟨(R u82 Z924 82),Z5163,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1847,Z6000,Z1847,Z1847⟩,⟨(R u48 Z2462 48),(R (R Z6988 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3373,(R (R Z7722 u25 25) u89 89),Z3373,Z3373⟩⟩,⟨⟨Z1180,Z5416,Z1180,Z1180⟩,⟨Z1993,Z6312,Z1993,Z1993⟩,⟨(R u113 Z2724 113),Z7138,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3668,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),Z5477,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2028,Z6436,Z2028,Z2028⟩,⟨(R Z2813 u51 51),(R Z7225 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z356,Z3863,Z356,Z356⟩,⟨(R (R Z1518 u85 85) u89 89),Z5712,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2201,Z6616,Z2201,Z2201⟩,⟨(R Z3021 u51 51),Z7472,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z667 u73 73),Z4774,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5827,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2345,Z6857,Z2345,Z2345⟩,⟨(R Z3208 u118 118),(R Z7664 u85 85),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z999,Z5264,Z999,Z999⟩,⟨(R (R Z1894 u5 5) u33 33),Z6074,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7040 u74 74),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3451,Z7767,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3739,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u82 Z1348 82),Z5506,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u112 Z2067 112),(R (R Z6493 u25 25) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u54 Z2852 54),(R Z7251 u74 74),(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨Z404,Z3885,Z404,Z404⟩,⟨(R u96 Z1557 96),Z5745,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u75 Z2235 75),Z6672,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3067,(R (R Z7585 u25 25) u89 89),Z3067,Z3067⟩⟩,⟨⟨(R Z723 u74 74),Z4910,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1763 u66 66),Z5860,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2378 112),(R Z6904 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3255,(R (R Z7689 u25 25) u89 89),Z3255,Z3255⟩⟩,⟨⟨(R u82 Z1030 82),Z5368,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u54 Z1927 54),Z6130,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7096 u25 25) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3512⟩⟩,⟨⟨⟨Z289,Z3793,Z289,Z289⟩,⟨(R u32 Z1419 32),Z5562,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u9 Z2102 9),(R (R Z6520 u25 25) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2947,Z7416,Z2947,Z2947⟩⟩,⟨⟨(R u75 Z557 75),Z4392,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1599 96),Z5768,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2285 112),Z6728,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3109,Z7605,Z3109,Z3109⟩⟩,⟨⟨Z774,Z5101,Z774,Z774⟩,⟨Z1821,Z5938,Z1821,Z1821⟩,⟨(R u112 Z2428 112),Z6965,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3326,(R (R Z7708 u25 25) u89 89),Z3326,Z3326⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5399,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1974 u118 118),(R Z6208 u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 (R u49 Z2682 49) 54),(R (R Z7120 u25 25) u89 89),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3591⟩⟩,⟨⟨⟨Z329,Z3828,Z329,Z329⟩,⟨(R u96 Z1457 96),Z5628,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2165,Z6560,Z2165,Z2165⟩,⟨Z2989,(R (R Z7440 u25 25) u89 89),Z2989,Z2989⟩⟩,⟨⟨(R u9 Z624 9),Z4620,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1643 96),Z5793,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2327,(R Z6827 u85 85),Z2327,Z2327⟩,⟨(R Z3153 u121 121),(R (R (R Z7635 u25 25) u85 85) u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z5179,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1852,Z6016,Z1852,Z1852⟩,⟨(R u112 Z2472 112),Z6992,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3382,(R (R Z7730 u25 25) u89 89),Z3382,Z3382⟩⟩,⟨⟨Z1192,Z5427,Z1192,Z1192⟩,⟨Z2002,Z6322,Z2002,Z2002⟩,⟨(R u54 Z2749 54),Z7152,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨Z186,Z3686,Z186,Z186⟩,⟨(R u96 Z1235 96),Z5484,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2038 48),Z6448,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2827,(R (R Z7235 u74 74) u85 85),Z2827,Z2827⟩⟩,⟨⟨Z375,Z3869,Z375,Z375⟩,⟨(R u32 Z1522 32),Z5720,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2219 75),Z6629,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3032,(R Z7570 u85 85),Z3032,Z3032⟩⟩,⟨⟨Z677,Z4811,Z677,Z677⟩,⟨Z1712,Z5835,Z1712,Z1712⟩,⟨(R u48 Z2349 48),Z6863,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3223,(R Z7669 u85 85),Z3223,Z3223⟩⟩,⟨⟨Z1014,Z5269,Z1014,Z1014⟩,⟨Z1900,Z6088,Z1900,Z1900⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z7045 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,⟨Z3458,Z7778,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z263,Z3759,Z263,Z263⟩,⟨Z1369,Z5529,Z1369,Z1369⟩,⟨(R u112 Z2074 112),(R (R Z6500 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2873,(R Z7262 u74 74),Z2873,Z2873⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4020,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1561 96),Z5749,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2254 48),Z6700,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3077,Z7589,Z3077,Z3077⟩⟩,⟨⟨Z740,Z4971,Z740,Z740⟩,⟨(R (R Z1787 u3 3) u33 33),Z5865,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2388 112),(R Z6913 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3264,(R (R Z7694 u25 25) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R Z1064 u17 17),Z5374,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R u54 Z1934 54),Z6143,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2666,Z7100,Z2666,Z2666⟩,Z3519⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3800,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1430 32),Z5574,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2133 u73 73) u121 121),(R (R Z6532 u25 25) u89 89),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2953,(R (R (R Z7423 u25 25) u85 85) u89 89),Z2953,Z2953⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4512,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1604 96),Z5775,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2300,(R Z6757 u74 74),Z2300,Z2300⟩,⟨Z3117,Z7612,Z3117,Z3117⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5140,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1828,Z5951,Z1828,Z1828⟩,⟨(R u112 Z2432 112),(R (R (R Z6971 u25 25) u85 85) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3335,(R (R Z7712 u25 25) u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1152,Z5405,Z1152,Z1152⟩,⟨Z1978,(R Z6228 u74 74),Z1978,Z1978⟩,⟨(R u49 Z2692 49),(R (R Z7125 u25 25) u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3596⟩⟩,⟨⟨⟨Z336,Z3832,Z336,Z336⟩,⟨Z1476,Z5647,Z1476,Z1476⟩,⟨Z2176,Z6574,Z2176,Z2176⟩,⟨(R Z2995 u121 121),Z7444,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u9 Z631 9),Z4640,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1647 96),Z5805,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2332,(R (R Z6831 u25 25) u89 89),Z2332,Z2332⟩,⟨Z3158,(R (R (R Z7640 u25 25) u85 85) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z941,Z5186,Z941,Z941⟩,⟨Z1858,Z6032,Z1858,Z1858⟩,⟨(R u112 Z2476 112),Z6999,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3390,Z7735,Z3390,Z3390⟩⟩,⟨⟨(R Z1196 u85 85),Z5455,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2010,Z6336,Z2010,Z2010⟩,⟨(R u54 (R Z2756 u50 50) 54),(R (R Z7190 u74 74) u85 85),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z3656,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R u32 Z1203 32),Z5469,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2020,(R (R Z6408 u25 25) u89 89),Z2020,Z2020⟩,⟨Z2795,(R (R Z7215 u74 74) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R Z347 u67 67),Z3854,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1502,Z5679,Z1502,Z1502⟩,⟨(R Z2186 u74 74),Z6586,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3005,Z7451,Z3005,Z3005⟩⟩,⟨⟨Z654,Z4716,Z654,Z654⟩,⟨(R u96 Z1652 96),Z5813,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2338,(R (R Z6837 u25 25) u89 89),Z2338,Z2338⟩,⟨(R u54 Z3175 54),(R Z7648 u85 85),(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z967,Z5211,Z967,Z967⟩,⟨Z1867,(R Z6056 u85 85),Z1867,Z1867⟩,⟨(R u112 Z2481 112),Z7016,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3399,Z7750,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3708,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1244 96),Z5498,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2047 48),(R Z6464 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2835 u115 115),(R (R (R Z7242 u25 25) u74 74) u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z382,Z3876,Z382,Z382⟩,⟨(R u32 Z1534 32),Z5728,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2227,Z6641,Z2227,Z2227⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7577 u85 85),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z697,Z4859,Z697,Z697⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5848,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2361 48),(R (R Z6890 u25 25) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3232,(R Z7677 u85 85),Z3232,Z3232⟩⟩,⟨⟨(R u82 Z1019 82),Z5304,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1912,Z6109,Z1912,Z1912⟩,⟨(R u113 (R u82 Z2557 82) 113),Z7069,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3467,Z7819,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z276,Z3764,Z276,Z276⟩,⟨(R u75 Z1394 75),Z5543,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u9 Z2087 9),(R (R Z6505 u25 25) u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u49 Z2895 49),(R Z7276 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u9 Z469 9),Z4216,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1575 32),Z5757,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),(R Z6714 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3100,Z7595,Z3100,Z3100⟩⟩,⟨⟨(R Z749 u11 11),Z5056,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R Z1812 u115 115),Z5870,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u48 Z2404 48),Z6937,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7699 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u54 Z1099 54),Z5381,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1955,Z6168,Z1955,Z1955⟩,⟨Z2674,(R Z7108 u85 85),Z2674,Z2674⟩,Z3536⟩⟩,⟨⟨⟨Z309,Z3820,Z309,Z309⟩,⟨(R u96 Z1444 96),Z5583,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2145,Z6541,Z2145,Z2145⟩,⟨(R Z2968 u50 50),(R Z7432 u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z591,Z4560,Z591,Z591⟩,⟨Z1624,Z5783,Z1624,Z1624⟩,⟨Z2311,(R (R Z6807 u25 25) u89 89),Z2311,Z2311⟩,⟨Z3130,Z7628,Z3130,Z3130⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5147,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1844,(R (R Z5986 u25 25) u89 89),Z1844,Z1844⟩,⟨(R u112 Z2437 112),(R (R Z6984 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3352,(R (R Z7719 u25 25) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z1164,Z5413,Z1164,Z1164⟩,⟨Z1990,(R (R Z6308 u25 25) u89 89),Z1990,Z1990⟩,⟨(R u49 Z2700 49),Z7131,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨Z160,Z3663,Z160,Z160⟩,⟨(R u32 Z1212 32),Z5473,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,Z6424,Z2025,Z2025⟩,⟨(R Z2808 u51 51),(R Z7220 u74 74),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R Z352 u67 67),Z3860,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1515 u89 89),Z5704,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2192,Z6600,Z2192,Z2192⟩,⟨Z3015,Z7468,Z3015,Z3015⟩⟩,⟨⟨Z664,Z4763,Z664,Z664⟩,⟨(R u96 Z1656 96),Z5819,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2342,Z6849,Z2342,Z2342⟩,⟨Z3191,(R Z7660 u85 85),Z3191,Z3191⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5230,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1871,Z6064,Z1871,Z1871⟩,⟨(R u112 Z2485 112),Z7031,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3436,Z7757,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3715,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1328 u18 18) u25 25),Z5503,(R (R Z1328 u18 18) u25 25),(R (R Z1328 u18 18) u25 25)⟩,⟨(R u112 Z2061 112),(R Z6484 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2840,(R (R (R Z7247 u25 25) u74 74) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z392,Z3880,Z392,Z392⟩,⟨(R u96 Z1548 96),Z5739,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u75 Z2231 75),Z6660,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3060,(R (R Z7581 u25 25) u89 89),Z3060,Z3060⟩⟩,⟨⟨(R Z719 u74 74),Z4899,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1760 u66 66),Z5853,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2375 112),Z6895,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3248,(R Z7685 u85 85),Z3248,Z3248⟩⟩,⟨⟨(R u82 Z1027 82),Z5308,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1922,Z6120,Z1922,Z1922⟩,⟨Z2646,Z7076,Z2646,Z2646⟩,Z3505⟩⟩,⟨⟨⟨Z283,Z3771,Z283,Z283⟩,⟨(R u75 Z1406 75),Z5554,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2095,(R (R Z6510 u25 25) u89 89),Z2095,Z2095⟩,⟨(R u49 Z2907 49),Z7413,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u75 Z544 75),Z4288,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1580 32),Z5764,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2279 112),Z6723,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,Z7601,Z3105,Z3105⟩⟩,⟨⟨Z764,Z5072,Z764,Z764⟩,⟨Z1818,Z5914,Z1818,Z1818⟩,⟨(R u48 Z2409 48),Z6961,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3318,(R (R Z7704 u25 25) u89 89),Z3318,Z3318⟩⟩,⟨⟨(R Z1116 u18 18),Z5393,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨(R Z1971 u118 118),(R (R (R Z6192 u25 25) u74 74) u89 89),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2678 u115 115),(R Z7116 u85 85),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3825,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z5608,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2159,Z6548,Z2159,Z2159⟩,⟨Z2985,(R (R Z7436 u25 25) u89 89),Z2985,Z2985⟩⟩,⟨⟨(R u9 Z619 9),Z4592,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1633 32),Z5787,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2315,(R Z6821 u85 85),Z2315,Z2315⟩,⟨Z3145,Z7632,Z3145,Z3145⟩⟩,⟨⟨(R u82 Z927 82),Z5164,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1848,Z6004,Z1848,Z1848⟩,⟨(R u48 Z2465 48),(R (R Z6989 u25 25) u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3375,(R (R Z7727 u25 25) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z1181,Z5417,Z1181,Z1181⟩,⟨Z1994,Z6314,Z1994,Z1994⟩,⟨(R (R Z2731 u85 85) u118 118),Z7139,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R Z167 u2 2),Z3670,(R Z167 u2 2),(R Z167 u2 2)⟩,⟨(R u32 Z1221 32),Z5478,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2029,Z6437,Z2029,Z2029⟩,⟨Z2821,(R (R (R (R Z7227 u25 25) u74 74) u85 85) u89 89),Z2821,Z2821⟩⟩,⟨⟨Z357,Z3864,Z357,Z357⟩,⟨Z1519,Z5713,Z1519,Z1519⟩,⟨Z2203,Z6620,Z2203,Z2203⟩,⟨(R Z3023 u51 51),(R (R (R Z7567 u25 25) u85 85) u89 89),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z669 u73 73),Z4775,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5832,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2346,Z6860,Z2346,Z2346⟩,⟨(R Z3210 u118 118),(R Z7665 u85 85),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z1009,Z5265,Z1009,Z1009⟩,⟨(R (R Z1896 u5 5) u33 33),Z6076,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2507 113),(R (R (R Z7042 u25 25) u74 74) u89 89),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,Z7768,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z247,Z3741,Z247,Z247⟩,⟨(R u82 Z1351 82),Z5508,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u112 Z2070 112),(R (R Z6494 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u54 Z2853 54),(R Z7254 u74 74),(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨Z405,Z3886,Z405,Z405⟩,⟨(R u96 Z1558 96),Z5746,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2236,Z6689,Z2236,Z2236⟩,⟨Z3073,(R (R Z7586 u25 25) u89 89),Z3073,Z3073⟩⟩,⟨⟨Z724,Z4916,Z724,Z724⟩,⟨Z1765,Z5862,Z1765,Z1765⟩,⟨(R u112 Z2385 112),(R (R (R Z6906 u25 25) u74 74) u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3260,(R (R Z7690 u25 25) u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u82 Z1031 82),Z5371,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u54 Z1930 54),Z6132,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7097,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3514⟩⟩,⟨⟨⟨Z293,Z3794,Z293,Z293⟩,⟨(R u32 Z1420 32),Z5563,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2104 u33 33),(R (R Z6524 u25 25) u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2949,Z7417,Z2949,Z2949⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4396,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1600 96),Z5770,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2286 112),(R (R Z6737 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3111,Z7606,Z3111,Z3111⟩⟩,⟨⟨Z777,Z5103,Z777,Z777⟩,⟨Z1822,Z5942,Z1822,Z1822⟩,⟨(R u112 Z2429 112),Z6967,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3328,(R (R Z7709 u25 25) u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1148,Z5400,Z1148,Z1148⟩,⟨(R Z1975 u118 118),(R Z6212 u74 74),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 (R u49 Z2686 49) 54),(R (R Z7121 u25 25) u89 89),(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩,Z3593⟩⟩,⟨⟨⟨Z330,Z3829,Z330,Z330⟩,⟨(R u96 Z1458 96),Z5630,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2167,Z6564,Z2167,Z2167⟩,⟨Z2991,(R (R Z7441 u25 25) u89 89),Z2991,Z2991⟩⟩,⟨⟨(R u9 Z625 9),Z4624,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1644 96),Z5794,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2328,(R Z6828 u85 85),Z2328,Z2328⟩,⟨(R Z3154 u121 121),(R (R (R Z7636 u25 25) u85 85) u89 89),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z5183,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1854,Z6020,Z1854,Z1854⟩,⟨(R u112 Z2473 112),Z6994,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3384,(R (R Z7731 u25 25) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z1193,Z5429,Z1193,Z1193⟩,⟨Z2004,Z6324,Z2004,Z2004⟩,⟨(R u54 Z2750 54),Z7154,(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨Z187,Z3697,Z187,Z187⟩,⟨(R u96 Z1236 96),Z5486,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2039 48),(R (R (R Z6450 u25 25) u85 85) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2828,(R (R (R Z7238 u25 25) u74 74) u89 89),Z2828,Z2828⟩⟩,⟨⟨Z377,Z3870,Z377,Z377⟩,⟨(R u32 Z1523 32),Z5721,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2223,Z6630,Z2223,Z2223⟩,⟨Z3044,(R Z7571 u85 85),Z3044,Z3044⟩⟩,⟨⟨Z678,Z4816,Z678,Z678⟩,⟨Z1723,Z5836,Z1723,Z1723⟩,⟨(R u48 Z2350 48),Z6865,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3225,(R Z7670 u85 85),Z3225,Z3225⟩⟩,⟨⟨(R Z1015 u18 18),Z5281,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1901,Z6092,Z1901,Z1901⟩,⟨(R u113 Z2550 113),(R Z7046 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,Z7779,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z267,Z3760,Z267,Z267⟩,⟨Z1378,Z5534,Z1378,Z1378⟩,⟨(R u112 Z2076 112),(R (R Z6501 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2876,(R Z7268 u74 74),Z2876,Z2876⟩⟩,⟨⟨(R u9 Z460 9),Z4032,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1570,Z5750,Z1570,Z1570⟩,⟨(R u48 Z2255 48),Z6704,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3078,Z7590,Z3078,Z3078⟩⟩,⟨⟨(R Z745 u11 11),Z5007,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5866,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2389 112),(R Z6914 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7695 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5375,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u54 Z1936 54),Z6148,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2669,Z7101,Z2669,Z2669⟩,Z3521⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3810,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1431 32),Z5576,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6533,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2958,(R Z7424 u85 85),Z2958,Z2958⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4516,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1605 96),Z5776,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2303,(R (R Z6782 u25 25) u89 89),Z2303,Z2303⟩,⟨Z3118,Z7614,Z3118,Z3118⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5143,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,Z5956,Z1834,Z1834⟩,⟨(R u112 Z2433 112),(R Z6975 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3337,(R (R Z7714 u25 25) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z1158,Z5408,Z1158,Z1158⟩,⟨Z1980,Z6298,Z1980,Z1980⟩,⟨(R u49 Z2693 49),(R (R Z7126 u25 25) u89 89),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3613⟩⟩,⟨⟨⟨Z340,Z3842,Z340,Z340⟩,⟨Z1481,Z5648,Z1481,Z1481⟩,⟨Z2179,Z6576,Z2179,Z2179⟩,⟨(R Z2996 u121 121),Z7446,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z634,Z4648,Z634,Z634⟩,⟨(R u96 Z1648 96),Z5807,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2333,(R (R Z6832 u25 25) u89 89),Z2333,Z2333⟩,⟨(R u54 Z3163 54),(R (R (R Z7641 u25 25) u85 85) u89 89),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5187,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1859,(R Z6036 u74 74),Z1859,Z1859⟩,⟨(R u112 Z2477 112),Z7002,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3393,Z7737,Z3393,Z3393⟩⟩,⟨⟨(R Z1197 u85 85),Z5459,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2014,Z6348,Z2014,Z2014⟩,⟨(R u54 (R Z2757 u50 50) 54),(R (R (R Z7191 u25 25) u74 74) u89 89),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3658,Z141,Z141⟩,⟨(R u32 Z1206 32),Z5470,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2021,Z6412,Z2021,Z2021⟩,⟨Z2796,(R (R (R Z7216 u25 25) u74 74) u89 89),Z2796,Z2796⟩⟩,⟨⟨(R Z348 u67 67),Z3855,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1508,Z5681,Z1508,Z1508⟩,⟨(R Z2187 u74 74),Z6588,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3006,Z7455,Z3006,Z3006⟩⟩,⟨⟨Z658,Z4720,Z658,Z658⟩,⟨(R u96 Z1653 96),Z5814,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2339,(R (R Z6838 u25 25) u89 89),Z2339,Z2339⟩,⟨(R u54 Z3176 54),(R Z7649 u85 85),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5213,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1868,(R (R Z6058 u25 25) u89 89),Z1868,Z1868⟩,⟨(R u112 Z2482 112),Z7018,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3432,Z7751,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1245 96),Z5499,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2048 48),(R Z6468 u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2836 u115 115),(R (R (R Z7244 u25 25) u74 74) u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z383,Z3877,Z383,Z383⟩,⟨(R u32 Z1535 32),Z5731,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u75 Z2228 75),Z6644,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3052,(R (R Z7578 u25 25) u89 89),Z3052,Z3052⟩⟩,⟨⟨Z705,Z4860,Z705,Z705⟩,⟨Z1749,Z5849,Z1749,Z1749⟩,⟨(R u48 Z2362 48),Z6891,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3234,(R Z7682 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z1022,Z5305,Z1022,Z1022⟩,⟨Z1918,Z6111,Z1918,Z1918⟩,⟨(R u113 (R u82 Z2558 82) 113),(R (R Z7071 u25 25) u89 89),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,⟨Z3498,Z7830,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z277,Z3765,Z277,Z277⟩,⟨(R u75 Z1396 75),Z5547,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2089,(R (R Z6506 u25 25) u89 89),Z2089,Z2089⟩,⟨(R u49 Z2898 49),(R Z7280 u74 74),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z471,Z4220,Z471,Z471⟩,⟨(R u32 Z1576 32),Z5758,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),(R Z6719 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3101,Z7597,Z3101,Z3101⟩⟩,⟨⟨(R u75 Z761 75),Z5062,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5871,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u48 Z2405 48),Z6940,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7701 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1103,Z5386,Z1103,Z1103⟩,⟨Z1957,(R Z6184 u74 74),Z1957,Z1957⟩,⟨(R Z2675 u115 115),(R Z7110 u85 85),(R Z2675 u115 115),(R Z2675 u115 115)⟩,Z3540⟩⟩,⟨⟨⟨Z310,Z3821,Z310,Z310⟩,⟨(R u96 Z1445 96),Z5585,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2146,Z6542,Z2146,Z2146⟩,⟨(R Z2970 u50 50),(R Z7433 u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R u75 Z600 75),Z4572,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1628 32),Z5784,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2312,Z6811,Z2312,Z2312⟩,⟨Z3131,Z7629,Z3131,Z3131⟩⟩,⟨⟨(R u82 Z920 82),Z5154,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1845,Z5992,Z1845,Z1845⟩,⟨(R u48 Z2457 48),(R (R Z6985 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3359,(R (R Z7720 u25 25) u89 89),Z3359,Z3359⟩⟩,⟨⟨Z1167,Z5414,Z1167,Z1167⟩,⟨Z1991,Z6309,Z1991,Z1991⟩,⟨(R u113 Z2718 113),Z7133,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨Z161,Z3665,Z161,Z161⟩,⟨(R u32 Z1215 32),Z5475,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2026,Z6428,Z2026,Z2026⟩,⟨(R Z2809 u51 51),(R Z7221 u74 74),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,⟨(R Z1516 u85 85),Z5707,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2197,Z6604,Z2197,Z2197⟩,⟨Z3018,Z7470,Z3018,Z3018⟩⟩,⟨⟨(R Z665 u73 73),Z4765,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1657 96),Z5824,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2343,Z6853,Z2343,Z2343⟩,⟨(R Z3205 u118 118),(R Z7661 u85 85),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z989,Z5260,Z989,Z989⟩,⟨Z1873,Z6068,Z1873,Z1873⟩,⟨(R u112 Z2487 112),Z7034,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3437,Z7758,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3733,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1329 u18 18) u25 25),Z5504,(R (R Z1329 u18 18) u25 25),(R (R Z1329 u18 18) u25 25)⟩,⟨(R u112 Z2064 112),(R Z6488 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u54 Z2841 54),(R Z7248 u74 74),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z400,Z3881,Z400,Z400⟩,⟨(R u96 Z1549 96),Z5743,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u75 Z2233 75),Z6664,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3061,(R (R Z7582 u25 25) u89 89),Z3061,Z3061⟩⟩,⟨⟨(R Z720 u74 74),Z4900,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1761 u66 66),Z5857,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2376 112),Z6897,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3251,(R Z7687 u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u82 Z1028 82),Z5309,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1923,(R Z6124 u85 85),Z1923,Z1923⟩,⟨Z2647,Z7078,Z2647,Z2647⟩,Z3506⟩⟩,⟨⟨⟨Z287,Z3773,Z287,Z287⟩,⟨(R Z1408 u89 89),Z5555,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u9 Z2096 9),(R (R Z6512 u25 25) u89 89),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u49 Z2910 49),Z7414,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u75 Z545 75),Z4336,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1581 32),Z5765,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2280 112),Z6724,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3106,Z7602,Z3106,Z3106⟩⟩,⟨⟨(R u75 Z767 75),Z5091,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨Z1819,Z5922,Z1819,Z1819⟩,⟨(R u48 Z2410 48),Z6962,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3320,(R (R Z7705 u25 25) u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u82 Z1133 82),Z5394,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1972,(R Z6196 u74 74),Z1972,Z1972⟩,⟨(R Z2679 u115 115),(R (R Z7118 u25 25) u89 89),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3586⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3826,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1452 96),Z5621,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2162,Z6554,Z2162,Z2162⟩,⟨Z2986,(R (R Z7437 u25 25) u89 89),Z2986,Z2986⟩⟩,⟨⟨Z621,Z4596,Z621,Z621⟩,⟨(R u32 Z1636 32),Z5788,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2318,(R Z6823 u85 85),Z2318,Z2318⟩,⟨Z3151,(R (R (R Z7633 u25 25) u85 85) u89 89),Z3151,Z3151⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z5167,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1850,Z6008,Z1850,Z1850⟩,⟨(R u48 Z2467 48),(R (R Z6990 u25 25) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3378,(R (R Z7728 u25 25) u89 89),Z3378,Z3378⟩⟩,⟨⟨Z1184,Z5422,Z1184,Z1184⟩,⟨Z1995,Z6316,Z1995,Z1995⟩,⟨(R u54 Z2737 54),Z7141,(R u54 Z2737 54),(R u54 Z2737 54)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨Z184,Z3672,Z184,Z184⟩,⟨(R u96 Z1229 96),Z5479,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2030,Z6440,Z2030,Z2030⟩,⟨Z2822,(R (R Z7228 u74 74) u85 85),Z2822,Z2822⟩⟩,⟨⟨Z359,Z3866,Z359,Z359⟩,⟨(R u32 Z1520 32),Z5715,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2217,Z6624,Z2217,Z2217⟩,⟨(R Z3025 u51 51),(R Z7568 u85 85),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨(R Z670 u73 73),Z4779,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5833,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2347,Z6861,Z2347,Z2347⟩,⟨Z3211,(R Z7666 u85 85),Z3211,Z3211⟩⟩,⟨⟨(R Z1010 u18 18),Z5266,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6080,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2509 113),(R Z7043 u74 74),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,Z7775,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z261,Z3756,Z261,Z261⟩,⟨(R (R Z1356 u74 74) u89 89),Z5513,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2071 112),(R (R Z6496 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,(R Z7255 u74 74),Z2865,Z2865⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4012,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1559 96),Z5747,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2242,Z6692,Z2242,Z2242⟩,⟨Z3074,(R (R Z7587 u25 25) u89 89),Z3074,Z3074⟩⟩,⟨⟨Z738,Z4926,Z738,Z738⟩,⟨Z1770,Z5863,Z1770,Z1770⟩,⟨(R u112 Z2386 112),(R Z6910 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3261,(R (R Z7691 u25 25) u89 89),Z3261,Z3261⟩⟩,⟨⟨Z1040,Z5372,Z1040,Z1040⟩,⟨Z1931,Z6136,Z1931,Z1931⟩,⟨(R (R Z2651 u50 50) u51 51),Z7098,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3515⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3795,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1425 32),Z5564,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2110,(R (R Z6526 u25 25) u89 89),Z2110,Z2110⟩,⟨Z2950,Z7419,Z2950,Z2950⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4404,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1601 96),Z5771,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2287 112),Z6741,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3112,Z7608,Z3112,Z3112⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5104,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1824,Z5946,Z1824,Z1824⟩,⟨(R u112 Z2430 112),Z6968,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3331,(R (R Z7710 u25 25) u89 89),Z3331,Z3331⟩⟩,⟨⟨Z1149,Z5401,Z1149,Z1149⟩,⟨(R Z1976 u118 118),(R Z6220 u74 74),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 (R u49 Z2687 49) 54),(R (R Z7122 u25 25) u89 89),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3594⟩⟩,⟨⟨⟨Z334,Z3830,Z334,Z334⟩,⟨Z1466,Z5643,Z1466,Z1466⟩,⟨Z2168,Z6568,Z2168,Z2168⟩,⟨(R Z2993 u121 121),(R (R Z7442 u25 25) u89 89),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z628,Z4628,Z628,Z628⟩,⟨(R u96 Z1645 96),Z5798,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2329,(R (R Z6829 u25 25) u89 89),Z2329,Z2329⟩,⟨(R Z3156 u121 121),(R (R (R Z7637 u25 25) u85 85) u89 89),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z5184,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1856,Z6024,Z1856,Z1856⟩,⟨(R u112 Z2474 112),Z6995,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3385,(R (R Z7732 u25 25) u89 89),Z3385,Z3385⟩⟩,⟨⟨Z1194,Z5430,Z1194,Z1194⟩,⟨Z2007,Z6328,Z2007,Z2007⟩,⟨(R u54 Z2754 54),Z7155,(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3701,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1238 96),Z5487,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2041 48),(R (R (R Z6452 u25 25) u85 85) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2829,(R (R (R Z7239 u25 25) u74 74) u89 89),Z2829,Z2829⟩⟩,⟨⟨Z378,Z3873,Z378,Z378⟩,⟨(R u32 Z1531 32),Z5722,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2224 75),Z6632,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7572 u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z679,Z4818,Z679,Z679⟩,⟨(R (R Z1733 u33 33) u50 50),Z5837,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2351 48),Z6866,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3226,(R Z7671 u85 85),Z3226,Z3226⟩⟩,⟨⟨(R u82 Z1016 82),Z5283,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1905,Z6096,Z1905,Z1905⟩,⟨(R u113 Z2551 113),(R Z7047 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,Z7806,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3761,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R (R Z1383 u11 11) u25 25),Z5537,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2083,(R (R Z6502 u25 25) u89 89),Z2083,Z2083⟩,⟨(R Z2888 u118 118),(R Z7272 u74 74),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨(R u9 Z463 9),Z4092,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨Z1572,Z5751,Z1572,Z1572⟩,⟨(R u48 Z2259 48),Z6708,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3080,Z7591,Z3080,Z3080⟩⟩,⟨⟨(R Z746 u11 11),Z5028,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5867,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2399,Z6933,Z2399,Z2399⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7696 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5376,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u54 Z1943 54),Z6156,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2670,Z7103,Z2670,Z2670⟩,Z3524⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3813,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1432 32),Z5579,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6535,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2959,(R Z7428 u85 85),Z2959,Z2959⟩⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨(R u96 Z1606 96),Z5779,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2305,Z6783,Z2305,Z2305⟩,⟨Z3121,Z7615,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5144,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1838,(R Z5964 u74 74),Z1838,Z1838⟩,⟨(R u112 Z2434 112),(R Z6980 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3339,(R (R Z7715 u25 25) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z1160,Z5409,Z1160,Z1160⟩,⟨Z1981,Z6300,Z1981,Z1981⟩,⟨(R u49 Z2694 49),(R (R Z7127 u25 25) u89 89),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3614⟩⟩,⟨⟨⟨Z341,Z3847,Z341,Z341⟩,⟨Z1482,Z5649,Z1482,Z1482⟩,⟨Z2183,Z6577,Z2183,Z2183⟩,⟨(R Z2997 u121 121),Z7447,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u9 Z637 9),Z4656,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1649 96),Z5809,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2334,(R (R Z6833 u25 25) u89 89),Z2334,Z2334⟩,⟨Z3165,(R (R (R Z7642 u25 25) u85 85) u89 89),Z3165,Z3165⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5188,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1860,Z6042,Z1860,Z1860⟩,⟨(R u112 Z2478 112),Z7003,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3394,Z7738,Z3394,Z3394⟩⟩,⟨⟨(R Z1198 u85 85),Z5460,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2015,(R Z6402 u85 85),Z2015,Z2015⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7196 u74 74),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3660,Z158,Z158⟩,⟨(R u32 Z1209 32),Z5471,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2022,Z6416,Z2022,Z2022⟩,⟨Z2797,(R Z7217 u74 74),Z2797,Z2797⟩⟩,⟨⟨(R Z349 u67 67),Z3858,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5684,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R Z2188 u74 74),Z6592,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3009,Z7457,Z3009,Z3009⟩⟩,⟨⟨Z659,Z4732,Z659,Z659⟩,⟨(R u96 Z1654 96),Z5815,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2340,Z6839,Z2340,Z2340⟩,⟨Z3181,(R Z7652 u85 85),Z3181,Z3181⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5221,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1869,(R (R Z6060 u25 25) u89 89),Z1869,Z1869⟩,⟨(R u112 Z2483 112),Z7019,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3433,Z7752,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3712,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1247 96),Z5501,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2050 48),(R Z6472 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2838 u115 115),(R (R (R Z7245 u25 25) u74 74) u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z385,Z3878,Z385,Z385⟩,⟨(R u96 Z1546 96),Z5733,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2229,Z6648,Z2229,Z2229⟩,⟨Z3054,(R (R Z7579 u25 25) u89 89),Z3054,Z3054⟩⟩,⟨⟨Z706,Z4865,Z706,Z706⟩,⟨Z1750,Z5850,Z1750,Z1750⟩,⟨(R u48 Z2363 48),Z6892,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3235,(R Z7683 u85 85),Z3235,Z3235⟩⟩,⟨⟨Z1023,Z5306,Z1023,Z1023⟩,⟨Z1919,Z6112,Z1919,Z1919⟩,⟨Z2628,Z7072,Z2628,Z2628⟩,Z3500⟩⟩,⟨⟨⟨Z281,Z3767,Z281,Z281⟩,⟨(R u75 Z1403 75),Z5550,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u9 Z2090 9),(R (R Z6508 u25 25) u89 89),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u49 Z2901 49),(R Z7287 u74 74),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z472,Z4224,Z472,Z472⟩,⟨(R u32 Z1577 32),Z5759,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),(R (R Z6720 u25 25) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3103,Z7598,Z3103,Z3103⟩⟩,⟨⟨(R u75 Z762 75),Z5068,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1815 u67 67) u115 115),Z5872,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u48 Z2407 48),Z6942,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7702 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u54 Z1104 54),Z5388,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z1963,(R (R Z6188 u74 74) u85 85),Z1963,Z1963⟩,⟨(R Z2676 u115 115),(R Z7112 u85 85),(R Z2676 u115 115),(R Z2676 u115 115)⟩,Z3564⟩⟩,⟨⟨⟨Z320,Z3823,Z320,Z320⟩,⟨(R u96 Z1446 96),Z5586,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2153,Z6543,Z2153,Z2153⟩,⟨(R Z2971 u50 50),(R (R Z7434 u25 25) u89 89),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R Z617 u74 74),Z4576,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1629 32),Z5785,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2313,(R (R (R Z6818 u25 25) u85 85) u89 89),Z2313,Z2313⟩,⟨Z3133,Z7630,Z3133,Z3133⟩⟩,⟨⟨(R u82 Z922 82),Z5161,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1846,Z5996,Z1846,Z1846⟩,⟨(R u48 Z2460 48),(R (R Z6986 u25 25) u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3372,(R (R Z7721 u25 25) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z1173,Z5415,Z1173,Z1173⟩,⟨Z1992,Z6311,Z1992,Z1992⟩,⟨(R u113 Z2719 113),Z7134,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3666,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z5476,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2027,Z6434,Z2027,Z2027⟩,⟨(R Z2810 u51 51),(R Z7224 u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z354,Z3862,Z354,Z354⟩,⟨(R (R Z1517 u85 85) u89 89),Z5708,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2200,Z6608,Z2200,Z2200⟩,⟨(R Z3020 u51 51),Z7471,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z666 u73 73),Z4773,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1658 96),Z5825,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2344,Z6856,Z2344,Z2344⟩,⟨(R Z3206 u118 118),(R Z7663 u85 85),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z997,Z5263,Z997,Z997⟩,⟨(R Z1892 u33 33),Z6072,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2499 49),(R Z7038 u74 74),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3439,Z7766,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3738,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1333 u18 18),Z5505,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨(R u112 Z2065 112),(R Z6492 u85 85),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u54 Z2843 54),(R Z7250 u74 74),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z403,Z3882,Z403,Z403⟩,⟨(R u96 Z1556 96),Z5744,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u75 Z2234 75),Z6668,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3066,(R (R Z7584 u25 25) u89 89),Z3066,Z3066⟩⟩,⟨⟨Z721,Z4903,Z721,Z721⟩,⟨(R Z1762 u66 66),Z5859,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2377 112),(R Z6902 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3252,(R (R Z7688 u25 25) u89 89),Z3252,Z3252⟩⟩,⟨⟨(R u82 Z1029 82),Z5312,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1924,(R (R Z6126 u25 25) u89 89),Z1924,Z1924⟩,⟨Z2648,Z7079,Z2648,Z2648⟩,Z3510⟩⟩,⟨⟨⟨Z288,Z3774,Z288,Z288⟩,⟨(R u32 Z1418 32),Z5557,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u9 Z2099 9),(R (R Z6517 u25 25) u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2946,Z7415,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z548 75),Z4344,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1582 32),Z5767,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2281 112),Z6725,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3108,Z7603,Z3108,Z3108⟩⟩,⟨⟨(R u75 Z769 75),Z5093,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1820,Z5930,Z1820,Z1820⟩,⟨(R u48 Z2411 48),Z6964,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3322,(R (R Z7706 u25 25) u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u82 Z1138 82),Z5395,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z1973 u118 118),(R Z6200 u74 74),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2681,(R (R Z7119 u25 25) u89 89),Z2681,Z2681⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3827,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1456 96),Z5624,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2164,Z6556,Z2164,Z2164⟩,⟨Z2988,(R (R Z7438 u25 25) u89 89),Z2988,Z2988⟩⟩,⟨⟨Z622,Z4604,Z622,Z622⟩,⟨(R u32 Z1642 32),Z5792,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2326,(R Z6826 u85 85),Z2326,Z2326⟩,⟨(R Z3152 u121 121),(R (R (R Z7634 u25 25) u85 85) u89 89),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5178,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1851,Z6013,Z1851,Z1851⟩,⟨(R u48 Z2471 48),(R (R Z6991 u25 25) u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3380,(R (R Z7729 u25 25) u89 89),Z3380,Z3380⟩⟩,⟨⟨Z1191,Z5423,Z1191,Z1191⟩,⟨Z1996,Z6320,Z1996,Z1996⟩,⟨(R u54 Z2748 54),Z7146,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨Z185,Z3684,Z185,Z185⟩,⟨(R u96 Z1232 96),Z5480,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2035 48),Z6444,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2823,(R (R Z7231 u74 74) u85 85),Z2823,Z2823⟩⟩,⟨⟨Z365,Z3868,Z365,Z365⟩,⟨(R u32 Z1521 32),Z5716,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2218,Z6628,Z2218,Z2218⟩,⟨Z3031,(R Z7569 u85 85),Z3031,Z3031⟩⟩,⟨⟨Z676,Z4804,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5834,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2348,Z6862,Z2348,Z2348⟩,⟨Z3222,(R Z7667 u85 85),Z3222,Z3222⟩⟩,⟨⟨(R Z1012 u18 18),Z5267,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1899,Z6085,Z1899,Z1899⟩,⟨(R u113 Z2516 113),(R Z7044 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,Z7776,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z262,Z3758,Z262,Z262⟩,⟨Z1360,Z5526,Z1360,Z1360⟩,⟨(R u112 Z2073 112),(R (R Z6498 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2872,(R Z7261 u74 74),Z2872,Z2872⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4016,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1560 96),Z5748,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2248 48),Z6696,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3075,Z7588,Z3075,Z3075⟩⟩,⟨⟨Z739,Z4932,Z739,Z739⟩,⟨(R (R Z1786 u33 33) u51 51),Z5864,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2387 112),(R Z6911 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3262,(R (R Z7693 u25 25) u89 89),Z3262,Z3262⟩⟩,⟨⟨Z1044,Z5373,Z1044,Z1044⟩,⟨(R u54 Z1932 54),Z6141,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7099,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3517⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3799,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1426 32),Z5565,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2130 u121 121),(R (R Z6528 u25 25) u89 89),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2952,Z7422,Z2952,Z2952⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4484,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1603 96),Z5772,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2295,(R (R (R Z6753 u25 25) u74 74) u89 89),Z2295,Z2295⟩,⟨Z3115,Z7611,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5107,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1826,Z5950,Z1826,Z1826⟩,⟨(R u112 Z2431 112),Z6969,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3333,(R (R Z7711 u25 25) u89 89),Z3333,Z3333⟩⟩,⟨⟨Z1151,Z5404,Z1151,Z1151⟩,⟨Z1977,(R Z6224 u74 74),Z1977,Z1977⟩,⟨(R u54 (R u49 Z2688 49) 54),(R (R Z7124 u25 25) u89 89),(R u54 (R u49 Z2688 49) 54),(R u54 (R u49 Z2688 49) 54)⟩,Z3595⟩⟩,⟨⟨⟨Z335,Z3831,Z335,Z335⟩,⟨Z1474,Z5645,Z1474,Z1474⟩,⟨Z2170,Z6572,Z2170,Z2170⟩,⟨(R Z2994 u121 121),(R (R Z7443 u25 25) u89 89),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u9 Z630 9),Z4632,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1646 96),Z5803,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2331,(R (R Z6830 u25 25) u89 89),Z2331,Z2331⟩,⟨(R Z3157 u121 121),(R (R (R Z7639 u25 25) u85 85) u89 89),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z936,Z5185,Z936,Z936⟩,⟨Z1857,Z6029,Z1857,Z1857⟩,⟨(R u112 Z2475 112),Z6997,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3388,Z7734,Z3388,Z3388⟩⟩,⟨⟨(R Z1195 u85 85),Z5453,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2009,Z6334,Z2009,Z2009⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z7189 u74 74),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3703,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1241 96),Z5494,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2044 48),(R Z6456 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2833,(R (R (R Z7240 u25 25) u74 74) u89 89),Z2833,Z2833⟩⟩,⟨⟨Z379,Z3874,Z379,Z379⟩,⟨(R u32 Z1532 32),Z5723,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u75 Z2225 75),Z6638,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7574 u85 85),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z694,Z4849,Z694,Z694⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5845,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2359 48),(R Z6884 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3228,(R Z7674 u85 85),Z3228,Z3228⟩⟩,⟨⟨(R u82 Z1017 82),Z5287,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1906,Z6100,Z1906,Z1906⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z7049 u74 74),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,⟨Z3464,Z7812,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3762,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R Z1385 u11 11),Z5538,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2084,(R (R Z6503 u25 25) u89 89),Z2084,Z2084⟩,⟨(R Z2890 u118 118),(R Z7274 u74 74),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u9 Z465 9),Z4096,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1573 32),Z5753,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2260 48),Z6712,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3086,Z7593,Z3086,Z3086⟩⟩,⟨⟨(R Z747 u11 11),Z5034,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5868,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2402 48),(R (R Z6935 u25 25) u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7697 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5377,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1946,Z6160,Z1946,Z1946⟩,⟨Z2672,Z7104,Z2672,Z2672⟩,Z3525⟩⟩,⟨⟨⟨Z300,Z3816,Z300,Z300⟩,⟨Z1437,Z5581,Z1437,Z1437⟩,⟨Z2136,Z6536,Z2136,Z2136⟩,⟨Z2962,(R Z7430 u85 85),Z2962,Z2962⟩⟩,⟨⟨(R Z588 u11 11),Z4536,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1607 96),Z5781,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2306,Z6784,Z2306,Z2306⟩,⟨Z3124,Z7617,Z3124,Z3124⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5145,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1840,Z5969,Z1840,Z1840⟩,⟨(R u112 Z2435 112),(R (R Z6982 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3341,(R (R Z7716 u25 25) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z1161,Z5410,Z1161,Z1161⟩,⟨Z1988,(R Z6304 u85 85),Z1988,Z1988⟩,⟨(R u49 Z2698 49),Z7128,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3615⟩⟩,⟨⟨⟨Z342,Z3850,Z342,Z342⟩,⟨Z1486,Z5652,Z1486,Z1486⟩,⟨(R Z2184 u74 74),Z6579,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z2999,Z7449,Z2999,Z2999⟩⟩,⟨⟨Z647,Z4664,Z647,Z647⟩,⟨(R u96 Z1650 96),Z5811,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2335,(R (R Z6835 u25 25) u89 89),Z2335,Z2335⟩,⟨(R u54 Z3166 54),(R Z7645 u85 85),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5189,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1865,Z6044,Z1865,Z1865⟩,⟨(R u112 Z2479 112),Z7005,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3395,Z7746,Z3395,Z3395⟩⟩,⟨⟨Z1199,Z5462,Z1199,Z1199⟩,⟨Z2018,(R Z6404 u85 85),Z2018,Z2018⟩,⟨Z2787,(R Z7198 u74 74),Z2787,Z2787⟩,Z3652⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33213 ok33213)
