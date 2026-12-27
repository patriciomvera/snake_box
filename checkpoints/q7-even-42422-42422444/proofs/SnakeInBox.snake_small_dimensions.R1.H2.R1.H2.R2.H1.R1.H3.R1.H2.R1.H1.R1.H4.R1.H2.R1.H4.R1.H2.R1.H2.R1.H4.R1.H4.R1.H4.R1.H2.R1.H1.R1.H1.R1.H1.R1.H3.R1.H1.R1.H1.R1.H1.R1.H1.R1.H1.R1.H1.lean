import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34168 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 734173610880778264) (lf 1044912086746726412) (lf 1138823)) (node (lf 129754989961356) (lf 819738703521300504) (lf 135247849472036) (lf 129754989961356)) (node (lf 130305886871693) (lf 8855355988668131672116) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443654356) (lf 84669777584154) (lf 16443654356) (lf 16443654356))) (node (node (lf 113809185431691) (lf 819749701120606252) (lf 82470754238484) (lf 113809185431691)) (node (lf 31339772698647) (lf 963856090620674076) (lf 137447141654566) (lf 31339772698647)) (node (lf 134704738771155) (lf 102262903865402) (lf 134704738771155) (lf 134704738771155)) (node (lf 114852675792886373586534460) (lf 141303753916466) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1253401) (lf 109962102554696) (lf 693636808805924886) (lf 1253401)) (node (lf 8389107757) (lf 819747499211669544) (lf 9076743949046417866822) (lf 8389107757)) (node (lf 138003407790235) (lf 119855224160346) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162411) (lf 882783596853706760) (lf 3162411) (lf 3162411))) (node (node (lf 105014032031887) (lf 79173159682064) (lf 909811792090529818) (lf 105014032031887)) (node (lf 118211393167559) (lf 981879285223211052) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742795) (lf 141296773971982) (lf 7315742795) (lf 7315742795)) (node (lf 3260771) (lf 127550328553480) (lf 3260771) (lf 3260771)))) (node (node (node (lf 565269) (lf 981874339165716504) (lf 693632411296284686) (lf 565269)) (node (lf 104465417232526) (lf 927825094175735832) (lf 1126010965704917028) (lf 104465417232526)) (node (lf 100948774286038799349235726) (lf 837769594705231926) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 135805928259798) (lf 141300398063652) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7600842263877932630150) (lf 927837191689322542) (lf 127550328438804) (lf 7600842263877932630150)) (node (lf 1107989974287310998) (lf 7527046288075924013086) (lf 1107993268392067114) (lf 1107989974287310998)) (node (lf 65427317907479) (lf 8043708269816829296716) (lf 65427317907479) (lf 65427317907479)) (node (lf 3187075) (lf 1157552660871446598) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 117658683949142) (lf 882787994900414486) (lf 50031738740763)) (node (lf 4228243487) (lf 7896134297435675148328) (lf 1126035154961088622) (lf 4228243487)) (node (lf 6376087631) (lf 141297310679048) (lf 6376087631) (lf 6376087631)) (node (lf 3359031) (lf 135247849226248) (lf 3359031) (lf 3359031))) (node (node (lf 3020234789) (lf 6862900447727854010392) (lf 1044919782924959770) (lf 3020234789)) (node (lf 57729796874311) (lf 819750798014988334) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 10804822036) (lf 68726792233005) (lf 68726792233005)) (node (lf 3482023) (lf 1126027458379579400) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10403045515) (lf 89620667662364) (lf 1044913185855160334) (lf 10403045515)) (node (lf 11879702673) (lf 7895918118056491204636) (lf 107756703268902) (lf 11879702673)) (node (lf 7583965257) (lf 8855419040162426601526) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955257345633878072) (lf 17247387686) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 96767761850508) (lf 98966986227764) (lf 137447141064724) (lf 96767761850508)) (node (lf 12416622745) (lf 837756400565698590) (lf 909834881834975282) (lf 12416622745)) (node (lf 1108003719927611542) (lf 963883578008715342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3408145) (lf 1098993765584617505) (lf 3408145) (lf 3408145))) (node (node (lf 120409073868939) (lf 711647914417700880) (lf 1098960780235456534) (lf 120409073868939)) (node (lf 1564849) (lf 7600842279266732589100) (lf 1564849) (lf 1564849)) (node (lf 1990887) (lf 141303753916424) (lf 1990887) (lf 1990887)) (node (lf 3342663) (lf 1125984577425457160) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241161) (lf 7527028270378879615000) (lf 1044919783328120858) (lf 57727112241161)) (node (lf 1663051) (lf 8855355985369596788782) (lf 1663051) (lf 1663051)) (node (lf 69826438094895) (lf 141302814277652) (lf 69826438094895) (lf 69826438094895)) (node (lf 3244411) (lf 9076473701182937939980) (lf 3244411) (lf 3244411)))) (node (node (node (lf 112710479126669) (lf 783718705078321192) (lf 7305793436785970806798) (lf 112710479126669)) (node (lf 64325524299827) (lf 819740902544556060) (lf 945864778902454310) (lf 64325524299827)) (node (lf 120410953375891) (lf 8855364999165921312826) (lf 120410953375891) (lf 120410953375891)) (node (lf 138004951548122) (lf 141300800765994) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 47832447049751) (lf 918836589504331834) (lf 137447141163028) (lf 47832447049751)) (node (lf 138001528610971) (lf 6420241649148895789096) (lf 1099005860212703282) (lf 138001528610971)) (node (lf 14564368537) (lf 116556689244244) (lf 14564368537) (lf 14564368537)) (node (lf 3473693) (lf 1157560360539963508) (lf 3473693) (lf 3473693))) (node (node (lf 103364831715482) (lf 819734305474789392) (lf 9224263832052555104278) (lf 103364831715482)) (node (lf 1663171) (lf 837764097147093036) (lf 1663171) (lf 1663171)) (node (lf 62129453998121) (lf 1157536164304470028) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293523) (lf 108856349081608) (lf 3293523) (lf 3293523))) (node (node (lf 1342130966965354539) (lf 7895990173451506008088) (lf 3355787300) (lf 1342130966965354539)) (node (lf 8634004080183119200394) (lf 963865985822670894) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140753663492272) (lf 1157552657650221078) (lf 140753663492272) (lf 140753663492272)) (node (lf 734170311808974864) (lf 1107962482066227212) (lf 734170311808974864) (lf 734170311808974864))))) (node (node (node (node (lf 1335435) (lf 878296495538143256) (lf 78072707710990) (lf 1335435)) (node (lf 61026184060971) (lf 837753102030815256) (lf 1044942872669356068) (lf 61026184060971)) (node (lf 129756131049612) (lf 8855392017465150701620) (lf 129756131049612) (lf 129756131049612)) (node (lf 16443408564) (lf 1157562553523453978) (lf 16443408564) (lf 16443408564))) (node (node (lf 96217938927759) (lf 927836092177694764) (lf 84664945688596) (lf 96217938927759)) (node (lf 30239992635415) (lf 1080949680529866780) (lf 107756703334442) (lf 30239992635415)) (node (lf 118761551708356) (lf 918844283468480584) (lf 118761551708356) (lf 118761551708356)) (node (lf 69826975227967) (lf 945863679390810145) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 84628054252200188107210772) (lf 112161125810252) (lf 82465922514966) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 8855274917277769089064) (lf 9076743951245441122378) (lf 12685107357)) (node (lf 137453651968154) (lf 8456732792) (lf 137453651968154) (lf 137453651968154)) (node (lf 3309867) (lf 84664140333064) (lf 3309867) (lf 3309867))) (node (node (lf 855771900802187414) (lf 6198808653873847435288) (lf 882790193923670042) (lf 855771900802187414)) (node (lf 118210990497927) (lf 94566456688684) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960491) (lf 1157533965415399438) (lf 7449960491) (lf 7449960491)) (node (lf 3211625) (lf 137447141163016) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355901063) (lf 89620399243288) (lf 78067876003854) (lf 13355901063)) (node (lf 3288719405) (lf 963853891194765336) (lf 1126015363751493668) (lf 3288719405)) (node (lf 13893189830) (lf 918834387998048310) (lf 13893189830) (lf 13893189830)) (node (lf 135805122822326) (lf 141300800765988) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 9346855575561) (lf 1080959579020197934) (lf 135247849357332) (lf 9346855575561)) (node (lf 3825655849) (lf 7379481342685233922078) (lf 1044946171204288554) (lf 3825655849)) (node (lf 119311441748119) (lf 954875279510765644) (lf 119311441748119) (lf 119311441748119)) (node (lf 3318163) (lf 1157560357452955718) (lf 3318163) (lf 3318163))) (node (node (lf 87421711769739) (lf 131952335093872) (lf 1044917583901671446) (lf 87421711769739)) (node (lf 12819325103) (lf 8855401018067335692328) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 17247289352) (lf 6376054815) (lf 6376054815)) (node (lf 3522875) (lf 82466727706632) (lf 3522875) (lf 3522875))) (node (node (lf 1324087980348211239) (lf 7822131139562495524888) (lf 882790193923768346) (lf 1324087980348211239)) (node (lf 57729796874249) (lf 8043618181331607306286) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429788191944845393964) (lf 10804871188) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3277173) (lf 639588116256112652) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1155085) (lf 783715955963707422) (lf 882783596853936142) (lf 1155085)) (node (lf 16174686381) (lf 6862963500321660567580) (lf 108856349179942) (lf 16174686381)) (node (lf 50033618231379) (lf 100063880609846) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 141300800765990) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 29139004497941) (lf 900819991971561526) (lf 7382319124) (lf 29139004497941)) (node (lf 33539064487979) (lf 918821193724297246) (lf 1098986069003108402) (lf 33539064487979)) (node (lf 8120901719) (lf 981897976786665550) (lf 8120901719) (lf 8120901719)) (node (lf 3522833) (lf 1157554862176436328) (lf 3522833) (lf 3522833))) (node (node (lf 8043618172539944263818) (lf 756683910691487760) (lf 945838390623223830) (lf 8043618172539944263818)) (node (lf 1548465) (lf 783720901618548780) (lf 1548465) (lf 1548465)) (node (lf 1925315) (lf 141296639574028) (lf 1925315) (lf 1925315)) (node (lf 3195211) (lf 107756703219720) (lf 3195211) (lf 3195211))) (node (node (lf 89464347826477860678582280) (lf 8043537104443686584344) (lf 2818883620) (lf 89464347826477860678582280)) (node (lf 1486246156383649867) (lf 7896134300734210031662) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1974385) (lf 134149076582420) (lf 1974385) (lf 1974385)) (node (lf 3416479) (lf 9224065668171392303116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 918820095555379338) (lf 837761900606865448) (lf 1044913186258354190) (lf 918820095555379338)) (node (lf 64324987297813) (lf 837755301054070812) (lf 945866977925742630) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 954865384040333370) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1130536563082215610) (lf 17247879210) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 87421443301511) (lf 981886984287633466) (lf 1107993268392067092) (lf 87421443301511)) (node (lf 1126004373065261210) (lf 7600842277067709333544) (lf 1126035154961088562) (lf 1126004373065261210)) (node (lf 52232909905995) (lf 981902374967394390) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440927) (lf 76968229961736) (lf 3440927) (lf 3440927))) (node (node (lf 17044242358287) (lf 7600959357463881646096) (lf 9002956946363166375958) (lf 17044242358287)) (node (lf 1459212463857270853) (lf 7896125292435443646508) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1621357445551554600) (lf 141296640311308) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359067) (lf 7382286344) (lf 3359067) (lf 3359067))) (node (node (lf 59926672416811) (lf 7379508360984463310872) (lf 7382319140) (lf 59926672416811)) (node (lf 59928820162635) (lf 981880384600621102) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443662547) (lf 1157560354231730198) (lf 16443662547) (lf 16443662547)) (node (lf 774708755769425936) (lf 76973196230668) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 106505) (lf 819744752580083736) (lf 675618012249899022) (lf 106505)) (node (lf 61026049810471) (lf 8043681219631762702360) (lf 945864778902454308) (lf 61026049810471)) (node (lf 61028331806795) (lf 98964503232564) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528440148023) (lf 17247289380) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113810124955787) (lf 94568939716652) (lf 1125984577425457172) (lf 113810124955787)) (node (lf 65425170161703) (lf 85770363699228) (lf 7382384682) (lf 65425170161703)) (node (lf 48934106587207) (lf 8855401035659521736776) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138711704186097745982) (lf 141300398407748) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 118757994471574) (lf 113260637438030) (lf 891795194289356822) (lf 118757994471574)) (node (lf 1564735) (lf 7600959370658021179432) (lf 9224480033421971603530) (lf 1564735)) (node (lf 8389369947) (lf 141303082745889) (lf 8389369947) (lf 8389369947)) (node (lf 3457327) (lf 3355607048) (lf 3457327) (lf 3457327))) (node (node (lf 270365) (lf 7600761203478323494936) (lf 84669777625114) (lf 270365)) (node (lf 8486466157489772093634) (lf 6863008546213539004462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 1157554856136638478) (lf 16846266603) (lf 16846266603)) (node (lf 3244399) (lf 1044943972181000200) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4899086345) (lf 810737553593761820) (lf 891790796242845710) (lf 4899086345)) (node (lf 3288703017) (lf 1080947481506611224) (lf 129749754937380) (lf 3288703017)) (node (lf 113813011087502) (lf 927841586850152502) (lf 113813011087502) (lf 113813011087502)) (node (lf 66528440393785) (lf 7382269985) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 82208726765350394861289480) (lf 819754099167117364) (lf 107756703236116) (lf 82208726765350394861289480)) (node (lf 8120639541) (lf 7896017198347805163550) (lf 1126015363751493674) (lf 8120639541)) (node (lf 135804116164807) (lf 981896877275037772) (lf 135804116164807) (lf 135804116164807)) (node (lf 3482023) (lf 1157554860163170378) (lf 3482023) (lf 3482023))) (node (node (lf 120407060603027) (lf 10939760760) (lf 1107967979624382486) (lf 120407060603027)) (node (lf 12819226783) (lf 1080956277599633448) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 141300398063624) (lf 778321) (lf 778321)) (node (lf 3440961) (lf 84664811470856) (lf 3440961) (lf 3440961))) (node (node (lf 161631833538599) (lf 711652312329994264) (lf 1107970178647736346) (lf 161631833538599)) (node (lf 119310502125765) (lf 837765196658720814) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307833036972) (lf 107756703195156) (lf 130307833036972) (lf 130307833036972)) (node (lf 3375481) (lf 76968364245004) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42334217707533) (lf 878304192522305566) (lf 1098956382188945422) (lf 42334217707533)) (node (lf 32439284441139) (lf 6862972507520915324956) (lf 134148203626534) (lf 32439284441139)) (node (lf 185823505596499) (lf 900822188109135930) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827243630683) (lf 17247879206) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 46732801155093) (lf 963870386754863158) (lf 108856349179924) (lf 46732801155093)) (node (lf 67624193450027) (lf 8855401012569777553438) (lf 108859033698354) (lf 67624193450027)) (node (lf 5973385241) (lf 1080977168723214414) (lf 5973385241) (lf 5973385241)) (node (lf 3408153) (lf 1157562558757945448) (lf 3408153) (lf 3408153))) (node (node (lf 15944730714125) (lf 6715398548333900709904) (lf 1107967979624480790) (lf 15944730714125)) (node (lf 1515681) (lf 8855247897879028072492) (lf 1515681) (lf 1515681)) (node (lf 1089999768120737954) (lf 76968230133772) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3342667) (lf 127550328438792) (lf 3342667) (lf 3342667))) (node (node (lf 15570763945) (lf 7379472332187444281368) (lf 111055640772644) (lf 15570763945)) (node (lf 129206509478091) (lf 927837189072076846) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856913489) (lf 1157509776696098838) (lf 62129856913489) (lf 62129856913489)) (node (lf 3539325) (lf 882782497342259212) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1171471) (lf 954855490918711336) (lf 1125977980356378638) (lf 1171471)) (node (lf 12617973941) (lf 8855355975473992138780) (lf 1108000964973576230) (lf 12617973941)) (node (lf 48933972369477) (lf 963872583295090746) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727732084797) (lf 141300398063666) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100615985488019) (lf 102265521160250) (lf 1098993765584617492) (lf 100615985488019)) (node (lf 4094124085) (lf 783718702192640040) (lf 9076689904751377694788) (lf 4094124085)) (node (lf 67626072694859) (lf 117656066654294) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178789) (lf 882782497342062600) (lf 3178789) (lf 3178789))) (node (node (lf 52228882882575) (lf 918813497277120528) (lf 1125982378402889750) (lf 52228882882575)) (node (lf 116561655931074) (lf 918828890305691692) (lf 116561655931074) (lf 116561655931074)) (node (lf 131957033582792) (lf 141296773791758) (lf 131957033582792) (lf 131957033582792)) (node (lf 3440993) (lf 3355787272) (lf 3440993) (lf 3440993))) (node (node (lf 59927477723179) (lf 7527091320773662916632) (lf 107756703334436) (lf 59927477723179)) (node (lf 59929625469003) (lf 1080959576537169966) (lf 59929625469003) (lf 59929625469003)) (node (lf 1126035163149394130) (lf 141297579278362) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 837759150552727568) (lf 909804095509184524) (lf 837759150552727568) (lf 837759150552727568))))) (node (node (node (node (lf 172045) (lf 900827138058944536) (lf 9076473702282449567758) (lf 172045)) (node (lf 91277957943850287122169870) (lf 900803496814116888) (lf 1098987168514752548) (lf 91277957943850287122169870)) (node (lf 61029271330891) (lf 8043618185729653817398) (lf 61029271330891) (lf 61029271330891)) (node (lf 1684412239320891446) (lf 17247387684) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 113811198697607) (lf 819750800632234030) (lf 107756703219732) (lf 113811198697607)) (node (lf 104465954168982) (lf 7379454321087469649950) (lf 945863679390810154) (lf 104465954168982)) (node (lf 65427317907539) (lf 1080973870188331080) (lf 65427317907539) (lf 65427317907539)) (node (lf 1056893) (lf 1157560357318737988) (lf 1056893) (lf 1056893))) (node (node (lf 1269787) (lf 116559172321364) (lf 1107967979624366102) (lf 1269787)) (node (lf 8523341883) (lf 900812292504485928) (lf 1108013059601711208) (lf 8523341883)) (node (lf 8389369933) (lf 141296639508488) (lf 8389369933) (lf 8389369933)) (node (lf 3326259) (lf 115454224007176) (lf 3326259) (lf 3326259))) (node (node (lf 1319069) (lf 6346391613663047041048) (lf 882790193923702810) (lf 1319069)) (node (lf 8486466157489704943750) (lf 7896026214343152943150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 1157560353694859278) (lf 1941613) (lf 1941613)) (node (lf 3375473) (lf 1062977062656868360) (lf 3375473) (lf 3375473)))) (node (node (node (lf 40134926082057) (lf 918823944650850332) (lf 78068681326606) (lf 40134926082057)) (node (lf 7583703081) (lf 83571340410904) (lf 135247849963556) (lf 7583703081)) (node (lf 5436465169) (lf 8855401025763917086774) (lf 5436465169) (lf 5436465169)) (node (lf 66528306077753) (lf 137449758998564) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 97316511015053) (lf 927840490224205876) (lf 127550328455188) (lf 97316511015053)) (node (lf 12416639157) (lf 819742001653530654) (lf 137447141654570) (lf 12416639157)) (node (lf 1108004270019068102) (lf 112158508515404) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3211535) (lf 1157562556744679498) (lf 3211535) (lf 3211535))) (node (node (lf 102815008776339) (lf 13087260796) (lf 891795194289405974) (lf 102815008776339)) (node (lf 499761) (lf 92367433433128) (lf 499761) (lf 499761)) (node (lf 2105561) (lf 141302814277640) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 882790193923571720) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 6641584554839210524696) (lf 9076689881661633511450) (lf 57727112241189)) (node (lf 118760746303684) (lf 900815591039369262) (lf 118760746303684) (lf 118760746303684)) (node (lf 69826572574799) (lf 111061479538708) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473785) (lf 76973196083212) (lf 3473785) (lf 3473785)))) (node (node (node (lf 95118293049483) (lf 963859941058854942) (lf 1044913185855258638) (lf 95118293049483)) (node (lf 168229171806259) (lf 7822230220953321111580) (lf 107759522054182) (lf 168229171806259)) (node (lf 133605361361107) (lf 918836586618650682) (lf 133605361361107) (lf 133605361361107)) (node (lf 13946297033705294348346) (lf 10804936746) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1237015) (lf 100066497888310) (lf 129749620244500) (lf 1237015)) (node (lf 67623924883483) (lf 1080950780041494558) (lf 111058056986674) (lf 67623924883483)) (node (lf 14564384981) (lf 981901275455766612) (lf 14564384981) (lf 14564384981)) (node (lf 3293467) (lf 1157562559026380908) (lf 3293467) (lf 3293467))) (node (node (lf 85837127663781805736280084) (lf 783705508455759888) (lf 9002893895968383074326) (lf 85837127663781805736280084)) (node (lf 2105505) (lf 7527109346167288709164) (lf 2105505) (lf 2105505)) (node (lf 135255501365446) (lf 141296639754252) (lf 135255501365446) (lf 135255501365446)) (node (lf 3359055) (lf 135247849357320) (lf 3359055) (lf 3359055))) (node (node (lf 58827026571307) (lf 6715398552731947221016) (lf 7382286372) (lf 58827026571307)) (node (lf 129206375243915) (lf 954858786567913518) (lf 129206375243915) (lf 129206375243915)) (node (lf 111225898279995991998988336) (lf 1157532866440626198) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3441023) (lf 1044912086343516172) (lf 3441023) (lf 3441023)))) (node (node (node (lf 43433863667727) (lf 92369916493864) (lf 82466727706644) (lf 43433863667727)) (node (lf 16376103093) (lf 927827293601644572) (lf 129749754937382) (lf 16376103093)) (node (lf 64327135043605) (lf 981886981804605498) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 141302814277682) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7895918115861830975622) (lf 963880282359513160) (lf 1108019656671526932) (lf 7895918115861830975622)) (node (lf 4094074925) (lf 7379517376979811090472) (lf 1107993268392411204) (lf 4094074925)) (node (lf 104576584825608357357895706) (lf 1080983765658763354) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260711) (lf 78066667864072) (lf 3260711) (lf 3260711))) (node (node (lf 86441664369572614550798350) (lf 981863891926204432) (lf 84665214205978) (lf 86441664369572614550798350)) (node (lf 1468220762757857351) (lf 954857687458938924) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 131957033337000) (lf 88520215789582) (lf 131957033337000) (lf 131957033337000)) (node (lf 3539297) (lf 135247849406472) (lf 3539297) (lf 3539297))) (node (node (lf 103365905588364) (lf 8043600154838469885976) (lf 127550328553508) (lf 103365905588364)) (node (lf 100344237589254090412032012) (lf 7896026217641687826484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528305913909) (lf 1157536165243994138) (lf 66528305913909) (lf 66528305913909)) (node (lf 963859940119330832) (lf 1107962482066341900) (lf 963859940119330832) (lf 963859940119330832)))))) (node (node (node (node (node (lf 1204359) (lf 756694357796782104) (lf 1062926485256241164) (lf 1204359)) (node (lf 1062952877965025420) (lf 7379535382582227583000) (lf 137447141163044) (lf 1062952877965025420)) (node (lf 130305886822541) (lf 918833288352202804) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443654324) (lf 141297579835418) (lf 16443654324) (lf 16443654324))) (node (node (lf 87420906365063) (lf 837764099630121004) (lf 1098960780235292692) (lf 87420906365063)) (node (lf 65424767508519) (lf 8855419025868775440412) (lf 1108019656671526950) (lf 65424767508519)) (node (lf 134704470319301) (lf 102263038083130) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827243729007) (lf 141304022384690) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 13745439023113) (lf 954875282128011340) (lf 693636813369327638) (lf 13745439023113)) (node (lf 8389107741) (lf 819747499614322728) (lf 9224317901636362715206) (lf 8389107741)) (node (lf 137453652033738) (lf 131949717815408) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195179) (lf 1044913185854963720) (lf 3195179) (lf 3195179))) (node (node (lf 105014031999119) (lf 79173293899792) (lf 945840589646364698) (lf 105014031999119)) (node (lf 127007486189767) (lf 1080958476622889004) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742763) (lf 78073983025166) (lf 7315742763) (lf 7315742763)) (node (lf 3309923) (lf 7382384648) (lf 3309923) (lf 3309923)))) (node (node (node (lf 565285) (lf 1080953530968047640) (lf 693632415322816526) (lf 565285)) (node (lf 104465417232526) (lf 927825094444171288) (lf 115456103563300) (lf 104465417232526)) (node (lf 100949364644900102929465358) (lf 8855337975369133785142) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 135805928259766) (lf 108856349065249) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7600842271574581174406) (lf 954858789453594670) (lf 129749620129812) (lf 7600842271574581174406)) (node (lf 135252682399894) (lf 8043555122140730982430) (lf 909835981346619434) (lf 135252682399894)) (node (lf 65426780905495) (lf 8855365009061525962828) (lf 65426780905495) (lf 65426780905495)) (node (lf 3219847) (lf 1157554859894734918) (lf 3219847) (lf 3219847))) (node (node (lf 1270064576834273307) (lf 119857707188314) (lf 891795194289373206) (lf 1270064576834273307)) (node (lf 8523341871) (lf 8855364989270316662824) (lf 9224480056511715786868) (lf 8523341871)) (node (lf 8523604059) (lf 10804822024) (lf 8523604059) (lf 8523604059)) (node (lf 3359035) (lf 137447140917256) (lf 3359035) (lf 3359035))) (node (node (lf 3557105701) (lf 7379409281792660979736) (lf 84669777657882) (lf 3557105701)) (node (lf 57729259986953) (lf 819750798149206062) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408012) (lf 17247272980) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3506545) (lf 1126035154961088520) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13624270987) (lf 89620667678748) (lf 78072707858446) (lf 13624270987)) (node (lf 16174686383) (lf 711654511487467548) (lf 108856349114406) (lf 16174686383)) (node (lf 5436416017) (lf 981884782647132214) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 141300398063654) (lf 2056315) (lf 2056315))) (node (node (lf 10403111059) (lf 98966986260532) (lf 3355787284) (lf 10403111059)) (node (lf 12416524441) (lf 900806794946347038) (lf 1044942872669356082) (lf 12416524441)) (node (lf 1777753) (lf 963883578411368526) (lf 1777753) (lf 1777753)) (node (lf 3440913) (lf 1157559258746617938) (lf 3440913) (lf 3440913))) (node (node (lf 6862900449933387776138) (lf 6346436645261274316816) (lf 1107967979624415254) (lf 6862900449933387776138)) (node (lf 1564833) (lf 8043564137036567134252) (lf 1564833) (lf 1564833)) (node (lf 1892547) (lf 141304022384648) (lf 1892547) (lf 1892547)) (node (lf 3375433) (lf 2550431752) (lf 3375433) (lf 3375433))) (node (node (lf 57727112224777) (lf 7600815246673852039192) (lf 1098962979259269146) (lf 57727112224777)) (node (lf 50033081294923) (lf 918829989817319470) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584177088541573166) (lf 141303082745876) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3342715) (lf 693631310845132812) (lf 3342715) (lf 3342715)))) (node (node (node (lf 112711552868493) (lf 878297596123529256) (lf 882783599672721422) (lf 112711552868493)) (node (lf 29140480991253) (lf 7527109337371195686940) (lf 108859033698342) (lf 29140480991253)) (node (lf 133605092909203) (lf 927843786141843514) (lf 133605092909203) (lf 133605092909203)) (node (lf 138004951548090) (lf 141301337702442) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1252030385236410391) (lf 927843788759089210) (lf 891820483057057812) (lf 1252030385236410391)) (node (lf 104466222637210) (lf 774711502937882664) (lf 1108013059601662002) (lf 104466222637210)) (node (lf 14564270233) (lf 116556689277012) (lf 14564270233) (lf 14564270233)) (node (lf 3490077) (lf 1157562559563251828) (lf 3490077) (lf 3490077))) (node (node (lf 846764701413228684) (lf 7527109330774125920272) (lf 909809595483504662) (lf 846764701413228684)) (node (lf 1728707) (lf 7527172396562072010796) (lf 1728707) (lf 1728707)) (node (lf 66527500509225) (lf 945844441829752844) (lf 66527500509225) (lf 66527500509225)) (node (lf 3342675) (lf 111055640772616) (lf 3342675) (lf 3342675))) (node (node (lf 1342130966965370923) (lf 783709906099617816) (lf 108856349114404) (lf 1342130966965370923)) (node (lf 8634058123378647646346) (lf 963865986225324078) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1153054011597586608) (lf 1157554856673509398) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 734172510832263184) (lf 1125976880844144652) (lf 734172510832263184) (lf 734172510832263184))))) (node (node (node (node (lf 1335443) (lf 783715955561054232) (lf 1098956382188765198) (lf 1335443)) (node (lf 61026184060967) (lf 7600959361861928157208) (lf 107759522054180) (lf 61026184060967)) (node (lf 129756131000460) (lf 8855419039062914973748) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023543) (lf 2550431777) (lf 2023543) (lf 2023543))) (node (node (lf 113810124972175) (lf 954857689941966892) (lf 84665750994964) (lf 113810124972175)) (node (lf 65424633258023) (lf 1080949680798302236) (lf 108856349179946) (lf 65424633258023)) (node (lf 134154915848402) (lf 8855365006862502707272) (lf 134154915848402) (lf 134154915848402)) (node (lf 115457138711704186634747998) (lf 1157540566109143108) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 84628054252200188107210760) (lf 981897979403911246) (lf 82466190950422) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 837761897721184296) (lf 1044946171607187530) (lf 12685058221)) (node (lf 1126020317460381850) (lf 141300398063649) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326251) (lf 2416082952) (lf 3326251) (lf 3326251))) (node (node (lf 855771900802187406) (lf 6420169582758764707864) (lf 891797393312628762) (lf 855771900802187406)) (node (lf 127008023109831) (lf 94566456721452) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266891) (lf 1157536164438687758) (lf 8255266891) (lf 8255266891)) (node (lf 3178861) (lf 1044942872669356040) (lf 3178861) (lf 3178861)))) (node (node (node (lf 108861718642823) (lf 756694358065217564) (lf 78068144439310) (lf 108861718642823)) (node (lf 3288719401) (lf 963853891463200792) (lf 127550731649060) (lf 3288719401)) (node (lf 113813011087502) (lf 7822347328837284118582) (lf 113813011087502) (lf 113813011087502)) (node (lf 1112522164304265398) (lf 127550328438817) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 26939175854089) (lf 95668451344430) (lf 137447141048340) (lf 26939175854089)) (node (lf 3825655833) (lf 7600842271570151194654) (lf 111058056986666) (lf 3825655833)) (node (lf 135804250415303) (lf 8855401037858544992332) (lf 135804250415303) (lf 135804250415303)) (node (lf 3350935) (lf 1157562556476244038) (lf 3350935) (lf 3350935))) (node (node (lf 102815008792731) (lf 131954482577520) (lf 1062931982679588886) (lf 102815008792731)) (node (lf 12819325087) (lf 963862687287787560) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 17247322120) (lf 8523604047) (lf 8523604047)) (node (lf 3350935) (lf 891795194289242120) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348211239) (lf 7895918115857467949080) (lf 891797393312727066) (lf 1324087980348211239)) (node (lf 99135164195684672269221896) (lf 8855274920576303972398) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132507057627309) (lf 17247322132) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211639) (lf 639588120282644492) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1946296333) (lf 810737553727979550) (lf 909805195020812302) (lf 1946296333)) (node (lf 11879653521) (lf 7527046286976412385308) (lf 127550328553510) (lf 11879653521)) (node (lf 1522266157846528083) (lf 100064014827574) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727732002907) (lf 141301337702438) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 46731190542357) (lf 918834390481076278) (lf 134148203560980) (lf 46731190542357)) (node (lf 33539064422427) (lf 8855364983772758523934) (lf 1107993268392067122) (lf 33539064422427)) (node (lf 5973401625) (lf 981897976920883278) (lf 5973401625) (lf 5973401625)) (node (lf 3211543) (lf 141302814326888) (lf 3211543) (lf 3211543))) (node (node (lf 8043618171440365453450) (lf 6862963493724590800912) (lf 1044917583901769750) (lf 8043618171440365453450)) (node (lf 1548449) (lf 6862999537914772619308) (lf 1548449) (lf 1548449)) (node (lf 1925283) (lf 675616918576742412) (lf 1925283) (lf 1925283)) (node (lf 3244363) (lf 108856349065224) (lf 3244363) (lf 3244363))) (node (node (lf 12349472937) (lf 756688308335345688) (lf 3355754532) (lf 12349472937)) (node (lf 1486246157188956235) (lf 8043708253324154880046) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 62129856946281) (lf 141303619682324) (lf 62129856946281) (lf 62129856946281)) (node (lf 3441021) (lf 76968364376076) (lf 3441021) (lf 3441021)))) (node (node (node (lf 918828891648401546) (lf 900812295390167080) (lf 9003056021156922195982) (lf 918828891648401546)) (node (lf 93089501971846011145191444) (lf 900805695837372444) (lf 111058056986662) (lf 93089501971846011145191444)) (node (lf 8929206032956583854226) (lf 8043744288718243676218) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1130536563082215610) (lf 141303619682346) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 100615985504407) (lf 1080966176089964602) (lf 1098987168514752532) (lf 100615985504407)) (node (lf 137451571470490) (lf 7895990182247599030312) (lf 8560181070686570725444) (lf 137451571470490)) (node (lf 52232909905947) (lf 1080981566367072342) (lf 52232909905947) (lf 52232909905947)) (node (lf 3473695) (lf 76968364179464) (lf 3473695) (lf 3473695))) (node (node (lf 52228882915351) (lf 900799098364952592) (lf 9076743922658138800150) (lf 52228882915351)) (node (lf 117111747322053) (lf 8043699245025388494892) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621361843598065704) (lf 1157559254048997388) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3318163) (lf 134148203528200) (lf 3318163) (lf 3318163))) (node (node (lf 33538124898341) (lf 7600869289869380583448) (lf 134148203560996) (lf 33538124898341)) (node (lf 51132458688581) (lf 981880384734838830) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846348531) (lf 1157562553255018518) (lf 16846348531) (lf 16846348531)) (node (lf 783715955024183312) (lf 1107962482066243596) (lf 783715955024183312) (lf 783715955024183312))))) (node (node (node (node (lf 172041) (lf 837759151089598488) (lf 675618012786769934) (lf 172041)) (node (lf 61027123585067) (lf 8855337958876459368472) (lf 1044943972181000228) (lf 61027123585067)) (node (lf 52232104534087) (lf 7600896327959819272246) (lf 52232104534087) (lf 52232104534087)) (node (lf 69826975031351) (lf 17247322148) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113811198697611) (lf 94568939749420) (lf 2550431764) (lf 113811198697611)) (node (lf 65425170161687) (lf 6346436652957855711262) (lf 134148203626538) (lf 65425170161687)) (node (lf 65426915254355) (lf 963880279473832008) (lf 65426915254355) (lf 65426915254355)) (node (lf 115457138711701987074490430) (lf 1098986069003108385) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 972878685320454294) (lf 963886879429279828) (lf 945838390623109142) (lf 972878685320454294)) (node (lf 4228341815) (lf 7822320299542938452008) (lf 9003056058540317540434) (lf 4228341815)) (node (lf 6241820749) (lf 141303753916449) (lf 6241820749) (lf 6241820749)) (node (lf 3195187) (lf 107756703088648) (lf 3195187) (lf 3195187))) (node (node (lf 270361) (lf 7895909108658213191704) (lf 1098962979258679322) (lf 270361)) (node (lf 7896134315035445444742) (lf 7379517380278345973806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 141296774529038) (lf 15906726091) (lf 15906726091)) (node (lf 3285391) (lf 108859033698312) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 819744752848519196) (lf 1044913185855143950) (lf 22541666230281)) (node (lf 3288702993) (lf 1080947481775046680) (lf 1099008059235991588) (lf 3288702993)) (node (lf 5436465229) (lf 927841587252805686) (lf 5436465229) (lf 5436465229)) (node (lf 66528440295513) (lf 17247879204) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 82209907429036952849072140) (lf 837768497676632116) (lf 108856349081620) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 7600878300367170224158) (lf 127550731649066) (lf 3825541145)) (node (lf 118211661586583) (lf 981896877409255500) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 141300801060938) (lf 3514795) (lf 3514795))) (node (node (lf 102814874558603) (lf 13087244408) (lf 1125982378402299926) (lf 102814874558603)) (node (lf 860289795624386718) (lf 1080956277868068904) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1056861) (lf 141300532297736) (lf 1056861) (lf 1056861)) (node (lf 3473729) (lf 84664945688584) (lf 3473729) (lf 3473729))) (node (node (lf 1384489) (lf 711652312464211992) (lf 9076680874462378754074) (lf 1384489)) (node (lf 128106595147973) (lf 7600959373956556062766) (lf 128106595147973) (lf 128106595147973)) (node (lf 131957301805228) (lf 107762944606228) (lf 131957301805228) (lf 131957301805228)) (node (lf 3408249) (lf 76968632680460) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42334217805837) (lf 900809546275553310) (lf 1125977980355821582) (lf 42334217805837)) (node (lf 1378133375436881971) (lf 7600842270470639566876) (lf 135247849472038) (lf 1378133375436881971)) (node (lf 120410953392339) (lf 900822188511789114) (lf 120410953392339) (lf 120410953392339)) (node (lf 69827243630651) (lf 141303619682342) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 5704491029) (lf 981884785264377910) (lf 111055640870932) (lf 5704491029)) (node (lf 32439015923739) (lf 963857189998084126) (lf 1098987168514752562) (lf 32439015923739)) (node (lf 8120901705) (lf 113258154360910) (lf 8120901705) (lf 8120901705)) (node (lf 3424537) (lf 141303082762348) (lf 3424537) (lf 3424537))) (node (node (lf 51129237020685) (lf 6862972500923845558288) (lf 7305793441184017317910) (lf 51129237020685)) (node (lf 2105529) (lf 810742498980167724) (lf 2105529) (lf 2105529)) (node (lf 16577798375) (lf 88520081571852) (lf 16577798375) (lf 16577798375)) (node (lf 3391821) (lf 129749620129800) (lf 3391821) (lf 3391821))) (node (node (lf 127555698294953) (lf 7527046284777389129752) (lf 115454224154660) (lf 127555698294953)) (node (lf 113813212455051) (lf 927837189206294574) (lf 113813212455051) (lf 113813212455051)) (node (lf 62129856913457) (lf 141297310810134) (lf 62129856913457) (lf 62129856913457)) (node (lf 3359103) (lf 891789696731217932) (lf 3359103) (lf 3359103)))) (node (node (node (lf 25840603766799) (lf 963862690173468712) (lf 82465788182548) (lf 25840603766799)) (node (lf 134153036562613) (lf 918820094212669468) (lf 1126015363751493670) (lf 134153036562613)) (node (lf 64327135158341) (lf 8855419042361449857082) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727732019293) (lf 141300532297778) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 118208171532435) (lf 918844286085726280) (lf 1099005860212703252) (lf 118208171532435)) (node (lf 4094124077) (lf 783718702461075496) (lf 9076743947946906239044) (lf 4094124077)) (node (lf 50033349713947) (lf 117656200872022) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326245) (lf 1044912086343319560) (lf 3326245) (lf 3326245))) (node (node (lf 52231030431767) (lf 8855364976076177129488) (lf 9076897045045469675542) (lf 52231030431767)) (node (lf 116561924366530) (lf 918828890439909420) (lf 116561924366530) (lf 116561924366530)) (node (lf 131957033582760) (lf 1157507577135939598) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473761) (lf 107756703268872) (lf 3473761) (lf 3473761))) (node (node (lf 59926403964941) (lf 7600878297068635340824) (lf 108856349179940) (lf 59926403964941)) (node (lf 59928551710733) (lf 95665834098734) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007157) (lf 141297579343898) (lf 2007157) (lf 2007157)) (node (lf 900809545336029200) (lf 76973196263436) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 303117) (lf 927831143637172248) (lf 693632410356760590) (lf 303117)) (node (lf 104465417232526) (lf 918817895189413912) (lf 1107994367903711268) (lf 104465417232526)) (node (lf 61028197556239) (lf 8855274924974350483510) (lf 61028197556239) (lf 61028197556239)) (node (lf 1684415537855774774) (lf 107756703219745) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 113811198828687) (lf 837765199141748782) (lf 108856349065236) (lf 113811198828687)) (node (lf 135252682408119) (lf 7895963155152276619294) (lf 1062957271447273514) (lf 135252682408119)) (node (lf 65426781003847) (lf 109959485259848) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056889) (lf 1157562556342026308) (lf 1056889) (lf 1056889))) (node (node (lf 32437673631771) (lf 981902377450422358) (lf 1125982378402283542) (lf 32437673631771)) (node (lf 4228309039) (lf 900812292772921384) (lf 1126027458379628648) (lf 4228309039)) (node (lf 6241755165) (lf 141296773742600) (lf 6241755165) (lf 6241755165)) (node (lf 3375413) (lf 127550328307720) (lf 3375413) (lf 3375413))) (node (node (lf 1319065) (lf 6420178589958019465240) (lf 891797393312661530) (lf 1319065)) (node (lf 1646665) (lf 8043600166933097791534) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 1157562552718147598) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408241) (lf 127550731649032) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9597722763) (lf 954852741669879836) (lf 882783596853903374) (lf 9597722763)) (node (lf 7583703057) (lf 83571340443672) (lf 137447141654564) (lf 7583703057)) (node (lf 5436448841) (lf 963870383869182006) (lf 5436448841) (lf 5436448841)) (node (lf 66528305946681) (lf 141304022384676) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 87970662170764) (lf 954862087988478004) (lf 7382286356) (lf 87970662170764)) (node (lf 12416639145) (lf 819742001921966110) (lf 1108019656671526954) (lf 12416639145)) (node (lf 972895731106496662) (lf 112158642733132) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3244303) (lf 1157552661676752978) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 684626316653428752) (lf 909809593067323414) (lf 120407194820755)) (node (lf 96718788214909369626001440) (lf 92367433465896) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17181638816) (lf 141303082745864) (lf 17181638816) (lf 17181638816)) (node (lf 3293509) (lf 909811792090447880) (lf 3293509) (lf 3293509))) (node (node (lf 26940786663433) (lf 6715371531134182948888) (lf 9224263834251578359834) (lf 26940786663433)) (node (lf 127556839325892) (lf 900815591307804718) (lf 127556839325892) (lf 127556839325892)) (node (lf 69826572574767) (lf 141300800765972) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506553) (lf 1098955282677137420) (lf 3506553) (lf 3506553)))) (node (node (node (lf 112710479093899) (lf 89620801847326) (lf 1062927584633176078) (lf 112710479093899)) (node (lf 1482805) (lf 810733703155580956) (lf 1098986069003108390) (lf 1482805)) (node (lf 120410819158163) (lf 918836586887086138) (lf 120410819158163) (lf 120410819158163)) (node (lf 13946306040904549089338) (lf 17247387690) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 30238650343447) (lf 100066497904694) (lf 7382384660) (lf 30238650343447)) (node (lf 94905178124558541550665754) (lf 1080950780444147742) (lf 1098993765584617522) (lf 94905178124558541550665754)) (node (lf 14564384969) (lf 1080980466855444564) (lf 14564384969) (lf 14564384969)) (node (lf 3375389) (lf 141303619682414) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280076) (lf 7600878292670588829712) (lf 9076680872263355498518) (lf 85837127663781805736280076)) (node (lf 9445588753034933305504) (lf 7600896322462261133356) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1908841) (lf 141296639819788) (lf 1908841) (lf 1908841)) (node (lf 3195219) (lf 137447141048328) (lf 3195219) (lf 3195219))) (node (node (lf 1342104577880981547) (lf 6862972505321892069400) (lf 134148203528228) (lf 1342104577880981547)) (node (lf 129207314800843) (lf 954858786836348974) (lf 129207314800843) (lf 129207314800843)) (node (lf 111225898279995991730552880) (lf 1157533965952270358) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3473791) (lf 1062926485121433612) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1216014783430656015) (lf 92369916510248) (lf 882787994900283412) (lf 1216014783430656015)) (node (lf 134153036562613) (lf 954848891231698972) (lf 1126029657402867750) (lf 134153036562613)) (node (lf 102762089264516544363790356) (lf 1080966173204283450) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 114852675792889672658419772) (lf 141303082745906) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7896026202252887867526) (lf 1080973872671359048) (lf 1126034055449444372) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 7600878305864728363048) (lf 9224480030123436720196) (lf 4094074909)) (node (lf 138003407855819) (lf 1080983765792981082) (lf 138003407855819) (lf 138003407855819)) (node (lf 3309863) (lf 78067741605896) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614550765582) (lf 981863892060422160) (lf 84665751076890) (lf 86441664369572614550765582)) (node (lf 179225630408775) (lf 963864886713696300) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925227) (lf 78073982910478) (lf 1925227) (lf 1925227)) (node (lf 3162467) (lf 137447141097480) (lf 3162467) (lf 3162467))) (node (node (lf 129754989985965) (lf 8855256894083166552088) (lf 129749620244516) (lf 129754989985965)) (node (lf 100344827939109294114897932) (lf 819754096684089396) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727329169461) (lf 1157540563290570778) (lf 68727329169461) (lf 68727329169461)) (node (lf 89619862323216) (lf 1125976880844259340) (lf 89619862323216) (lf 89619862323216)))))) (node (node (node (node (node (lf 1335431) (lf 878294296514854936) (lf 78067741655054) (lf 1335431)) (node (lf 1433647) (lf 7600896311467144855576) (lf 891820483057057828) (lf 1433647)) (node (lf 129756131049668) (lf 918833288486420532) (lf 129756131049668) (lf 129756131049668)) (node (lf 134706416484532) (lf 1157559254988521498) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 96216999387271) (lf 900814494413422636) (lf 1107967979624251412) (lf 96216999387271)) (node (lf 65424767508503) (lf 981870488995971100) (lf 1126034055449444390) (lf 65424767508503)) (node (lf 134704738771141) (lf 102263038115898) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827243728991) (lf 1157533969039278148) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 48929945346069) (lf 963882481382768716) (lf 9076491721079005593622) (lf 48929945346069)) (node (lf 12685107381) (lf 7379535391378320605224) (lf 1044943972583931974) (lf 12685107381)) (node (lf 120410617757850) (lf 131949852033136) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244331) (lf 78072707661832) (lf 3244331) (lf 3244331))) (node (node (lf 7010483411371519295630) (lf 79173293932560) (lf 84669777608730) (lf 7010483411371519295630)) (node (lf 113812943986823) (lf 1080958477025542188) (lf 113812943986823) (lf 113812943986823)) (node (lf 8255299691) (lf 141296774037518) (lf 8255299691) (lf 8255299691)) (node (lf 3342691) (lf 134148203626504) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10134610055) (lf 89620399194136) (lf 9076491716680959082510) (lf 10134610055)) (node (lf 12752117902) (lf 7896161310237346398232) (lf 1098993765584617508) (lf 12752117902)) (node (lf 100949364644900102929432590) (lf 900819989085880374) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 135805928128694) (lf 108860308766756) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7600842271574514024582) (lf 963865988708352046) (lf 7382269972) (lf 7600842271574514024582)) (node (lf 1515577) (lf 774706005782396958) (lf 1126008766681628714) (lf 1515577)) (node (lf 119311441748167) (lf 927853681746493516) (lf 119311441748167) (lf 119311441748167)) (node (lf 3252619) (lf 141300532625478) (lf 3252619) (lf 3252619))) (node (node (lf 1270064576834289691) (lf 119857707204698) (lf 909809593067290646) (lf 1270064576834289691)) (node (lf 8523341855) (lf 927833890268758056) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 17247272968) (lf 6376087583) (lf 6376087583)) (node (lf 3391803) (lf 82465788182536) (lf 3391803) (lf 3391803))) (node (node (lf 1315079681447624741) (lf 7526983234382605828120) (lf 1107970178647670810) (lf 1315079681447624741)) (node (lf 57730333745221) (lf 7527109347266800336942) (lf 57730333745221) (lf 57730333745221)) (node (lf 13429788193594314407980) (lf 10804838420) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3539313) (lf 639588114242846732) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13624369291) (lf 756694358199435294) (lf 1098956382188912654) (lf 13624369291)) (node (lf 11879686313) (lf 7379454319987958022172) (lf 7382319142) (lf 11879686313)) (node (lf 7583965201) (lf 1080963974181027894) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979499) (lf 108860308766758) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 14161207443) (lf 98966986276916) (lf 107756703268884) (lf 14161207443)) (node (lf 833265998702641304) (lf 900806795349000222) (lf 1062957271447273522) (lf 833265998702641304)) (node (lf 5973401685) (lf 8855419053356566134862) (lf 5973401685) (lf 5973401685)) (node (lf 3457297) (lf 1157560358258262098) (lf 3457297) (lf 3457297))) (node (node (lf 8043492070650799079562) (lf 6420223621556246741008) (lf 1125982378402332694) (lf 8043492070650799079562)) (node (lf 2105535) (lf 8855220876281263800364) (lf 2105535) (lf 2105535)) (node (lf 1892515) (lf 1157503178955145228) (lf 1892515) (lf 1892515)) (node (lf 3457353) (lf 2818867208) (lf 3457353) (lf 3457353))) (node (node (lf 57727649128457) (lf 7822176175558769311768) (lf 1107970178648227866) (lf 57727649128457)) (node (lf 12175328519692063703115) (lf 918829989951537198) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 13503521126143666798638) (lf 17247879188) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3375485) (lf 693631311247785996) (lf 3375485) (lf 3375485)))) (node (node (node (lf 112711552966797) (lf 810740302842593320) (lf 9076680867865308987406) (lf 112711552966797)) (node (lf 64324987412517) (lf 8043618171436002656284) (lf 1107994367903711270) (lf 64324987412517)) (node (lf 133605361344659) (lf 927843786276061242) (lf 133605361344659) (lf 133605361344659)) (node (lf 138004951417018) (lf 141302814277674) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 1252047979033067543) (lf 954865386523361338) (lf 107759522054164) (lf 1252047979033067543)) (node (lf 137451705696443) (lf 6862972514117985091624) (lf 1099008059235991602) (lf 137451705696443)) (node (lf 1794139) (lf 8855419057754612645974) (lf 1794139) (lf 1794139)) (node (lf 3359007) (lf 1157562559697469558) (lf 3359007) (lf 3359007))) (node (node (lf 103364831715468) (lf 8043618164838932889616) (lf 9076707893861119770646) (lf 103364831715468)) (node (lf 1613893) (lf 900814491930394668) (lf 1613893) (lf 1613893)) (node (lf 1621361844068098120) (lf 1157540562351046668) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391829) (lf 115454224154632) (lf 3391829) (lf 3391829))) (node (node (lf 1417261) (lf 783709906368053272) (lf 111055640805412) (lf 1417261)) (node (lf 8634058124478159274122) (lf 8855419035764380090414) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 141297311399958) (lf 16577896691) (lf 16577896691)) (node (lf 734173610343907344) (lf 76969169698828) (lf 734173610343907344) (lf 734173610343907344))))) (node (node (node (node (lf 1597587) (lf 878297595049787416) (lf 675618011847245838) (lf 1597587)) (node (lf 34637770743847) (lf 7822320290746845429784) (lf 1098986069003108388) (lf 34637770743847)) (node (lf 1695823) (lf 1080962874669400116) (lf 1695823) (lf 1695823)) (node (lf 69827109511255) (lf 10804838436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 113811198713999) (lf 963864889196724268) (lf 909811792090447892) (lf 113811198713999)) (node (lf 65424633258007) (lf 1080949680932519964) (lf 115454224252970) (lf 65424633258007)) (node (lf 134154915848388) (lf 927851482454802504) (lf 134154915848388) (lf 134154915848388)) (node (lf 115457138711704186634747966) (lf 1157552660737228868) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 84628054252200188107194376) (lf 1080977171206242382) (lf 82466727821334) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 837761897989619752) (lf 1107996566927294538) (lf 12685058205)) (node (lf 6241869909) (lf 141300800765985) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 2550300680) (lf 3391789) (lf 3391789))) (node (node (lf 855771900802154638) (lf 6715317487938654404632) (lf 909811792090546202) (lf 855771900802154638)) (node (lf 118211393151111) (lf 7822230230848925761582) (lf 118211393151111) (lf 118211393151111)) (node (lf 8255266859) (lf 1157540562485264398) (lf 8255266859) (lf 8255266859)) (node (lf 3244397) (lf 1062957271447273480) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1677860873) (lf 774708756574732316) (lf 78068681310222) (lf 1677860873)) (node (lf 3288719377) (lf 963853891597418520) (lf 1108013059601661988) (lf 3288719377)) (node (lf 13893189774) (lf 7896134305132256542774) (lf 13893189774) (lf 13893189774)) (node (lf 66528440393833) (lf 141302814277668) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44531361898505) (lf 95668451377198) (lf 2818883604) (lf 44531361898505)) (node (lf 8120639543) (lf 8855220868584682405918) (lf 1126010965704917034) (lf 8120639543)) (node (lf 119311441649815) (lf 963882478765523020) (lf 119311441649815) (lf 119311441649815)) (node (lf 3416479) (lf 1157540566511796298) (lf 3416479) (lf 3416479))) (node (node (lf 120407194837147) (lf 131952335110256) (lf 82470754369558) (lf 120407194837147)) (node (lf 12819292335) (lf 981877086065737768) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 8657453064) (lf 6375989279) (lf 6375989279)) (node (lf 3375425) (lf 1044917583901540360) (lf 3375425) (lf 3375425))) (node (node (lf 161631296618535) (lf 8043492068447412797464) (lf 1044919782925025306) (lf 161631296618535)) (node (lf 99135754527527676485877768) (lf 837765196256067630) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957302051020) (lf 8657453076) (lf 131957302051020) (lf 131957302051020)) (node (lf 3252619) (lf 693631310173995020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 24740957921293) (lf 819744752982736926) (lf 1044913185855193102) (lf 24740957921293)) (node (lf 16174686377) (lf 774704906136551452) (lf 129749620244518) (lf 16174686377)) (node (lf 185823237144659) (lf 100064014860342) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727732002875) (lf 141302814277670) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 3556974613) (lf 927841589735833654) (lf 135247849406484) (lf 3556974613)) (node (lf 67624059232299) (lf 927828393113272350) (lf 909835981346619442) (lf 67624059232299)) (node (lf 5973385289) (lf 1080977168320561230) (lf 5973385289) (lf 5973385289)) (node (lf 3277079) (lf 1157559260223012968) (lf 3277079) (lf 3277079))) (node (node (lf 8043618172539877081226) (lf 7527046280379342618640) (lf 82470754467862) (lf 8043618172539877081226)) (node (lf 2105533) (lf 7527082324569524437036) (lf 2105533) (lf 2105533)) (node (lf 1990851) (lf 1157507577001721868) (lf 1990851) (lf 1990851)) (node (lf 3260747) (lf 111055640756232) (lf 3260747) (lf 3260747))) (node (node (lf 127555698294953) (lf 756688308603781144) (lf 107756703236132) (lf 127555698294953)) (node (lf 1486246157188972619) (lf 8855364992568851546158) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 62129856946257) (lf 141303753916436) (lf 62129856946257) (lf 62129856946257)) (node (lf 3473789) (lf 76968632811532) (lf 3473789) (lf 3473789)))) (node (node (node (lf 918828892453707914) (lf 918826693899681832) (lf 1098956382189502478) (lf 918828892453707914)) (node (lf 93091568025198314593337364) (lf 7822338307344378200092) (lf 1126010965704917030) (lf 93091568025198314593337364)) (node (lf 8929206034056095482002) (lf 8855401027962940342330) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727732084845) (lf 141303753916458) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 118208171548823) (lf 102265521111098) (lf 1107994367903711252) (lf 118208171548823)) (node (lf 137451705688218) (lf 8043564134837543878696) (lf 8707755023276515573828) (lf 137451705688218)) (node (lf 67626341195851) (lf 1080981566635507798) (lf 67626341195851) (lf 67626341195851)) (node (lf 3490079) (lf 76968632614920) (lf 3490079) (lf 3490079))) (node (node (lf 52228882915343) (lf 900799098767605776) (lf 9076843001849941131286) (lf 52228882915343)) (node (lf 954875284611965122) (lf 8855355984270085161004) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 128108608430249) (lf 1157560353560641548) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375457) (lf 135247849373704) (lf 3375457) (lf 3375457))) (node (node (lf 24741897609229) (lf 7896017195049270280216) (lf 135247849406500) (lf 24741897609229)) (node (lf 59928551710789) (lf 1080959576134516782) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880275) (lf 141297579229210) (lf 16577880275) (lf 16577880275)) (node (lf 810737552788455440) (lf 76969169731596) (lf 810737552788455440) (lf 810737552788455440))))) (node (node (node (node (lf 303113) (lf 878304192119652376) (lf 7231799294908138962958) (lf 303113)) (node (lf 61026049810447) (lf 900803496411463704) (lf 1062958370958917668) (lf 61026049810447)) (node (lf 61028197556295) (lf 7822257256844736544822) (lf 61028197556295) (lf 61028197556295)) (node (lf 1684415537923154006) (lf 3355738145) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 96217938911367) (lf 94568939765804) (lf 2818867220) (lf 96217938911367)) (node (lf 65424633159703) (lf 6715371534432717832222) (lf 135247849472042) (lf 65424633159703)) (node (lf 48934106587159) (lf 963880279876485192) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105473) (lf 1157559257807093828) (lf 2105473) (lf 2105473))) (node (node (lf 972878685320454294) (lf 116559172272212) (lf 1044917583901655062) (lf 972878685320454294)) (node (lf 4228341807) (lf 7896107275837910876200) (lf 1108000964973805650) (lf 4228341807)) (node (lf 8389369941) (lf 141304022384673) (lf 8389369941) (lf 8389369941)) (node (lf 3277107) (lf 108856348934152) (lf 3277107) (lf 3277107))) (node (node (lf 270353) (lf 702645113209454616) (lf 1107970178647638042) (lf 270353)) (node (lf 8486430125394151096454) (lf 7600878309163263246382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250187) (lf 1098956383061966862) (lf 16846250187) (lf 16846250187)) (node (lf 3309935) (lf 1098987168514752520) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40133852274697) (lf 837759151358033948) (lf 78072707842062) (lf 40133852274697)) (node (lf 7583703085) (lf 1080947481909264408) (lf 1126029657402867748) (lf 7583703085)) (node (lf 5436465225) (lf 8855392018564662329398) (lf 5436465225) (lf 5436465225)) (node (lf 66528440295481) (lf 141303619682340) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 82209907429036952849072136) (lf 900818892459933748) (lf 111055640772628) (lf 82209907429036952849072136)) (node (lf 8120639529) (lf 7896026205547059920926) (lf 1126027458379579434) (lf 8120639529)) (node (lf 135804116164759) (lf 1080976068808933452) (lf 135804116164759) (lf 135804116164759)) (node (lf 3547567) (lf 1157559258209747018) (lf 3547567) (lf 3547567))) (node (node (lf 120407060603019) (lf 10939777144) (lf 82466727870486) (lf 120407060603019)) (node (lf 516157) (lf 1080956278002286632) (lf 516157) (lf 516157)) (node (lf 729169) (lf 141300800765960) (lf 729169) (lf 729169)) (node (lf 3506497) (lf 84665214124040) (lf 3506497) (lf 3506497))) (node (node (lf 31338833174565) (lf 6346436649659320827928) (lf 7453376403172240179226) (lf 31338833174565)) (node (lf 128107668906183) (lf 7822320302841473335342) (lf 128107668906183) (lf 128107668906183)) (node (lf 69826572574827) (lf 141300398063636) (lf 69826572574827) (lf 69826572574827)) (node (lf 3424633) (lf 76969169551372) (lf 3424633) (lf 3424633)))) (node (node (node (lf 95117487743115) (lf 927831144039825438) (lf 891790796242960398) (lf 95117487743115)) (node (lf 168228903354419) (lf 8855220867485170778140) (lf 945863679390810150) (lf 168228903354419)) (node (lf 133605092925651) (lf 8043699252721969889338) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827243499579) (lf 141303753916454) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 46732801187861) (lf 1080963977066709046) (lf 115454224252948) (lf 46732801187861)) (node (lf 67623924949035) (lf 8855419026968287068190) (lf 1107994367903711282) (lf 67623924949035)) (node (lf 5973286937) (lf 113258154393678) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 1157559260491448428) (lf 3490073) (lf 3490073))) (node (node (lf 85835946946058649289785356) (lf 7600842263873569800208) (lf 7748515298953851863062) (lf 85835946946058649289785356)) (node (lf 1450145) (lf 819749698234925100) (lf 1450145) (lf 1450145)) (node (lf 15638257863) (lf 141296639705100) (lf 15638257863) (lf 15638257863)) (node (lf 3457357) (lf 7382269960) (lf 3457357) (lf 3457357))) (node (node (lf 127555698294953) (lf 774702707247513624) (lf 127550328455204) (lf 127555698294953)) (node (lf 129207314784459) (lf 8043735274921919152174) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722695729) (lf 141297310842902) (lf 62129722695729) (lf 62129722695729)) (node (lf 3383707) (lf 909804095509135372) (lf 3383707) (lf 3383707)))) (node (node (node (lf 43432789811215) (lf 1080956280485314600) (lf 82465922400276) (lf 43432789811215)) (node (lf 134153036562613) (lf 918820094346887196) (lf 127550731649062) (lf 134153036562613)) (node (lf 46734814781461) (lf 981886981401952314) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727732019261) (lf 141300800766002) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 118209782210711) (lf 918844288233209928) (lf 1108013059601661972) (lf 118209782210711)) (node (lf 4094124061) (lf 783718702595293224) (lf 1044942873072304196) (lf 4094124061)) (node (lf 67626072694811) (lf 117656200904790) (lf 67626072694811) (lf 67626072694811)) (node (lf 3211559) (lf 1062926485121237000) (lf 3211559) (lf 3211559))) (node (node (lf 86440483642843358226989070) (lf 954842294296150032) (lf 9224480004834669281302) (lf 86440483642843358226989070)) (node (lf 1630279) (lf 8855364991469339918380) (lf 1630279) (lf 1630279)) (node (lf 1080992019110232232) (lf 693632416597884942) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3490145) (lf 127550328487944) (lf 3490145) (lf 3490145))) (node (node (lf 59926403915789) (lf 7822239225953552613400) (lf 111055640870948) (lf 59926403915789)) (node (lf 44535388872717) (lf 95665968316462) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727597867093) (lf 1157532866709061658) (lf 68727597867093) (lf 68727597867093)) (node (lf 918823943845543952) (lf 1125976880844193804) (lf 918823943845543952) (lf 918823943845543952))))) (node (node (node (node (lf 565261) (lf 954852741401444376) (lf 693632410490978318) (lf 565261)) (node (lf 12752126127) (lf 918817895323631640) (lf 945866977925742628) (lf 12752126127)) (node (lf 61029271330887) (lf 837769594302578742) (lf 61029271330887) (lf 61029271330887)) (node (lf 135805995245751) (lf 107762944606244) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6420178585566483398790) (lf 900815593925050414) (lf 111055640756244) (lf 6420178585566483398790)) (node (lf 1107989974287310998) (lf 6420241643651337650206) (lf 107759522054186) (lf 1107989974287310998)) (node (lf 47834326425623) (lf 109959619477576) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056881) (lf 1157536168196784198) (lf 1056881) (lf 1056881))) (node (node (lf 50029859676187) (lf 117658683899990) (lf 82466190966806) (lf 50029859676187)) (node (lf 4228309023) (lf 900812292907139112) (lf 1108019656671527022) (lf 4228309023)) (node (lf 8389369885) (lf 10804690952) (lf 8389369885) (lf 8389369885)) (node (lf 3391797) (lf 7382138888) (lf 3391797) (lf 3391797))) (node (node (lf 1319057) (lf 6641539518842936737816) (lf 909811792090578970) (lf 1319057)) (node (lf 57729259987013) (lf 8855256906177794457646) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930605) (lf 141297310679060) (lf 68727060930605) (lf 68727060930605)) (node (lf 3441009) (lf 1099005860212703240) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10403029131) (lf 963859940924637212) (lf 891790796242862094) (lf 10403029131)) (node (lf 11879702701) (lf 6346391615862070296604) (lf 1126034055449444388) (lf 11879702701)) (node (lf 7583965261) (lf 963870384137617462) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445950812216) (lf 10804871206) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 792721505079378060) (lf 963869287243235380) (lf 134148203528212) (lf 792721505079378060)) (node (lf 12416639129) (lf 819742002056183838) (lf 1126035154961088554) (lf 12416639129)) (node (lf 1108004270019068054) (lf 112158642765900) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3293455) (lf 1157554860700041298) (lf 3293455) (lf 3293455))) (node (node (lf 102815008776331) (lf 702640715162943504) (lf 945838390623158294) (lf 102815008776331)) (node (lf 1564861) (lf 6862972516317008347180) (lf 1564861) (lf 1564861)) (node (lf 2900074) (lf 17247879176) (lf 2900074) (lf 2900074)) (node (lf 3211591) (lf 1044919782924828680) (lf 3211591) (lf 3211591))) (node (node (lf 57727649128487) (lf 6862945483724127797272) (lf 9076707896060143026202) (lf 57727649128487)) (node (lf 127557845983430) (lf 900815591442022446) (lf 127557845983430) (lf 127557845983430)) (node (lf 62129856700463) (lf 115454224113684) (lf 62129856700463) (lf 62129856700463)) (node (lf 3187075) (lf 1107962482066096140) (lf 3187075) (lf 3187075)))) (node (node (node (lf 112711552835723) (lf 89620801896478) (lf 78072707956750) (lf 112711552835723)) (node (lf 64325255864371) (lf 810733703289798684) (lf 1107993268392067110) (lf 64325255864371)) (node (lf 133604958691475) (lf 918836587021303866) (lf 133604958691475) (lf 133604958691475)) (node (lf 138005018534075) (lf 141300398063658) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 47830836387863) (lf 107214598553654) (lf 134148203626516) (lf 47830836387863)) (node (lf 94905178124558541550600218) (lf 86869741076510) (lf 1108000964973576242) (lf 94905178124558541550600218)) (node (lf 14564384921) (lf 1080980467258097748) (lf 14564384921) (lf 14564384921)) (node (lf 3391773) (lf 141303753916526) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736230924) (lf 7896026197850478526480) (lf 8560181045397803286550) (lf 85837127663781805736230924)) (node (lf 1614019) (lf 8043618180232095678508) (lf 1614019) (lf 1614019)) (node (lf 66528037642313) (lf 882794047046451212) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227987) (lf 3355754504) (lf 3227987) (lf 3227987))) (node (node (lf 10994736881380318609451) (lf 7379481339386699038744) (lf 135247849373732) (lf 10994736881380318609451)) (node (lf 120410416439435) (lf 954858786970566702) (lf 120410416439435) (lf 120410416439435)) (node (lf 111225898279994892218925104) (lf 1157540563022135318) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3506559) (lf 76973196214284) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1216014783430770703) (lf 783720904101576748) (lf 891795194289242132) (lf 1216014783430770703)) (node (lf 1499191) (lf 954848891365916700) (lf 134148204118054) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 1080966173472718906) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 114852675792889672658288700) (lf 17247879218) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7896026205551489900678) (lf 109962102505544) (lf 693636808403271702) (lf 7896026205551489900678)) (node (lf 8389107765) (lf 7896026211044618059816) (lf 7748542346939895201862) (lf 8389107765)) (node (lf 120410684874907) (lf 119855089909850) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 78067875823624) (lf 3326247) (lf 3326247))) (node (node (lf 87421577519247) (lf 1080943083460100112) (lf 882790193923653658) (lf 87421577519247)) (node (lf 179226167279687) (lf 8855419034664868462636) (lf 179226167279687) (lf 179226167279687)) (node (lf 7449976939) (lf 141296773922830) (lf 7449976939) (lf 7449976939)) (node (lf 3195235) (lf 108856349179912) (lf 3195235) (lf 3195235))) (node (node (lf 129754184654988) (lf 819738703118647320) (lf 7382384676) (lf 129754184654988)) (node (lf 130305886871749) (lf 837768494790950964) (lf 130305886871749) (lf 130305886871749)) (node (lf 1675407239156768852) (lf 1157552657918656538) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 89619862372368) (lf 9076680866765797359628) (lf 89619862372368) (lf 89619862372368)))))) (node (node (node (node (node (lf 1204363) (lf 774708756306296856) (lf 78068144308238) (lf 1204363)) (node (lf 26941189349415) (lf 7896044216647034552344) (lf 945863679390810148) (lf 26941189349415)) (node (lf 112713499443340) (lf 8855364995867386429492) (lf 112713499443340) (lf 112713499443340)) (node (lf 134706416484532) (lf 1157560354500165658) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 113809185431687) (lf 918828892922937388) (lf 84664811470868) (lf 113809185431687)) (node (lf 34638307680295) (lf 981870489130188828) (lf 1126035154961088550) (lf 34638307680295)) (node (lf 1098997070630109380) (lf 8855355999663247949896) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69827243728959) (lf 1157536168062566468) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 48929945346057) (lf 112161125761100) (lf 9224065673668950442006) (lf 48929945346057)) (node (lf 12685107373) (lf 8043618178033072422952) (lf 9224480031222948347974) (lf 12685107373)) (node (lf 137453652033690) (lf 131949852065904) (lf 137453652033690) (lf 137453652033690)) (node (lf 3260715) (lf 82464848642056) (lf 3260715) (lf 3260715))) (node (node (lf 720663361889681550) (lf 5829873772398985314328) (lf 1125984577425539098) (lf 720663361889681550)) (node (lf 127008023060679) (lf 94566322470956) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960523) (lf 1157532865903755278) (lf 7449960523) (lf 7449960523)) (node (lf 3178857) (lf 135247849472008) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13355835527) (lf 89620399226904) (lf 9224065669270903930894) (lf 13355835527)) (node (lf 1450033) (lf 954846692342661144) (lf 1108000964973576228) (lf 1450033)) (node (lf 113813078204559) (lf 900819989488533558) (lf 113813078204559) (lf 113813078204559)) (node (lf 1112522164304265398) (lf 141300532297764) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1187857) (lf 981880387217866798) (lf 134148203511828) (lf 1187857)) (node (lf 3825655861) (lf 6715398556030482104350) (lf 945866977925742634) (lf 3825655861)) (node (lf 135804250415315) (lf 927853681880711244) (lf 135804250415315) (lf 135804250415315)) (node (lf 3285391) (lf 1157559257941311558) (lf 3285391) (lf 3285391))) (node (node (lf 87421711769747) (lf 131952335061104) (lf 945838390623125526) (lf 87421711769747)) (node (lf 12819325111) (lf 954855488435683368) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 2550407176) (lf 8523604055) (lf 8523604055)) (node (lf 3506491) (lf 82465922400264) (lf 3506491) (lf 3506491))) (node (node (lf 30239724216359) (lf 7600770210677578252312) (lf 1125984577425588250) (lf 30239724216359)) (node (lf 57729259970569) (lf 7600896323561772761134) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749316948012) (lf 17247289364) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3178869) (lf 639588115316588556) (lf 3178869) (lf 3178869)))) (node (node (node (lf 909811796654784651) (lf 774708756708950046) (lf 78068681359374) (lf 909811796654784651)) (node (lf 11879686289) (lf 756690507761254428) (lf 107756703334438) (lf 11879686289)) (node (lf 1728595) (lf 1080963974583681078) (lf 1728595) (lf 1728595)) (node (lf 69827377979483) (lf 141300532297766) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14161240211) (lf 837769597188259894) (lf 115454224187412) (lf 14161240211)) (node (lf 1531963) (lf 8855355976573503766558) (lf 107759522054194) (lf 1531963)) (node (lf 5973401673) (lf 981897976518230094) (lf 5973401673) (lf 5973401673)) (node (lf 3490065) (lf 1157562557281550418) (lf 3490065) (lf 3490065))) (node (node (lf 8043618172539944263826) (lf 7895963147455695224848) (lf 891795194289471510) (lf 8043618172539944263826)) (node (lf 1548473) (lf 783720901484331052) (lf 1548473) (lf 1548473)) (node (lf 1990891) (lf 88520081440780) (lf 1990891) (lf 1990891)) (node (lf 3539273) (lf 3355738120) (lf 3539273) (lf 3539273))) (node (node (lf 57728185999369) (lf 7895963151853741735960) (lf 1125984577426145306) (lf 57728185999369)) (node (lf 1486237360290627659) (lf 7822347324439237607470) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 13503584176538449985582) (lf 134148203487252) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3391869) (lf 693631311784656908) (lf 3391869) (lf 3391869)))) (node (node (node (lf 774704907479523466) (lf 819747502097350696) (lf 909805197436993550) (lf 774704907479523466)) (node (lf 64324987412501) (lf 837755300919853084) (lf 1126008766681628710) (lf 64324987412501)) (node (lf 8043744303020015894674) (lf 8855392020763685584954) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 138004414546106) (lf 141303082745898) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 1252047979033116695) (lf 963872585778118714) (lf 1098986069003108372) (lf 1252047979033116695)) (node (lf 1126004373065261210) (lf 7379481348182792060968) (lf 1108019656671526962) (lf 1126004373065261210)) (node (lf 51133398278219) (lf 981902374833176662) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408159) (lf 76967156219912) (lf 3408159) (lf 3408159))) (node (node (lf 1302559) (lf 837748703984304144) (lf 9224281846451064619030) (lf 1302559)) (node (lf 46734412161093) (lf 7600977387255553949740) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621361844068098088) (lf 1157554856002420748) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3424597) (lf 127550328455176) (lf 3424597) (lf 3424597))) (node (node (lf 26941055131685) (lf 6715425574329711493144) (lf 115454224187428) (lf 26941055131685)) (node (lf 1679437) (lf 981880384332185646) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 1157559254720086038) (lf 16846332147) (lf 16846332147)) (node (lf 756694357259911184) (lf 882782497342275596) (lf 756694357259911184) (lf 756694357259911184))))) (node (node (node (node (lf 873787397950750854) (lf 810737553325326360) (lf 675618011981463566) (lf 873787397950750854)) (node (lf 25841409253391) (lf 7896107267041817853976) (lf 1107993268392067108) (lf 25841409253391)) (node (lf 44535523139655) (lf 1080962875072053300) (lf 44535523139655) (lf 44535523139655)) (node (lf 69827109511223) (lf 8657354788) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 96217938911371) (lf 1080958479508570156) (lf 1107970178647539732) (lf 96217938911371)) (node (lf 34638307581975) (lf 85770363666460) (lf 127550328553514) (lf 34638307581975)) (node (lf 1761367) (lf 927851482857455688) (lf 1761367) (lf 1761367)) (node (lf 115457138711704186634616894) (lf 1157554859760517188) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101165808427158) (lf 113260637421646) (lf 882787994900398102) (lf 101165808427158)) (node (lf 12684992669) (lf 837761898123837480) (lf 1126010965705211978) (lf 12684992669)) (node (lf 6241869901) (lf 141302814277665) (lf 6241869901) (lf 6241869901)) (node (lf 3506477) (lf 2818736136) (lf 3506477) (lf 3506477))) (node (node (lf 270367) (lf 7379400274593406222360) (lf 945840589646381082) (lf 270367)) (node (lf 127008023044231) (lf 810743598491795502) (lf 127008023044231) (lf 127008023044231)) (node (lf 7181262891) (lf 1157552657113350158) (lf 7181262891) (lf 7181262891)) (node (lf 3211631) (lf 107759522054152) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2751602697) (lf 783715955829489692) (lf 882783596853886990) (lf 2751602697)) (node (lf 7583703087) (lf 981868290106933272) (lf 1126027458379579428) (lf 7583703087)) (node (lf 13893157006) (lf 8855364996966898057270) (lf 13893157006) (lf 13893157006)) (node (lf 66528440393817) (lf 141303082745892) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 44531361882121) (lf 95668451393582) (lf 3355754516) (lf 44531361882121)) (node (lf 3825639449) (lf 6715425577628246376478) (lf 1098993765584617514) (lf 3825639449)) (node (lf 135804250415255) (lf 8855419052257054507084) (lf 135804250415255) (lf 135804250415255)) (node (lf 3449251) (lf 1157552661139882058) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558611) (lf 131954482593904) (lf 1098960780235423766) (lf 102814874558611)) (node (lf 12819292319) (lf 981877086199955496) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 17247387656) (lf 8523603999) (lf 8523603999)) (node (lf 3408193) (lf 1107967979624251400) (lf 3408193) (lf 3408193))) (node (node (lf 161631833489447) (lf 711652312061558808) (lf 1098962979258777626) (lf 161631833489447)) (node (lf 99135754527527676485861384) (lf 837765196524503086) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 131957302050988) (lf 17247387668) (lf 131957302050988) (lf 131957302050988)) (node (lf 3277175) (lf 76968230027276) (lf 3277175) (lf 3277175)))) (node (node (node (lf 42333143965709) (lf 837759151492251678) (lf 78072707891214) (lf 42333143965709)) (node (lf 16174686353) (lf 774704906270769180) (lf 7382384678) (lf 16174686353)) (node (lf 185823505580115) (lf 8855337977568157040698) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727731871803) (lf 141303082745894) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 5704458261) (lf 954863187500105782) (lf 107756703334420) (lf 5704458261)) (node (lf 34638576115755) (lf 954849990877544478) (lf 1044943972181000242) (lf 34638576115755)) (node (lf 8120901717) (lf 1080977168588996686) (lf 8120901717) (lf 8120901717)) (node (lf 3375385) (lf 1157560359734657128) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 774698309201002512) (lf 1098960780235522070) (lf 1286173)) (node (lf 1515697) (lf 7822230229749414133804) (lf 1515697) (lf 1515697)) (node (lf 1990819) (lf 1157509776025010188) (lf 1990819) (lf 1990819)) (node (lf 3293515) (lf 115454224138248) (lf 3293515) (lf 3293515))) (node (node (lf 15570698409) (lf 756688308737998872) (lf 108856349081636) (lf 15570698409)) (node (lf 120410416455883) (lf 927837188803641390) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856946225) (lf 141304022384660) (lf 62129856946225) (lf 62129856946225)) (node (lf 3506557) (lf 76969169682444) (lf 3506557) (lf 3506557)))) (node (node (node (lf 918828892453732493) (lf 927833893154439208) (lf 1107963581578461198) (lf 918828892453732493)) (node (lf 93091568025198314593222676) (lf 8043699236229295472668) (lf 1098993765584617510) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 963872583160873018) (lf 1744981) (lf 1744981)) (node (lf 68727732084829) (lf 141304022384682) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 118209782161559) (lf 102265521143866) (lf 111058056986644) (lf 118209782161559)) (node (lf 1548349) (lf 8855220874082240544808) (lf 891820485741428804) (lf 1548349)) (node (lf 52232909840411) (lf 1080981566769725526) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522847) (lf 76969169485832) (lf 3522847) (lf 3522847))) (node (node (lf 34636696838159) (lf 8043699229632225706000) (lf 1107967979624972310) (lf 34636696838159)) (node (lf 112163609419970) (lf 918828890037256236) (lf 112163609419970) (lf 112163609419970)) (node (lf 132506789159081) (lf 1157562552583929868) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408225) (lf 137447141064712) (lf 3408225) (lf 3408225))) (node (node (lf 59926403964965) (lf 7379517368183718068248) (lf 137447141097508) (lf 59926403964965)) (node (lf 42336231399437) (lf 1080959576402952238) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315731) (lf 141297579245594) (lf 16846315731) (lf 16846315731)) (node (lf 819744752043212816) (lf 882782497342308364) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 565257) (lf 900809545872900120) (lf 675618016813301774) (lf 565257)) (node (lf 61026049777679) (lf 900803496679899160) (lf 108859033698340) (lf 61026049777679)) (node (lf 43435743043599) (lf 7896044233139708969014) (lf 43435743043599) (lf 43435743043599)) (node (lf 1684415537923153974) (lf 8657453092) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 113810124955783) (lf 810743601377476654) (lf 3355738132) (lf 113810124955783)) (node (lf 93696104730989123407757334) (lf 6862945487022662680606) (lf 891820483057057834) (lf 93696104730989123407757334)) (node (lf 52232641470535) (lf 1080973870054113352) (lf 52232641470535) (lf 52232641470535)) (node (lf 1056895) (lf 1107993268392067105) (lf 1056895) (lf 1056895))) (node (node (lf 118759605141657) (lf 116559172304980) (lf 82470754353174) (lf 118759605141657)) (node (lf 4228341791) (lf 8855337967672552390696) (lf 9224480037820018114642) (lf 4228341791)) (node (lf 6241820701) (lf 76974471086088) (lf 6241820701) (lf 6241820701)) (node (lf 3309875) (lf 111055640625160) (lf 3309875) (lf 3309875))) (node (node (lf 1319071) (lf 6198817661073102192664) (lf 1125984577425555482) (lf 1319071)) (node (lf 8486466154191170060422) (lf 7822239238048180518958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 137454793089226) (lf 1157559254183215118) (lf 137454793089226) (lf 137454793089226)) (node (lf 3342703) (lf 1107994367903711240) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134926016521) (lf 900809546141335580) (lf 1125977980355772430) (lf 40134926016521)) (node (lf 3288670225) (lf 83571206193176) (lf 134148204118052) (lf 3288670225)) (node (lf 7583965263) (lf 954863185017077814) (lf 7583965263) (lf 7583965263)) (node (lf 66528306077785) (lf 141303753916452) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 82209907429036952849055752) (lf 918833290969448500) (lf 115454224154644) (lf 82209907429036952849055752)) (node (lf 8120639513) (lf 8855256897381701435422) (lf 135247849963562) (lf 8120639513)) (node (lf 135804116066455) (lf 1080976069211586636) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 1157560357721391178) (lf 3383707) (lf 3383707))) (node (node (lf 120409073885339) (lf 10939777148) (lf 882787994900447254) (lf 120409073885339)) (node (lf 516145) (lf 92367299215400) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 141301337702408) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522881) (lf 84665750994952) (lf 3522881) (lf 3522881))) (node (node (lf 22542605918217) (lf 6420223625954293252120) (lf 7748524308352129875994) (lf 22542605918217)) (node (lf 1044953874296258756) (lf 8855337970971087274030) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129856929871) (lf 141300532297748) (lf 62129856929871) (lf 62129856929871)) (node (lf 3449251) (lf 882782497342128140) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112709673787531) (lf 954852741804097566) (lf 909805195020877838) (lf 112709673787531)) (node (lf 168229171789875) (lf 783712105525526556) (lf 1044942872669356070) (lf 168229171789875)) (node (lf 118211795902611) (lf 8855355991966666555450) (lf 118211795902611) (lf 118211795902611)) (node (lf 67627146502203) (lf 141304022384678) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 5704687637) (lf 100066497855542) (lf 127550328553492) (lf 5704687637)) (node (lf 67623924949019) (lf 981871588641816606) (lf 1126008766681628722) (lf 67623924949019)) (node (lf 8120901657) (lf 963886876946251860) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 1157560360003092588) (lf 3522841) (lf 3522841))) (node (node (lf 85837127537679366701088780) (lf 8855220860888101011472) (lf 8707745990788493377558) (lf 85837127537679366701088780)) (node (lf 2105521) (lf 819749698637578284) (lf 2105521) (lf 2105521)) (node (lf 16577781959) (lf 141296639721484) (lf 16577781959) (lf 16577781959)) (node (lf 3490125) (lf 134148203511816) (lf 3490125) (lf 3490125))) (node (node (lf 32438747504683) (lf 6641611576436974796824) (lf 129749620146212) (lf 32438747504683)) (node (lf 120410282221707) (lf 8855392014166615818286) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722499121) (lf 141297310908438) (lf 62129722499121) (lf 62129722499121)) (node (lf 3408255) (lf 945832893064970252) (lf 3408255) (lf 3408255)))) (node (node (node (lf 43433863553039) (lf 92369916461096) (lf 82466190835732) (lf 43433863553039)) (node (lf 16376070325) (lf 8855364982673246896156) (lf 1108013059601661990) (lf 16376070325)) (node (lf 64327135158293) (lf 981886981670387770) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329366109) (lf 141301337702450) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6715326495144419672198) (lf 954873083104755784) (lf 1099008059235991572) (lf 6715326495144419672198)) (node (lf 8389107771) (lf 6863008542915004121128) (lf 1062957271581818948) (lf 8389107771)) (node (lf 67626072629275) (lf 1080983765390327898) (lf 67626072629275) (lf 67626072629275)) (node (lf 3227943) (lf 76973196017672) (lf 3227943) (lf 3227943))) (node (node (lf 86441664369572614550798358) (lf 981863891657768976) (lf 84664945770522) (lf 86441664369572614550798358)) (node (lf 47834058006599) (lf 927836089694666796) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108541313192) (lf 1157509776159227918) (lf 128108541313192) (lf 128108541313192)) (node (lf 3514795) (lf 7382319112) (lf 3514795) (lf 3514795))) (node (node (lf 90673421238059478307602444) (lf 7896026202248525037592) (lf 115454224252964) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 95665968349230) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727597867061) (lf 1157533966220705818) (lf 68727597867061) (lf 68727597867061)) (node (lf 927831143100301328) (lf 1098955282677383180) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 303125) (lf 963859940656201752) (lf 693632410759413774) (lf 303125)) (node (lf 11812593806) (lf 7896134288639582126104) (lf 111058056986660) (lf 11812593806)) (node (lf 61028197523471) (lf 837769594571014198) (lf 61028197523471) (lf 61028197523471)) (node (lf 135805189939383) (lf 107760797122596) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7600770206283894702214) (lf 918829992434565166) (lf 115454224138260) (lf 7600770206283894702214)) (node (lf 135252279746710) (lf 6862963501421172195358) (lf 1098986069003108394) (lf 135252279746710)) (node (lf 65426781003799) (lf 109959619510344) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105585) (lf 1157540566243360838) (lf 2105585) (lf 2105585))) (node (node (lf 50031738724379) (lf 117658683932758) (lf 82466727837718) (lf 50031738724379)) (node (lf 8523341879) (lf 918826691416653864) (lf 1126034055449444462) (lf 8523341879)) (node (lf 6376087639) (lf 17247141896) (lf 6376087639) (lf 6376087639)) (node (lf 3424565) (lf 134148203380744) (lf 3424565) (lf 3424565))) (node (node (lf 29140078370853) (lf 6715326495137909162008) (lf 945840589646413850) (lf 29140078370853)) (node (lf 40136939708425) (lf 819750797746552878) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722466349) (lf 141297579147284) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457393) (lf 1108013059601661960) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13624254603) (lf 89620667629596) (lf 909805195020779534) (lf 13624254603)) (node (lf 11879702697) (lf 6715326497336932417564) (lf 1126035154961088548) (lf 11879702697)) (node (lf 5436448785) (lf 963870384271835190) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445145505848) (lf 17247322150) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 96767761850510) (lf 1080962877555081268) (lf 135247849373716) (lf 96767761850510)) (node (lf 12416622761) (lf 8043618172535514284062) (lf 891820483057057842) (lf 12416622761)) (node (lf 1108004270018969750) (lf 8855401038958056620110) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3375377) (lf 141301337931858) (lf 3375377) (lf 3375377))) (node (node (lf 120409073901723) (lf 6715326490739862650896) (lf 82470754402326) (lf 120409073901723)) (node (lf 1564857) (lf 7527055302971760164908) (lf 1564857) (lf 1564857)) (node (lf 1925351) (lf 141303619682312) (lf 1925351) (lf 1925351)) (node (lf 3293511) (lf 84669777526792) (lf 3293511) (lf 3293511))) (node (node (lf 31338833174537) (lf 7379454317788934766616) (lf 9224281848650087874586) (lf 31338833174537)) (node (lf 127557845983428) (lf 7600977388355065577518) (lf 127557845983428) (lf 127557845983428)) (node (lf 61030076637231) (lf 141301337702420) (lf 61030076637231) (lf 61030076637231)) (node (lf 3219847) (lf 675616912335618060) (lf 3219847) (lf 3219847)))) (node (node (node (lf 95118293082253) (lf 774711505823563816) (lf 1098956382189010958) (lf 95118293082253)) (node (lf 33538661834789) (lf 7896026204447548293148) (lf 909835981346619430) (lf 33538661834789)) (node (lf 133605361377491) (lf 8043708259921224646714) (lf 133605361377491) (lf 133605361377491)) (node (lf 138004481663163) (lf 141300532297770) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 47832447000599) (lf 900822190994817082) (lf 135247849472020) (lf 47832447000599)) (node (lf 138001394393243) (lf 86869875327006) (lf 127550731649074) (lf 138001394393243)) (node (lf 14564368585) (lf 116556555026516) (lf 14564368585) (lf 14564368585)) (node (lf 3440925) (lf 141304022384750) (lf 3440925) (lf 3440925))) (node (node (lf 87971467575436) (lf 819734305072136208) (lf 9076689879462610255894) (lf 87971467575436)) (node (lf 1630403) (lf 837764097012875308) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 1157532865769537548) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277139) (lf 107756703236104) (lf 3277139) (lf 3277139))) (node (node (lf 1342130966160048171) (lf 7600842268271616311320) (lf 137447141064740) (lf 1342130966160048171)) (node (lf 8043708269824413548682) (lf 8855401021365870575662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140753663525040) (lf 1044923634303172630) (lf 140753663525040) (lf 140753663525040)) (node (lf 3539327) (lf 1098955282677268492) (lf 3539327) (lf 3539327)))) (node (node (node (lf 96216999387275) (lf 810742501865848876) (lf 945838390622994452) (lf 96216999387275)) (node (lf 31339772796967) (lf 8855401011470265925660) (lf 135247849963558) (lf 31339772796967)) (node (lf 119311307530437) (lf 1080966173606936634) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672121417788) (lf 141303619682354) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7896026205551422750854) (lf 109962102538312) (lf 693636808537489430) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 8855256902879259574312) (lf 9224281872839343685702) (lf 4094009373)) (node (lf 138003407855771) (lf 119855224127578) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522857) (lf 78068144259080) (lf 3522857) (lf 3522857))) (node (node (lf 105014032031895) (lf 1080943083862753296) (lf 891797393312612378) (lf 105014032031895)) (node (lf 179226167328839) (lf 981879285088993324) (lf 179226167328839) (lf 179226167328839)) (node (lf 8255283307) (lf 141296773939214) (lf 8255283307) (lf 8255283307)) (node (lf 3228003) (lf 111055640870920) (lf 3228003) (lf 3228003))) (node (node (lf 1062952877965025420) (lf 819738703387082776) (lf 134148203626532) (lf 1062952877965025420)) (node (lf 112713566560397) (lf 837768495193604148) (lf 112713566560397) (lf 112713566560397)) (node (lf 1675407238955171892) (lf 1157554856941944858) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 734172511369134104) (lf 9224254819355742208012) (lf 734172511369134104) (lf 734172511369134104)))))))
set_option maxRecDepth 524288 in
private def p34168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19361ac835700c602f2325c64b0c9a194c32b8d00960b1a7c5858b050aba2c22328c5ed2791192e3288c790c963212328c6510c8a31da39fc76b0e7d4d7e3bf86a526bd503e10781e2878f1a7c1e683c70b020f9c2d68e66a7f71a7c9fd540d8c06122a355c6ab0e15502e2c79409879a4e3c0f154078d561bf2a02c6fd06fe1d0635587408d731efc35c53c1a78206c29dec28b277a4edaa01c69f0ae215cc1cd81b306f606b439f876b0df550061cd839d06de3a629ffc69f0ac2158c62253fda7aa0dfa9fdc5610ac633aa9f5c0c5001d4f8e1bf845127ab1cf43adc7bf0eb54da63d6874a8cbb0d341a293690cba0b8c33353d380463a629cbc57d0a794dde2458c368de71aac3794c338b124d723afd34503b919763af865d27aa13949b4853906ae0d4c1a2821d27a6179c2f584871d020a6c73b8e7d1cfe396c738821108e64fac5ee860f17b11d7e32e93d50a0a13949b48357068a39dc619821d27a639f49958353068a17ac740829b1cb614f4108878127d61a9c3af939708a130ce34f93e298570d841ff83728cbb4da41a683450cba15049ee46a98b8216ec61746a38a820d843548451089e123c23786011856096438987150d461a9c37a878127ae365c619855326ee06ba619c69f06a60d1414d8ee109363a9c21393ef0c1a311c61985b78b6e14f2615c27d0516189477046a98a8214e43ad87610d461aa439e871704b2095c13e828b04b6180c77085570aa618947538ecd091e0df41cd839d18563a529fcc5f70bea095c9fbd3d9089d4fd63b58760a7c34f8429e53f38bf64fa629e844f27c31e049efc7930ebd30ae24583708cbb4f5428293690d3e0d4c1a293df0bce17ac32e829b185637ec7628ebf1d860a2c9f08e9f27d24fbc3168ebb0ae215cc1cd81b3035e1bd437d86a30d521c4c39f825506fa17dc3068c4ca7d31a7c1e785ad1d7a15f49e582d31cc54f86762828b1d7e0d141a9829b06c20d5c9f084270446363410b8e6305a62e429f0cec505160d141a9829b27d24f849f8ce8b002e34da9f7c69f189631142dc8c30a7d314e41ca8391005212f29f0c35706a60ecc69b8ebb03a618b40e08b00a7870ecc2b84c2b8a0a1a7c6158e0527863b542d683fd08023a5400e8d6aa7873b6c770857d27960b4c7354c2b8a0a4f841a2835305364fa427293c30d4e1e0429e8c2b27de3b4c2c18e68a7df1a7c2d693ed87fa1004748801d1ad130ae27293c30d4e1e0429e84e50d3e14e41ab8345043a4fac99585ad079e0ff42438e5d08e630aa9e1c7150ebe09549e1844ea7d71624108853d17462e7c3c0860d0d4e1d7c22853e99dba381c736858927cf0b4c9d253e58a7a1bd43df877ca7c30a2c70393e105a639b29f1c3fd0b594f861458ee11dba139434f93e1089e1d7c3b086a70d521e0438b825727c6320c63d85b50a794f8e34f85f70a7a32142da8c7ca7c311dc6e653dfa6d24f4a9eec2e30cc54f6e228825927b31d843b58716a7af085c0d853d5a6d217bc9e9d3750cc54f463df8712a79f06e40d753cd9dba105475453cb85164e9629e93a504b14f261a983450c42188c25a8298a78f4e6c2d653c588b6003a9e1c5f90bf631229e0c6f50d461c4c12c4c2b98562e5c2de8c34a77f1a7c29c8555077215e29dec1b127774ce438953b9851237a29dbc28b04b14ed63c0853ca7671ef437853afa75e4ec69d2853ca75f099412b53ad8b024e2a9d5d3410e954ea613393a78a7a095c9d2c78127471e4c38a53a1a68a07829cfc03b01414e762c7939b87ce4e2a9ccc5531db94e5e30893958c262fd29c9c61119a54e0601d9380a7234dbc1e653798a7a10543c1938d07992d1e34f9379168d4e3e384938d8ed61d3a9c5d36f07954e2638186a30dea06b29c0c027001d4cf6108933d26654dfe2c49346a6ef38d40dc8ecc96631a7c59c8b310b762bc29b7d3550e954da62a385910b2a4dd433293770a0a13941a28357043a15ec2a485470a7e4dbc6ff8e671da608449bf83cd0e9e1aa4384936905a639ea9bfc69f06a60d14206841b082a36447518027270a0e6476b84b31bc60a8414a8b9d0b722e8a9b7d3770a0a13941a28357043a15ec2a485470a7e4dbc3be877f0d461a9437a87050e964e241e5938b04224dfc9c0538ba6f2077a9c4c4e51cd20f2c1e683e707da103420d84151cba360472f802706e6114c1cc5387a6c21d229c2c4b10c414e0e1698258a7031a7c0d781b30ae63b2c0e08d3ca6ff09f4311937d9dba0a2c73e537b818a00a4259839901fe10b4048800ea6f31a7c2cf85a117dd4dde2bd8df91cc23acc108853d0efe1a9438281e305a639d25a3cb470b362d129bac34d068a0b8a9b9cdc5002634f29b8c69f17ca2fac2dc83cca6df15ec29e536d804a003a9b5c1ef1c654da6733932f1da54d9e01d800ea6cb14f41bf93638efa4d863df873ca6bf1c140f0535d8a7a4d0c0f1535b8f5a1c129acce031d6613cc75f5357a67a078a9aac6a526a71dfc29e5351882a3b6a9a7c1f307e62daa9a6c5490a8e4d2e259846ca693167c2d08cf8a68f4cbc9a2c53d26871c149a0c7ad0efd4cfe1d18d3ca67b06c499dc70326731efc37a5337882a0dfa99acde504223752999c2110b12078a998c4511cc54cbe10881e2a65b39941088ecaa65715f42c48e66a6533afc1088e4aa64f0d5c992c3530399) (ReplayFast.packedGroup 6 0x26441a1834506520cb40a4899f00ea1c7c6dc80691f6e50bc1b949919a8e00540088013014e4f44a3280711b651c7e4c889eb140a1c7c4f9499f930e267c4d0871f133936ce12282208bc71a7c2f14d47802a004400b8013014e50dca2393d128ca001c09480d9006200b4038947f134e351c1a183451b663edca3e94449b67029c9e8800700d201c406c8129288e50dc00a8011002e004ca32802d006251fc4d394351a8f09140098017002236cc6a48fb71a8e0d6c1839445829251144ec4db3848a01a46d981491b730f3c2164db387ce07940098017058e0c1c6d4938f1b660d6c6dd83ff1b6936ce6d983ff1b7151fe03b807515514f4616593d0a8fb0c9c7da89bd05123ec2a22d445285f137c29d53d1a88e04a40098011002a50bc053814327a20c1c122947b9b4636841ad547993b627a61e7842a93bf0ca419689e8934f269c03989dea8ef1cbc19d53438a7a4d0c0ef498b86520cb44c554758b961712a38c0e113e5515611f8220a88f06140098015210d2766a23853a937b267c03989d88e3b119c23485ef0a110c461ae83708253036403881970e3a04a20fbc68f030f515419d4155869e0cfc10d412983ee065c06c8031005a00bc03894710662055418889bf100626dc03b89c3030e049c0948988931f156c0ea498993b610ba188d47105970d040e54155a8e20cbc195831103ee0614016802f015606540098011059626244e789bd13761a5c17a81550dba1ab4397833b055a272a165d471067a09c4165498b931e286450189ef0d2e0bd40aa86dd0d5a1cbc19d82ad14290b2ea388331065e0cac1a2834103ee065c018802d015606540388013002200544c589e9059651ce26d853a93d327a450c42cb82ce0b2aa23c3b1085551161b083cf00d20dcc7db49db86be0e1400742cb83a6189416583b3085d0b2e016802f0026005c85882cb21d1262e0ca944713b6262ca22871f854e1c7aa38c19701b201c40c6546f8b2e1542a36c30d04e1189631285410c5151ae14490bea8d300f403354678bd61882a32c00727a1518e35a877893d31a5c4f789e904d6280aa17c03d1f5d4f460338fae83ef065c06c807103ee1c7619f818c88f74f4436543518d5e1ed20abc157052714dc36e87c90edd07de0cb810e83531434149418581b200c4016802f00e204640b481a903ee0cfc1a38351030a50bc0b089868527147c23d426b862609aa137c69b04de1c74356872f0f660cec149863ca8c30664032816288f71314224853708f6517e3b787c90ec91dd635987750a6d517619489a106220cb44cf89b30d2e09aaa24d21b093a489a0fbc169005a04640d494372892261c0cc81f7061a0582a2dc385005507de00a8011002e004c05680ab005a00c408c8169035250dca2489a3130e2674a2c82ef061e26644d881f7134a516c4d485fb0c12429aa2dc36b213151660cc81608e1f130c26d84df135626bc4d482b10bf21454a1f41f78a3216840fb83fb0e1e1d5e3bb8756a8af0a9c309833b0f16515639694538faa1f4aa28c3cf0a09513e3df86caa89b1a544d989b1135e0c8ca25c2fd0562510e2fb9442a893046406c80712883065c0c35221a45213cc910426b85e20a9c128833b288209aaa23c9d900ee27caa22c9d700ee27aa4c5c98b00ee2642a21c26f0676510638e87c90e5d50fe34d847d0eca1ab43b787b30a6e128431e543d85ae4a22a17c35101b250baa1dc5910b61043e06c810e9aa735546a9835aa873091418581f8a86f0364a15471f85f61c7aa1ac341067a50ce0fd8403213138e671c8e3b06b550c60cd94210a720d6aa17c2c3284d50b618582728e3f0944189871f04d506a60d48013002a424aa15c19b021d06160cb8184a85316442a849db940a01dc4ed54279532369e2718110952f2a5c16189a09b4b36946d3835a939b2734a118b1a9cb3396c72c835a9c7b38f471f835a95532aa4a11899a8eb71d6c36554258f261c1a6d4cda91b560d6a9c7c58f07924e3c0f054238336138c08a542183360452a0fc35d0aa150769b4875c8d7701f437b87ad0d75506e3ea872285970a54165541987860fe26d6c6bb0d4a1bdc0d6439186be0e42349c6970a561a4a3c5c6970d251c063e486dc8d9b1a742ed853386761e7c3d08732835306a40b4802d005e14cc14482ca8d4f1a6434e85a48a67004c86142cb81c61b3435386f9035d076e3d687c0835300bc107853303520b2c0ed46a18f321f543ac42818f7a1e2a0d4c02f005a05a410781a90512004c0088fb50e02047c299802f005a05a410781a9051e0a0414480ab0d411c36107938903bd1a860098011032a1a840ae86dd0d5a1cbc6d6833a8d43053c0538017002a146c28e86a10e1a47d42c781df258b4e3c1e5470d807e01a41ff840125891c06299802f041e076e9c481da8d43160c0ef87010d421e2c2d44533805e00b40b4820f03520a3c140828901560654009801105fe14cc0ae86dd0d5a1cbc19d80131b5914ce0b4802d005e083c0d48281051e0bfc00a8011032a02ac299833b0e5e1ab438681f70b06505e9f281aca82b1df429e471f8e3a1c7c35686af0e5e1b7c19d853302b906a60d480e328271be43c986cca8231a7c66a85bb199d4f265a38bc29617084410b8d8096130d641a2813b0a0e03140c446578d3e2fdc5f8859b1789194e1ab83450439)) (q (ReplayFast.packedGroup 6 0xdac2444a0d89ee3ab2505c23b088a1772501c2fd0d012736105869f136e16b42d78359069a280c4e68a0794c201940b249cd939a16646258c4d0d2a14e41ac835313fa278615b89e09407312c62685390be617d49bb49fd86061474320868113f31ecc4f7c7c90f8d279662589df89ae269c500420b93ca082c5818c4b056a273434a853906b20d4c4ef864109ae27824f2cc4b189a0d4c1a689dd8be617dc4ee49e39382258401989e1822e28024e0c35906ae27024efc69f188e08e44db85ad0b5e27342cc869506b20d5c3da86af0f3a177422289611383018c060420b86a60d3410585e9138d1cee3b5873a841727041a9834d0416277613d8bfa8417312c61384d30d3e311c22089cd0b32313434a8357068a17dc15886410f6a394c76d86af0f3a1774105821d1745270634f89b70b5e312c62688db11ba0d4c1a6834513ba4c9c2b685510bde50b45fd85f7137227024eec5e90aa215b499349cd8d3e311c625855f1606156c99349cb8d6a1b5a4e4c4751b9526de1a683530a8e26dc4e3c2710c0527167688eaf09e23aea4e1ce791cca0b5476849c185ca30824dfc11f137b193c70449b99dc639ac16a8e7e936f312c6268353069a09ec5fd85f7135f38d46e582631cfd26b67338d6703da38ba4d5cdcb003235aa4d3c53906b20d4c08b49a586b20d340b249a3818e003a4cdc34d068a197417346a58bde1a924ccc5870a7920667338ed30422393a402ceab082a3b7a3a0c2d527b51c76020814c8e1f4f940d846a58cc213fc32e43998dfa1d041be434386ae0d14013821a84df0a249e0426b896600ba0c2c1df0e0a1a943bf81848353031c020800e830b163c29e415783ca4d0a09ec13502c504a6195813d0315043e12281ca815b02b417b82f3149902b6524830114cd02ae264869b055a0c6c30880a7867618fc018c3510e6100be1af8398805b2acc03b8aa680570d140c5400d806200b401780ab015a06540388013002e00540c28129001a066401582a506a6029c0ab8997137e200c03a89c31336043c4e28a450986136c4e389cb01c206a44dd89c9057226e42fc943f0a2627944e0415780e2055415d80a700e2055c4de89a704d601cc07089dd15522782135c0a7057626f415f8353068e0a940ca89a3133a26bc34d826b152e043c4d484cf0bf209bc17c8999148a136c4d581a9287e26b428981371349043e1a9870e814f066406c82c3057a043c0538af901c22c5426e8110821f0b0c0cc80d9284d029e0cc8342805700340948031005a00bc05580ad032a029c0388013002e0054015810f132e26fc039816f00ea26dc4e188191b460c344028803033203644cd870f138a291426d89c701c206a44dd89c9065a278c1ad823d0e3a04d4a2d800e8e3b066438e816307ba0f3c035481981b226e440c8695139a512c4e54819937226fc4cd8819138a291426184db138e272c0d482b10bf22724a1f85131b72270240cc9bf0e1f137c5224149807a01aa015c00d033204a40c280d9006200b405580ad032a029c0388013002e004400a810f0e1e20644d1881700e605bc0b8807513ba282c11f89df061a05241ad8a4506520cb42618a19140627bc0708a0f09b2283450a860f13e628444f189d1026a003c1c6802a93a30c34a2c41498d3e284c50b83451a92367c6da8149007a2744035859d0806370a4efc9df28a91c3e006946d0e1d27d629b945f08f927ce34b850d0caa27ae29b89eb0d1d27c629b878b13d7514c3b649e3861a275e0cc813102c11c3e00a8017002602b4055802d001a043c0ca80710e1e05bc03a89d713d6130c29c84db09be369c4f989e3047e06644f889f714522894153869b0bf209ac1378a0705de357a4f8c0e113fa27d434d82b10bf206a4a1f89f90a2636e44f849f3943e278ca3849eb847e27ac4f98aa913c6066451089f714521a6c1358a0706120ca41ad8625145a183c6e64a2181c227f45228a010c4a18346e649f393c627cc1538a210d362c6451149eb93d62aa46d3c9ed01c2279c4f1c32d28a9275e03989e313ad27961e789d9080e016ca3c813122f9278e039816f032a278c34d82b113ca2c6617e944283ef0ac434d81f695530e04217470f802a005c00980ad015600b40188129001a043c0ca8071133a1c3ca2e94548e1f267406c819515522c6438789b096332674a268a4496271f4c3ea87c4934b51844d241f785e219540fb4a45833214ea087c199021d1c7638e850493371a6c4e5434381b2369a006c00d030a004c00b8011002a421c7d780a7007a51a4034834f068e50ca0abc07700ea266a006c129030a0364018802d005e02b40ca8013002200341a189bf15322914a108171098613845898b190a2e1a6c0ab4343801a04a40c280d9005a00bc05380710026004400a9423132e01cc4db83431f5d357e194835a8687005400980d92846265c8438d5f06860d1419689bb01c214ec26d89c69abf51a411e82209323179c2a8498b86d60ee2006c129030a00c401680ab032a01c40098011286e00344d1807302de27744c59454801b00344c88d5d867a09c2502c4df091505261228a04828f052400381469a8f0d744ec853b079e137c1b94a05861651ea4d0cd5d1abe0d6a4cfc5eb05391c7e1b58406801b511ca1b8129005a02ac0ca80a700e2004c00b8011002a4f44003800d1a8e) (ReplayFast.packedGroup 6 0x1f54390542d86b20d4c29c811285270a4c0ad5427893a33baa11c2b70c7a04349ecc7bb27a31ddc36a53bfa7564ee41ce932da65a39329dcce471cbe084475253ab9cba3a441088e42a6ef3a8475784151d953a1618e833a96af0c0c0ae4a038bee280a4efcb5713be3a141d18e8c952f39fc7298353068a379c14c8a9698531a7c30085470b5d2c7634f8b1d0aba30a258ec69f163a326252ec55f14b94d8e34f85710a7e16ba9afcdb30ed936e635886c481d314e41a980e9284136ce3ea86e49b4f1efc3d54da385ae4e926b5c5e50c42188c301848f04fa096c6afc44d27b2095265dcde31cf60d4c1a2829d1dae32de146816c9967155c3114ca7807a00aa62ec353068a0a6414d85e50aae312e25b8620988f153c3014b5793be0e9c5ab4bc59d463af424d8ed6957b1a7c55e8bc51a0d287e73d8ed706a60d1450f4c3f818225fa614c5631669309e74c83ed1d6d2c762af8b1c984328e43088a2c980b342434f8d070a720efc64f855d006a34e25fdcd090c2233d25e2c59f17152e8e5fb85bd19a92dce34f8357069a07e42d94abd8d3e2af25abc39f1d412c7e15b89fc96331a7c2bc8d05146a2cd464c8563007234e2581ce812772395255ec59b0b422e12554c35706a6072a29ac5350d3e32dc65e8aa90b3a23745b94ab386a60d341384aa98a6a2a9e717801f1b852a5e144816c94eb14d434f8cb7197a0d341ab820316e616744d64a618d6a1b2252ec0331a7129369b1853c948b198c29e82c726bd28a629c86030c1217a42444a25804a02fa511c35906ae01bc036803b017d28861ac83570181287e7278a1d85362866145816c942b1dec29e4a138cc63b424d5c53d27560f2229accbb0d3e32dc1a683450b6614d44d585ad0a7e1644a1c8573163e0b942af89c318b926ae29a8cbb197a301450885f71355284634f86030a8e16b23e6c6dd0f921b4229accbb197a14d42fb8a07180914d61ab83530f9a075429a8b1e8f9b1a7c2d980490b3232dc34a8357068a156c2d685910b261f3453a805f12e2065411d84450bba1e8c35986c7016601c4110842d178a01dc65347cd997a1a541a683450322147418186810f9e1acc371815b02320ba42848c5d023e32ca29ac69f0b66166465d8cbd196e1a5415a82390abe284402f8a750a3a0c0c4fe86810a6a1f342ee879f8d621e7a508ccbb0d3e32dc2af8239056a166434a853906b20d4c4b884450bba1e7435787b50c82135c08b8a1c940f0d4c1a68a018be609ea4f1c4d713f927860a781e50b3a01340378d6693bf34cc698839d1a71277632083af136f1ee43a2c7a10e89258606880cb14b9082e0448bf682db1a7c6238c4b189a25845ab859d02da082c76a85f717f60d4c1a6827a8dff1ad437f416d8d3e311c625816d184e15742698441189a1a5429c835906a617cc4b08b57046a16742ee879d0d5e1ed44f0864092c3082c46ec357069a07ea0b6c20b18961a7c6238c4d11ba05b4614859b12c230dc2fa8ed506e63a3c30085e91d7a11d46e149a58b7a3b4a4b0c539134a0ef42ad89b706ca1a7c623816d185210f4626859b0a32312c34a8353069a258402483fb0ea61d5435686b10f361f342ee833913ba1a024d2c9b704161a7c6238c4d02da30a42cd8c4b06ae0d4c1d989df1d9125860b68c2906b20d5c06089a512c126de4db85390772278c34f8c47189a05b4614859b04160d641a98dc3022e122450081031bc6031425980fa93c71a7c6238c4d02da30a42cd820b06b20d5c1a9834d068a009c0148389031a50c46f18c3f157a0374500416d8d3e14e40b689e306d60efc9df857293c71a7c623816d160626dc626853906b20d4c503859d13c62d5a503cc4d189630dc2fa869f188e05b4581855f04163b245088ed482db0d5c1a9898f02d92796061800e82db05b410589e51daa3b245038a11936e082c29c86010bca17a476b8ebd002e3a3c1d98ea30972126c61f4a07841605b44db836b002e3a3a4f2cc4b189a14e42f985f5186e0dac246416d84161a7c6238c4d0a72167450c8b5713822584503840b077e0124032855b14c2284c61b89e514223134181851d0d3e311c222823b032a312c34a835902d9284e62683030a3a1a7c623844504760654625869506b217d4267816d8c821ecc3da86ad0d5e1b74361877102b602cc29b811902da01c40158abc940f1a7c6238c4d0b3a2d5c50c8c4b0d2a14e41ac8353069a0d941b58c370bea133c28a93270ab619043d986ad0eca11f408b8a010196281a507c5cb1db526de625869f188e0d5c1a989b70ab6277e2af81d51605269634f8c47189a166c1058d67009e269453049cd808a003a4dbc20b18961a7c6238c4d142616742cd8b571852286450a8a0f08160124031806512c229840ca823b0a3a0c0c4db86c10d5a1b740ad815d13be273250ccc4b0a720d641a989e0942f01740074a15989630dc2678c4d0bea1a7c6238a130b3630a42ce8b5704161a541ab834d0c821ed435786c31382258411d8203136f01240318961032a26da509c20b1a7528462f9848c941f082c34f8c47189a0dac614859b1a75273608c820b18961a7c6238c4d0d2a14e41ac834d091a05842f98a610c8227f40a887b50b3a166c3578b5718521b0c205806312c208ec4dbc445016d082e4db8c4b0d3e14e42d6820b139a133c2698c37184e))) (q (q (ReplayFast.packedGroup 6 0x14e40748027146a12ec310943e981f0d341a282e4970b0ab418d833a940f0d4c1a28298933f025408c83c10d3e341c181851d1a0a1a541a9834d09f21da435b87c50cfa17cc1fac5f704ea303a0b5c4e51402036434f853906b20d4c1a285950cc217ac2f7829d097a05b467780df187d025650080d90d3e0d641a9834503122b6c0b58cfb023a3a1451a80db02da02547048595133e198204ac69f1a0e0d341a286430c9e02520b5ca0101b21a7c29c835906a630fc0b5869f068a280406c835903122b6c29c80dd01b633bc0b68a0707ea33742298507097a165430e8662940f1a7c0b58b85140e33741fac0cb1b3d05ae34f8345140203641ac818915b60d340b5811b18fe354c66e8e85146a032c1fa864305d13a1650080d92859354e34f8345140203641ac818915b6046c63f8b850a720d4c5038c3f822628d2503c69f068a280406c835903122b6c496892f0a72037406d8cef02da114c25e861f140d2d5e181851d0cfa1f2e4fc863c87eb1a7c68383030a3a06440418d050d2a0d641ab85f5099e19f43e387cb0f9e1ab435786b30ede1d9c371853708fa2d5c1fa8a75079e334421c8c3e970b0d341a2859505d1281e30e855094031a7c68383030a3a341434a8353069a3a1435687c7140e166450186811402303a503c0830d3e0d5c1a9834d068a080c5c28a07286e354c0f78d58a86f281c34f8083069a0d5c1018b8503e607d47094a078d3e3a1435687c71a0e0c0c28e8d050d2a280c3408a07181d50ce0298d66a66b16641ab834d008a07fc2048abd0a691d9634f835706b2020c060897f0f8e1d9436e8d07060614740c88d050d2a17d426786810b324cd45ab847d009e0d942058a74a66b1a7c29c835906a6032c08b8a349d0b1a7c0c880831a0a0d641ab86d10f663a1460789a7146a135c15b810b018225fc0198b350d2a0d5c1a9834d04f607542f9855b0c813a1634f8d050da2329c4d38a34994f0ac40c884d7019204224dec11d13792fc629c83be896312c414e496189061ec62f486008e5f030c369c03d001d1b1619d810b0e621ac63db86d2883b34fc0818dca81e70d6401d8ca681330d641a6812702c102561738c7e8107020c34f892d125e341404a8099001e030c20e8adb01e203cc0b68cef0c4a18447038e551d0219744cd8ee505ae31fa20ec69f1a0e0d3404a8083125e24b404c800f01860d640b08a8d0606269c51a841d0be6036468282b709ae064c34a835706a60d1435886ad0da21cbc3d9810b0c8218f42ad860b03a60a6c59a816d038a3a12358c69f1a0e0d3404a8083125e24b404c800f01860d640b08a8d060614744d38a35083a17cc062819300921a5436e87c702b619f408e86430a0e33ea04cc69f06b20d5c1a2803b007a1ac410d802b17e22b6c039897f00ae015429a85b3157a399c04c8e4e883b1a7c6838d050a720d641a9834d018a030c13a848b02c2303c66e89610bee372a04ac0830d3e269c51a892d125e0d4c1a68095083a1ac400787b104ea1a7c29c8353068a1b1414c860102da037c6778457097632cc25e47b18d3e303c3d8869f1a0e34142fb8a968f63180c362c69f0a720d4c1a285e50bd20a8425e94368d631a7c683834d068a00ec01e803f1afe197417485091b3631fc3278cfa883b025434f89a7146a0d641a9834500e2063420e8ada81331a7c1ab834500e2083c04c40958ca6374c34f933517e100c6018833a81071a7c04a80b1004a02145f88083266a374a041c69f012a269c51a80b101062b6c012853186a60d1420ec0db053205b2058c35906ae02fa04cc22317e10256a25869f12fe269c51a9435012a326401a80991a3634cc34f842f1a7a107c66840998d3e00949938d21287e154c2b84095a8961a7c4bf8353264e156c20e8071004a026466884390a622fc404a8adb016208cca1940b18d3e34144d38a35056e135c0c980490d2a0d4c1a280b30d861ac4357831d016114c634f8d05134e28d415b84d70326012434a8353068a08b405986c30d621abc18d80b18f6a05b431f860b0541026620e807128964c9c2ad869f134e28d44bf9435288a341415b84d70326012468386950a72025c04c8adb17e20c8411686b1016602c4298843f020614d40bd898b0dca337435b85f50f621902358c69f1a0a0adc0c98d070d2a0d4c36286b10e660cec1809433821e2e1220ec69f134e28d44bf944b286a14e41dc9433085e1a7c4bf8d05134e28d426b81930092341c34a8cd1289a2fc403b822d1b263624059841d082a1b146c586b107fe1dcc29a85190a6d51361ab8345043550d600180010d3e24b41ac835706a60d140148027031a074c56d8555286a15c467789db01ba334403a8d72a8971a7c4bf80030002269c51a8193009224b459a8033046e2c64a2586af0d8602dc058843900e233444ed9432a89700cc34f8d05056e135c0c986950a721b4c3da810b01b2511c1de855b0c7e182ca1f54478006000434f892d06b20d144ed802719a2346c0c6807515b5511634f897f0d3e269c51a8d1f06a60d5c34f803303962cd2a21c193021a02dc36987b70d8550fe34f853906a60d1425f82a1286f33bc06f816ca86b1a7c1ac8357071a0e2466880bf193225fc01a80751a3550ce34f835706b202fc4bf85390872110c21f8cd1193214d421583ff077150be10a8e508e43) (ReplayFast.packedGroup 6 0x152c2ca8601278a1412210c4210bce1992210c34d06b2058c1ab83450a6202b463c8421017a00ac4b38ac1023a35dc03982210a4110860568c79069a0d640b18531012a14e41a983450842382435b8df909e237ec2998113031237445048ac101b603740b684b118e11ade1af842707be0f9429f85470b260e54300836b081510860388c850606147463c85f306ea020c34a8359068a047456081890a661b74763867d09e613ac3e28eb90d6e109c3ac8c65086e108236ec4f51aca05446df453386be03142f4934a815b1c7c05682d705b2396a298ca91150e29a4327871f015b39bc1698e82812b17cc1ac8357069a0d1404a816307b2010c05681ff05c625241fa86ef0a621484047896d069a0d5c0ff834505c625241fa892f0a66258436e4531869a0d14171835902c6020c298898318ca16f46b4897f1c05260e1a6835902c60d14171853101061c7c08f8ccb0b7a35a44bfc1511b8914c60418a9114f22a1c53485bd0a611bbe1a6834505c6010c4a483f500e2024404985210dde25b65488a43150e29a43278959824238224a4c5090a0a16442f786628ddf0d341a282e30b321bbc1fa892e8ddf064434a8c8518f22b0428e83030d021494190811d0fa205e435ac6b50ddd24be3b3871f9be2382416a8df28a6731e4560811d1bf237ec2788e08815b0f64021834d06b202540b185f306be1a7c1a285330a7e151c300892f0b3216cc2c884070e3e14241748961072a020404880930a4202b44a489591ac235646a78d6503ae13cc63c495981061a5429c835906a6045c0268983130a25b449d855d09a62c7a4a4cb8b154a2e044de8b60925f010c1ac835708120304250453380860d341ac81630cf6102429a84a1157a14cc040807f14ae020c76985bd14f119ee34f85ae87b30d341ac809502c61a7c1ab8345017a1abc02384a107ae0f4c1ec82210f3616bc33d479b869a0d640b180830f362a442ce8a4e8f370d640158357017a020c3cd859d130a2fdc66a804d00ee35123cdc08316ee2d245528b810b7a0474701467b86ae0d141108359017a399c6b38d911da608544ac8a57009a2d22250c69f0a6a16cc55e84a08a6737fc6b381511b8502b6041869506ae0d4c5478a91127a293c5348a43015a0654222823b0b3a0c5c2998a470cf61f1c356879b131e177233dca910d2a1a0433d85110c86142454345338abe0ad429985dc8f9b020c641855f161d1d9e08f811b15ad1d962f28cb28dbb101c1ab834d16e6080a357c357069a07e2290c52114ad15b672b8def1c7e192c16c81e08a63193c76f452197ee2fac4df8bb08a3f047c704409581061a7c1ac8357069a0d1499a8045008202f40b280950a6a10f42508a110b6650e42d6853f0a8e1644216822105ca15cc62e816d0c46147c0ca823b0a42013c6ab8d5b051635b2290c083151e2a445348a4714f2295c15682f70626157c2de86cc8a3f020c4c1894912b2157c0d38e4c89430d5c1a68d6703fe11f623e893d00a6253a23ec04f00a2293a04ac34d06b201141ab8041017a4cd408c869f0812025438f8c3f06be14fc2168394883b3934767828b1cf10256204840712c20d341ac81650be60d7c29c8353068a182461483710c0250e41d985e7022e140c1728095083a34246708983167228e428e830309a2032c01982b3012d10761ac83530a72045c04186950942135c15b841d130a11f44a444a181061a5451389cf1476133c15a847d8abe27f220ec08314ba2cbc5938b3b161e193c0658dce812b020c5478a47127a29744ca40838d3e0d641a68083012a059454643f58b22199a04ac0830d3e0d641ab8353069a0d1450080d9018250c44bf8a35012a14d40278d1902063522057c5b3157a359a04ac69f1a0a0d341a98d07012a0fd404a869f06ae0d141a6835314020364a18841d146902560418095080e10242cc869f1a0a0d5c1a2834d06a6280406c9431146a0adc26b8359018225fc68383030a3a064434a85390be6258434087c70d5a1dbc3d9863d0c1612f4677849f0942359469b80af0a6d05ae6fc83f31a9d025e0c8809681d3133c0c882b70196025e08687cd02b1025604a869f012e33ec2808a0101b20d5c1a9834d068a50c451a80e9161214c456d40e98d3e0d5c1ac8083018225fc074804b1a3103a634f8095023205ac66e80e91a0a0d5c1a2834d06a6280406c9431146a0adc26b8359010603044bf809719f613f42808d07060614740c88695020600cc0ac8b350dba1ab43d993270ab6190431f85f30c1617c20b5c69f1a0a0d5c1a2834d06a6280406c9431146a0adc26b8359010603044bf8d07060614740c886950a7217d4065876502b21ab436f86d10f661abc08686410ece00d42ad847d19320d941df40e98d3e0d5c1a2834d06a6280406c9431146a0d6404180c112fe025404b8cfb09fa0114496892f0a72003c0b5851f00662cd499394350ada12ec0748cef01ba2b6a28fc69f06ae0d6404180c112fe280406c85391a32511c027898b14e905ae34f8357068a0d341a980d9286228d41ac8083018225fc29c8c99163200d4a1a8d370976509c6994097812a011450080d90d3e24b4497853906b20d140b585210a4a147c6688adb19de063404b8427134612ea0b5c69f1a0e05ac63f864f133d05ae0b58c0e987f07e42d740e981b20d141ac818d0d3e)) (q (ReplayFast.packedGroup 6 0x1ace2fc86b28ddf17b49c243af89ae111411d81950aba00d405b83af0d931b2439c87468dc7021449b893906b214e41a9834d022e058451d803d001e031c502827519c6034460846b7818e1b4a359c27b1821143e6e0827b04d23042277c0851a1214e41a9834d04f61234098cc110bf2338a07ec4fd097102561ab8359017e26141a2842f043633540418bf70b7a33545fb80771b25021e3bb86c6810b342404186950be604c42ad8095134e28ec0c982b709ae19043da87b70d861e7407e8049010a02c44c2823b088a176c05b8035193e021c66a944d09dd021e1c2842e810b03f40248d090be602544d38a3b056e04c42ad869509ae19043da87b70f3a1b0c0c9808300e2054c4c28085010e2fdc66a822f086e16f42ed41538476111405940fd9a1217cc4d38a3b056e04c42ad869509ae19043da87b70d86064c041835906a60d340b28a911442261411d844501fa01c405980b5009a00cc5c5810f167503f604180951442261411d86951a1217cc4d38a3b056e04c42ad84d70c821ed43db879d088a176c1ab834501fa054c014842f04462e8a277c5bd17ed054e0a980a91ae2040c6b941539a92040c6a640fd944226140418445069a0d640b28a911a1217cc4d38a3b056e04c42ad869509ae19043dd87770daa1ed43db877103260d1468d8d191a3e042c0a980d90a6e06340b88ade812b04c42ad85f31a121a541ac853906a6045c51d80fd0a1e036449784ef0772025451d893712720d6429c834d0e5e058454880cb19c6122406284b3001e03cc07c44ef9a120d641a98539022e28ec26b82b70be604c42ad86950c821eec3bb86d50326143c06c810b01fa1ed43db87710f661f243a98357069a0d944b086b306d632f4277816501822a444c28ca70066013c6088b3b287202ba277c083087a24dc49c869506b20d34024872f02c22a4428d853707f20f042828d0109d213bc6fd46b392721a542f981310ab60d641a98539022e28ec684850f01b224bc1a68ce306e6032c548816102ca016c35b450f81fa04c428783b30af32acc514450f81fa0d641a98539022e28ec1dc89610ddd13ae2a9862088431794310420b86a60d1437140fd9a1217cc1ac83530a72045c51d82b70262156c34a84d70c821eec3bb86d50f6a1edc398869f068a327c2bc85710aa615540878b8b26c60a6c50f8c4d157a32f407e84bf0d6503f66268083046a342451d84d7056e064c49b89390d2a0d6429c835701b2042c01a8985018202fc02b8061001e2a4406282ff09722e1410580fc8263342449b893901060d6429c8353069a13ac0b08165007a1d9408b8a3b0262327c2ae8dc11a72040c4f28de0826334241ac83530a72045c51d84d7056e1d941a684eb02ca01240b0803d0be624dc49c80830d2a0efc1de836512c2003c04c813101862b7c68084210c1617942ab863d0c0218843d9836b07021f2465e8cd50ea610f428794188ecb269c51d8d0901060d6429c83570f8e327c99383bd1676009c52e80bf130913ae684808306b20d5c4d38a3b09d60304993898514ba2cea275c4eb134e28ec0008a9106b214e41ab87650f8e327c1de87cb004e02fc03447c7934e28ec3b283651a120adc2f980830d2a0d641ab855d0f8e370401a8103130a28946f0476586b214e41ab83bf180a327c4c289df004e02fa275cd09126e24e404183590a720d5c1a984eb022e0efc51d8c9f180a15744ef89851b821d9469c8095017e040c01d93eb1bc11d9629c84890eca338a275c4eb193e020c684855d06b214e41a981171a7228ec01c9327167513ae4b08365152206442f98d09126e24e4041869506b214e41a98117077a28ec04a82b709ae01243e58cbd144610f428d93271676157c52e8dc11a723aec320898502061ecc3da80551bc21f243db800f0ea61dc406183f90a6e37f41e084eb0a0a34023e5c96106d60ffc67186010196179c6df8dcf1b76140c2788d008f8f11042ae84d313b91b8e14e86e28ecb370474684751d751bbe29c84bb140e313431286b28dc71acc626467b83de38b2210cd090a720d4c1a284bd053a33d40b6861101c237a204ac421012a0d7c33d86b781861ab400740af8d3e02bc29a46ad86a60d341388c468cf719ec62e816c8cf71abc13e87650d5a258433d8535157a1adc33dc4070816164c33d46b78d3e16cc65d46ad84fa1d941ac83530a72044c1a681650d5e17cc04184bd0f961acc371859d0d5a2a3c35b8a808dc72e245bd86b78c221ada356c27d0eca14e425e85f30d5e0d341ac816506a6044c3e586b30326108408c835f0d3e1a5435687c519e6032c06f8ce11bc612242d9867b06d614fc1cb46b397f61adc67a46ad89ae0aac0c980830d2a14e43e2851d06061bbc06586810aba1f1c3e786ad0d661ecc371863d02b618445bd8cd7192a0134029848914420dac4b847cb81061a544ea8995147228ec5168c2106021474156859d09921f2c34049678bca35ac2378600925f064c15b84d702124f6432047c58a3a0c0c34081590ecf1f3c38fc7770dc51bbe15b89e28dbb1a7c2aa85728d6f037c6f445338d3e14fc2aa85af0a6510869ba84208a67394472685cb1c9d14c62988a8714d2048452145318ece2b0408e8c788963380c2e58dfc884302541af84210962141c05685e911e24f1430044b1884202541af85e70cc6) (q (ReplayFast.packedGroup 6 0x150429f869f06ae0d340ff85ad07ce101c49c87d30cc6198416384e5258a07823e9c1e507b2163c3e98041069a0d14174835902c61a7c29f835703fe16b41f381e507b2163c4bf874f0ed61c240f089830032353c16c8d6e9307367c16c8dce92ff0f04284858f07960f244b8851f8a3e25ce2e085bd0105147e34f85210b722eac52a86550a3d25c670184f71dbd15b62b6821112db380c16c8ede92730f642c783c106ae0d1402382211b261e6c6cd893907960f2427884151b1a36244b085550aae35fc6cc876504221a0c5fa493987b2163c9b747d3840a06123e5c357068a364c6bb8d9b082a13dc6c485570446366434180830b7a2faa3e3cd6f0a7e1a7c2d784091db20fcc3ca46d78d3e2b3456585bb15551b563238ca487b314fc34f83d90dae399c2d683fd07ce398473485870daa360420d89aa8f37150429f86630282198236ace3f069a0d6436a804102c637c434f853f0dae399c2d683d907fa3984734858707ce0d5c1a2865d043a39bc174850909ee0f2c3a487bf0e7a1e6c3418e6d0aa6155c7328e5f085210541bd8cc50aba331a3cdc0410106148429885bd0122332a3a3c58b27151b8e6588caf0b3a2daa36bc3570daa0d342cc81ff07b2150429f835906a60d1473486e3008601146c082211be2058c3e3874707ae19843cd8e6f0d0639b42ab8e3d1cbe107c36b47479b020d5c1ac80bd069a16640ff869f09421f2c72f841f0f2a2d1c2dd874728211f2e34f835706a60d341a285551cca38f469581d30b962c2c0e08aee8f8f010c2a183d3085e0e0c1b746e39cd20d5c1a6859903fe35642a18e6108120fcc1b786e30f2a0e0c21447958a6a1a7c3728ca28dc739a437184151cca1bbc72f46e58b722d9c2ce8ca48dab0f641ab8353069a0d1401f803b1cc23604734842d0442106c3728e670ed2172c73285530da91da6079869f179a2b2c667807312e6015c02a8ca30e8f16845ba46e58a7e1a7c363c4030b590f661ec803b1b0200fc73086c71cca397434f853906ae0d14734842d0442106c3728e5f076e0e74398cbb3191e16ec64546e586ae00ec1a2822106a60d342ab86d59c7a1b5473643d98d8e399472e853f0d3e0d5c1a9834d068a35641ec8e61080e0fbc2d685351cce07fc37285571cd238f410e8e6d0b962f043418b0b1cde010432e46e59cca397434f85391cbe0edc1ce8c8916c6167464346e38d3e14fc2d68e670a6a0d5c1a28e690b96170410e8bc087b31b1c732800106b20d5c1a9834d068a010c0228d8102c61b943718e690442107c72f85571c7a39b4585865d1cde1a0c5fa83d90c5a39aa372c34d06b201140b18357008602f42a0853f0d3e0f4c1ee85ad0cc207fc73784a11cd210bc34185571cd91b8e6f88357068a39a41108e3f0daf0d64015834d068a2c2c32e8aab14a60ba408d8ba68d8f39741ab8353069a0d142aa8553043a39a472f8e3d1cda1b546ac86d71cc2010c0228d81085e2c2c32e841f0d8d1b5e34f83c1082a0fbc2148407194614d42dd8bbe8dab39a401f803b007a39842168d811616197420d86c797a61a0c73744f98d2e1b3c36b87d50e721f4c3b487790d2213e420885368d7f00d4119804d2885177634e82390ac21772359c5870b8a0f249c687948d032e7c9ca8be08a1f093c05f433982f21b943ea86bf0db602cc19c815a89d71a742ed422f845e17620b2c19902c91176181867e886736cc36740ef81de0af404a43fb86ce10ec1fd43df831e10cc03c853726be05ea0b0c19105fe01340ae41158d3214542fd86808227099413490d0815f00fc1ef409589ba044a042c0af010a0d4c1a68539022a12346718d090d660d641a98539022e28ec0428115091a338c04a893712720d3469f8dcb0196040c5488de702c20094397440b8bd6198a098cecb04223932057c35906ae0d340608985026202bc20581fe815f32f45c58051015d102e5b9813186ae045434f834d080e102c2c98c3e822b025403880830d2a0d6429c835706a60d34287855b0dde045401d80410086058c54881910182261411d84450416166450587a30eee1b1c05a8153009e32f40988117147600d40658c9f1316338a105c357069a07fc20484a08263025408a803b1a9202146e58041069a0d640b18a910a1e1bbc684853906ae0d4c06081171a3e261451d8033006a013c0268b3b193e32f45c5898b287204c208ac095010a24dc49c83590a720d4c1a6820b001e009408a8a3b04ea2a5c22e8c1104ce375c0818d2e87330e640d7445d86b20d4c04a80250a72045451d850f0dde156c68483450532313422e80df19ea12ec25f85530ca1117626b82b703261a540848dd71ba61b5414587770f7618fa105c45d0a1e021468483590a720d4c1a68dcb022e28ec105873088bb000c28783590a720d4c1a68747022e28ec1058ce301962a4437181648417021429c848b08ba115c06284eb04151d1e287808512721a7c1ac853906a60dc42b8848b0aa6115c062820b022628ea1fac94907e91bbe34f8555278513be2ab86ee812b02543a3850f076602141ac853906a60d3413d811709de12346088a3b0f8e372a287cd0901060d5c1a9850f0abe075459d47c781a2338a3a3cd090106327c2ae87470a1f02147668e2d06a60d342874747812a1a7c3a347659b2e363c3168d988e8f15542b8473199c6) (ReplayFast.packedGroup 6 0x2ec2015c35700fe01c41a2822107b214fc34f8359069a0ba402c85af008e00fc05e816300560f4c1ee84a1011e024c10a80ad027900ae1a68359007e058c0388357017a0d14174802b04421a7c36b83d70f8e085428f8521041625545298ba712ca01346b747c7869a0d640b18e0312da1b545248a9f023a2d7236bc34d06b2058c0388357017a0d14174802b04421a7c250808f0c970854105847d179a2f444aa89e114a511f62dc895700ea2ab2105cb450b722d02047c34d06b2058c4b68d690daa2d64524804f1295011e29f869f00b216bc1a6834505d20d5c03f8071044202041ec8df9085a3acc75c80471d62085423e82d9168e016c5d2405980fe01c429f869f06ae0d3402c842d007e0f4c10540598f8e0d341a282e906b201fc038802b06ae08841ec8059007e058c32585210f96147c36b8bd11796023c5d347cb9dbe25b4372451f8a421a7c28f85b917c9192e3e381e5069a0d14174807f07b2085476f896d0c964e8202cc34d068a0ba41ab807f00e2088404083d91d66011c02c847c8f8f14fc34f8357069a14241eb803f041716b40ff413d975629445d789e112a5024e1ac80710056024c1078b3f16862a7459e8b47024237fa049ce57012637ba040c07f00e20f6429f869f06ae0d141e0808104421f2c01e879b027a082c2d789590ada1b5410a87c717a62f443238bca8adb258c5bb420b8f9600f41ec858f0a7e1a7c1ab834d03fe16b41f389ab03ca01fc1ec858f0ada05061079342827b01fc038835706b21f2c01e80bd0f360d141e0822101020f6429f869f069a04f40a087d30b5e082c4ac89630daa1f1c4b28215174d25960eb864917a1258e1e084090d3e2d9c5ba8b410b7606124acc7cb007a0f0429f869f0b5e10241ab807f00e20d1411083d9083615b40c286d5041e2cfa3e9c7cb09ca00f41ec858f0a7e1a7c1ab834d278e07fa3e5c07f01020f642c785410a7e14c432e86630cc20b1c272856d079a1d3c3b58709285e078a2b6c41b1ca114c61ab8071068a08841e0834d05d21424298856d174e317c10a89708adb0f04284835900e200ac20d8971157e01e45d44531878214241ac8071005625b410a841b0dae2f4c5e88bcb011f19244ac407f87b214fc34f8359069a0d1403f80810ada00ec02080430122058c6b08df91c92197417485091d721f2c29882d90b5e3ac40f9808e8f9715b4021834d03ca010403f80811bf20f641a282e90a123ae432582d9274115b603f808107b2150429f869f06b20d5c1a683451b1600fc02283d307ba02f46a281631aee16b433081ff1b22366c17484a103e6024e16c808f9306191c5af4081881a0f642a1853f0d3e0f04216803b00820204048809308520e0c2b685af0812023c1b7865d1c86355c727853307de07cc5b6456d87b2163c1e0853f0d3e0d5c1a681e503fe16b41f383c90e9e1dac38481e103be0b1c1fa89490ad9023e1e0834d06b2058c10584090d3e0d1417485090f96023c3e9896512c6298c62b89e118b525961e0898509ee24e23e9c69f12c9023e3e583c10812075c0478bc30c92262a3e5c3c10a121f2c4c2893909ee260a3e5c3c10a1210244c7898a811f0f044c282d9127101fe1ec85410a7e1a7c03f808f0076010c6b087d30b5e3ac42c181f30f951f4e02183d90a8214fc0f28eb30b121f2e52280431d6601041a683590076058c1ec8357068a0ba410e847d9bf23ae416c850908fa392410886e59752191c5d7447d810614842de8c64811f01fc1ec85410a7e1a7c1ac8357069a0d141108d931b1600fc02280bd1a8a058c04785af1b2207cc23e87cb0cc20f5c25086e516d91f2e6bb834d068a366c17482d9167a2d842e08b5a88fb1a7c23e8b470b8216ec5ba408f869a00fc6a2853f0d3e0d5c0ff85ad07fa00746c3407f87b2150429f869f0782163c3e985af0f9600ec020840900fe198c33082c709ca023c29a83cb0e9e1dac38481e103c61b542e085bb19451b566b481f31da5023e1a6835902c60d5c1a2821d0a7e1a7c2d7818507820f6404786d512de502c5a385b91ace014c52a496f8d3e17042dd941114ee1684a1946d58a7e1a7c2d7835906ae0304105408f8b1e1a7c0f087090ed61d3c1e6808f0b7217045a241859ad20fcc769408f81062af44d28b4880ff0d341ac803b0082058c29f869f0b5e0f0420483d9068a0ba4284896f0a6a267c4b886d50a3e170403f808f03091b5629f869f0b5e0f0420485350daa1f1a4cfc5350d3e32bc62a8ca10b7225b24b7c3c10a120d341ac81630d3e24e44c282d909ee317c6398a6518f22d742dc80531ad106161e0834d06b2058c1058409068a0ba428481851316263c4b786470caa316a4b7c69f195e29bc65889e112dd263e5ac865516d5262e1e08509081235bc7048ed9269e07cc5ac8121154106161e08509069a0d640b184090d3e24e40c2898505b213dc4b2cc7314ca31dc4f08964930b05ac6ff41858b1e06124c1cb5d0c922dfa49ccd6f07e63b623e5c53f0fa60f642a08357069a0d141108d93127200f49ee83d90fa60d5c1e083450442364c49c803d1aee0d343e549398a7e1a7c2d78d91078235fc2048d45042207cc1f98b3e8fa7150429f834d068a1f4c01e93dd0fa600ec01e8d7707820f641a683450f970ba42848d9b0f960b6427b8c5e8fa707941ec858f0782))))) (q (q (q (ReplayFast.packedGroup 6 0x10dc4b184231ca21a0c4b98c64886f1a7c5d38bb1175a2eac5c8860f0b723b72211c34506a60a6c34f869512c608441038e7d051605b460d8c130d0a10dc2ed86a10845284672b808f142110761a28353053604c420e8b9094530d341a282e906ae366c6c982211b1e35dc2a98a2785b235fc6cc8b0b0d062ec2512d3e108a1280634f8a0127fe308c2af8c2494473b446fe858d05b24d5a50fc02527d52876581828b052a375a508cee5277a3a0a500c69f15fe2c042ae8af892ab4f940d74093812639bc7348e610d3e0d5c1a2821d1402154c2ab8e651cbe10a420a93270a6625544c14a099baa1a7c1ab8353069a0d1472c8a07051205b43548b94940339a44dece6d0d06267e7368357068a0d4c1a68e3d143a39624a5c545001d1d2e61c8afd0abe30ea33dc025131d024e049874b1b163acc34f8357068a087472482111296154c2ab8eaf264e14cc33d8ae715de1574578494b9d6639241088357068a087475c802b1d6e1a0c0418bf5130a15544a58eae930b14e41a98345085225fc25f82a10d011d2e049874b0aa6155c214899f137a26124f1cbab0c922fba4f0c58f17a62f443248647281126160158357068a08742ab842912fe154c2c7834d05ca14cc4c289a513ba260c20a8e471bb639cc16a826e93bb10a49bb8e7905aa2e9a4dec5530aae267c2c789bc92ab25542dd8b23199a158c64549cf96462c942ae8b10937f2c7459c49bd811e154c098802b06ae0d1410e897f0aae1a7c1a682e5264e14cc4d2821112e639044aa82d50b7631824d2ce511bca39f416a89a385124e924cfc357068a087434f8d9b1b26363c6bf8d89161610545e98bd1179a192428fc5cb0a3e36424ccc6830b8d263e061802b0a8a150c00749859da220144c1c69f179e2f342ae8bb292cb3b2c6f08e790d0632da4aacb1d19a51d2e0498955005614e41ab8353068a08743a589650aaa10a44bf84bf0542260c4c286818d02263c307860d1731263e340816d0c222f8a4c2c353068a00ac4bf82a1279a2c0c5ca498386a60d140158357043a25fc1508539097e258c9dc834d068a0b944c1821112e61a0c72082d518c9260e7288e7d1bca0a2c16a84a3182d25fe012817d014925963a5896512fe260c1ab8345043a0d4c1a682e505362614341898b8106252c5fa49859ca239f414582d51721260e1ab8345043a1d2c4b2897f1dba1a7c1a9834d068a0b9414d8e8105aa2ec45d58b910b72172c28f84a092ff3b3c765868312e11e3e3df878e92e30d4c1a2829b083a05b24b7c76b07ce1d3c1e4496592c604c41a2874b06a60d34172829b264e25947288e410d060b543e649658d3e084473e828b05aa306c60e855f15ed258e76e8959842239524abd40503611d2e76f8e5704223b9472b874b1d0525561ab83451b3610b46c98d9904421a0c4a98b0b1afd254e0418bf517a610546c485551b1e252e2af932715e91f4e2ae8b2a8f9700ac2a185410a72031c236814d02fa12fa3e3cee11d8a258474c479b99ce1924674474b8b1e0a2c38746e58f0a14f236bc6130cb519ee75781c11a69195e247837e8c97340c5998563192d14ce29c83bc8a3f14fc34f85ad0b5e0f9c0f2938e8943393c76b828b1cf50f760b68c190c8e307a1ecc6550c9e02121acc67b1d91024e1ab834d068a0ba4284809306b239bc7308df109ee39a41ec8557043a128473643d99cd2398472f8429082a0f1e09e8ccb0c9233221acc509069a0d1417483591d7237e416c86530dca011a1acc34d068a0ba429f869f06ae163c1ec83590a120d341a282e90d3e0d5c1e385550aae087402387cb0d063b5c7678e070b960b641ee43c786b2163c2848429078e4d72258ced3082a3a8a1e3c34d068a0ba41ab896d05b237fc6fb8415078e12c42a9821d1c0e1286341804686b3163c1a6834505d214fc34f835706b23b641ecc5ad0b5e0f9ca3081e503be1c243b5874f043a25fa1accedf0b1e0d341a282e90d3e0d5c1ac81e30e121dac3a783d90aaa3b4410e85cb17550f6634f8429100a318c630859b07910d6676f8e090a121a7c1ac8357068a0f642aa85571da2087477285cb17ca020c5f681210c1a183c5568bdf173a03d40c443d99dbe14e41ab8345085220141e385cb1da2154c10e8ee5179e2f4c5e5860d0c1e04845e48b95155603d425f43c78b1e1a7c2e286b3199e1e3c2d087bf0e06077a0abc1570b5d024e29f80931cde39846f884f71cd225cc1e3874b0f5a1dfc73489991cc1024e102834d068a0ba429f869f07b2163c04985ad0b5e0f9ca30936f12fd0f66759812984223922049c509069a0d14174869f0126023c09483d9042225cc09e84290a6637bc1eec4f718e50f6634f8ed312e22d74639859d18ed0f5e2a1836e827b317c632864718c504a64b682d9042237ba049c58f03ca02b49d0408f9dbe02061088e5680ff163c4d5405987da37d2015c5410a7e1a7c1ac8357069a0d141ec807f00e2088401586630cc21e6c0948059007e0f741eb80bd02c616b40ff84a10c961a7c29f85410056198402c83d70b5a00fc33182c707b23b4c36a858327410166015879b0cba0204724402b86ae01fc0388345044202041ec853f0d3e00ac01e80451ac210b4759821500b216bc2048eb10cae07cc105405987b2020401580451d66162403f821502ad011e0428beb0c9e) (ReplayFast.packedGroup 6 0x3b943249345281d023e047865715e215745734a578d3e2f342ce8bd094ab295410782171cd12956a178e3e937f398c24d8e5e8c97192c4df4a538cda0212528c41b083e3a72524c95d00e62ad2523c49b1d8d1f4e752849b1d7d192e32593fb0fa5291620b8eb29473161c9bc49bf8c96324c2af8b148d43155c1a28353053615541c384b3096a26fc50086a0941b28e45068dfa947313d42788df8946b020c67f855f165d28b628480c70a050f761ee83d902da0f743248c42944f1a7c0418cf90c9231ca50fc57d276919662c2866d272e19640ed877e8e631a7c398479b8f360f64638864718dd28763d68790942316143418a088f371e6c6354a098cb64d543e0408f8d3e023a503ce511cfa0a246f249bf9cae3b444c78a00934b157c628498f9d060a246f54423804a108a4c2c6492781254e2c286830f5a1e442e345db891e176c31247cb99a62f3c2dd8ccc8a3f1aa40b640938f96366a023c047012636042a0853f0cc2198c015835706a60d341a28e3d0cba04fc72c851f0aaa155c013821d1cca4c9c736829b014a0a2c1c18a008a3f150429f866106ae0d141a9834d1c7a19742808e610056397c10e8e69085210544bf8a0881270d5c1a28093043a155c2a985410a7e011c33182c70cc200ac29c834d05c6140427f84290a3e25fc50384bb0c49147e214869f1afe363c6c98d891b16084420a851f179919ee616860f1981192e34f89a48263122430040938a8214fc02386610cc6024c32580270aaa0d5c1a2821d00560d4c1a6829b05c604fc052932707060e2c21184b5140204c43408ece8c9714fc2a086630cc21394325802b06ae0d1410e869f06a60d3414d82e30a0210a44bf84b502da1aa44c28b95279a3ada325c2c706a60d147288edd0cba1a9475f829b1cfa0a2c9ed848f0936127c7528de5004e108a25aca1d1ba62c0c1468e408127150429f80470cc2139433182c706ae0d4c1a2821b1afe366432e86a50a0236346c5842d053636146c9828b27b608444a9860d27dd011e1ab83450126011c6c084b5043a284230fc69f0c9512d61ab834506a60d344df821d1cde39a42c28e59096a189413e8a070cf602b49d244b58c3e0d5c1a68353068a396471e85531cca14cc993896514020a246ea8025096a263c731834d068a0b94737869f1be2141c05684f518e616ec5d449bf9cd226f64de8e6e934b2ca49fd8c9092cb020c58e89bf0ac232724b1c69f144d195e2af85611771077629f869f1d420dfc39e87bf0e0607740f285af06b1107657a8af30c8e2bb2047cbed15de158c5db4047883a024c01585450a8614fc1ab8353068a011c2ab821d0536023c32b87cb868a0d4c14d8d931afe36646c286831431023e2ab802b0a8614fc29c8d9b011e3b94213868107ca25fc27e84bc8d4710040fc46a192ca3b3a211c0c302fa03fa023c34d068a0b9420e80930d3e0d5c10e89a50f96011c503867b1afe10bc6c2821105aa2ec45d585b9174d011e049841d069a0d141728357043a26943e580470aa603f434f84230d422eb45d5855f264e2b92350c53f0d3e0f6416a86a10c922fbc5f485b90b962f4473d83cf0b591a8629f869f0a72020c5fa85cb0aba287c73d4423808e1894049841d069a0d141728357043a26943e5855301fa1a7c29c82111afe390416a8a390b7631f43238c7309fa19ec25d40fd9cf2393409882d517622ebc5d68647175213f475d93f90d45011e049841d069a0d141728357043a1f2c4d283530ab20a6c2ad8423008e3a0416a86a1086d011e29c86830d0203f40234423868a0d4c14d8357043a0d34172841d01260f04015896304221a0c6bf8e41145a05b416a828d0846374c1e780c302fa05323e5c9a5005615142a18d9b1cae023c74187cb148a154c768869f146a2e74144867b1bd528d629f869f1469287e50f8bbc8f9714e41a9834505363b9434084b909fa1f2a4d2cd93134a3b7a522ca071477030c9b649a58b1a19ec4d24a358b963b642d683fd08023a6c00e8d6e944f2f84575855f17bd288e0098d42943f28d42d6441d883a0d5c1a2821d0ab60d34174869f06a602b450f8bad1756157c0e98ae4943f02b420e8a230b1a287c13e8a2704224e947204a27a74a39f250fca1f0aae4ee4056841d1446156c1a6834505d2024c2a1869f0c4a289c5148a390b7631f43238c73079e141c229853306da4efc6274a398ab614e40418c83145a172c2ae881918a628d61fe83b6945325cc34f8c610b763192513c625091e163401585430a7e380c4d284b50a0e4ca41f284f508a210349fe4a2386ae0d1410e834d05d23b7c72b808f015a162434f8bad17564cbc2af9388943f0d5c1a2821d083a156c1a682e9012615645088d9b1b26289c6bb4a11805615142a1853f0caf109c01383e5014a2c2400745db84fa4e9220ec34d068a0ba434f8357043a10742a985571da23b2c6fe81311c9a3a842c682d903c6288c5d88bab0e0609f42dc87bf0c4a1cf432b441d86ae0d1410e8a29069a0ba404983c1005615142a1853906a60a6c056841d0aaa284421186a112c6176c7288e410d06320c0b68611051a31c46e98a1f097128b604180850a7e1a7c2d685350b362062350c34506a60a6c29f869f17622ebc5d58b910c8e2ea41e785ad174a166c25045db8b1a258c10893cb1cf9108e1a283530536)) (q (ReplayFast.packedGroup 6 0x109670a8e170a7a1e0c3bf876b0f5a1d3c3b0870503be078c0f481f10e1e0a44141833b0e5a1cdc3ea87390e461de416d84f308a2113c1e584990926144c1f4853684db083410791fd03de14f43be87830efe1dec3df876b0f5a1ef437a87890f561d3c3b087050de207845288283034e0694011801f002a435c178842508a213a427982db0e521c8c39c87d50fbe1c6c136862d0ace185434e8690884b126424d84930c2215ac2b3844107561d0c3ea87590e46109416d8a5d89e60f32528d3cf035e06dc7c04a1387360dea4f2c72d0675277614581a2939f09640f18715a84a1c52365c28b0346488c29e877d0f7e1bd414593cb0d96075c0d846cba7960b4c163828b0a7a1dfc3d687050f061dac3b0874f0efa1efc36581a303be08141079035230a273c2728781222e127c072844d019e42924e7c451079a127c206897f222d1f06888917f0f03030c0be871c834714f43be87810f7e1e4c37a8715035e068c12a46d78a7a4e943c1877f0ed61eb43b087c10dae11424bfc04112fd1e4629e93410f21089610b82152485087e10f834104492666202834d06a609cc76f8e7d1d6638cc7698e911db609941f6866d1805263e2c3857d1d6125ae015869f155215ca4afc5851331257607e89730d01124624e936481fb03f424847d38106334c2ae8c8e878f16142c58eb2827b04f41ec83c68e7b020c34f873c8f6f19b4766473d98c2192466746fd9d4a3aa47508eab0f6a1a0c04146bd8afe161476946298a0217ac33044bb805614e41a98345053212ec31446a18056500a33dc265034910de01586230c4209f42478956808f1dac35e402b86ae0d4c023802b0aaa07321c3d36b1cd100ae21b802b0ab60e1a322cba717a62f445ca86490ab3263c72b4543956a01d44ae45339cbe39941ce8e5c870f0d5c992804681fb03f49c9816c81fb18343098c30808f03f4023807106ae0d4c1a2821b070e10dc01585550aae1a8452a87b6886f03f42a0853f069a0d14331866109fe0b8a015c04714aa01c42178357068a086c07e802b0a8614fc34f8353069a0b9421b86fd148a2f4c5e88bcd174e14cc3248553139e3b9221bc34d068a0b940238a5500e210bc1ab821b0d3e02b45d38bab175a2ec433d84370b72183c9cc45338e7a393221bc04714aa29440d886f50f7e1c0c21b8eab083e3b7a21bc533069a0d14174843712da0b6420f8df68a67397c20f8e68886f29541ab834500e2086c34f8baf17562ec432285b903c639a21c3c357068a011c038821b01fa14fc1a9834d070e295404785330706155c7368e5505363a0435282e5086e3b92299c357068a011c038821b14aa023c2ad8532870f0d5c1a2804700e2086c1a9860b0536156452a808f070e1a022acc60b0ab615623dacea50b963a8a3d7c55f16351e5e55c807512bd1e1631686188c972b0c03a896a892f1a7c24b864b0ac6157c645464b8d3e33342b08c8c8447259429c8353068a12fc15082230c951cf60238a4501fa14fc35285591d423b2c7688eaf0b6a191c1e687490f7e1cf437a837f27ae1c2e247827d0c491bf627e83e48b6f16dc5ca45c78bea2f722dbcbd30c1e2f3a1c7c4fb0cc10e2e3c987ae8447184c50040fd844603f42aa93268447011c07e8a55071601c41a283570446155c2aa802b0a8614fc1a9870b0b8e1e142db8ecf1cda1bf420d8eb707ca0e3c772829b14c63a0421bc2d5086d16de07e85550aae011c038834506ae088c1c58a550e16171c2db87859c9a395437e87d30f2d1bf634f8ae9179e157c5e645b78b8e1c2c0238a550716123c038834506ae088c340827d27ae1bf439587850f6a1f4c2db80828fa71a7c30685b917d91ed65e9860d179d1e5e0418bf50abe2bd22e3c70b008e03f452a838b091e01c41a283570446155c2aa85410a7e10341c1808f1c9a3b3c73286810b1209f40d886fd0dea1cac3df87970e06171ca078683058e284a385c04701fa29541c5848f00e20d141ab82230aae0d4c3da8edc871703f41ab855506a6074c1c5438f8a0219721c5c04701fa2954038834506ae088c2ab8555005615142a185410a7e14e43e9838b070e0e3c25e808f1c9a3b2c76789dd08363abc1f2870b0cc62794283470b89ca39942c482c71336503c280870b1da21cac34187c30cb527762ab85551d9e011c038834506ae088c1a989cf97a62f3c307829b17291f4e0238071068a0d5c11185570aaa0d4c4b187b79d9e1ed614d86808cf73a8420f8eca892319ec66141dd8fa63b7207ec04700e2150429f8357068a12442a9842f0446295407e8663058e298c5228533264e07744c1848f1c9a39e4312827d278103f6023849114aa01c41a283570446154c1a682e50f6a14cc993808f1d963b4473280fd13b91ed61a6834505ca011c52a807106ae088c217802b0a8614fc0568507174e0f9452244978d3e273a248c04700e21a5429c835706a60d1425c829b0ab210bc111855b14aa1a047548e551d023b1476e841f17922e545e98bcf0922125c13f828714ba18fc32187b50d1e1edc3ec49bf937e39b23a5c69f0e95298e2a0853f069a0d1417282e30a0219824d2c9a51609291e7558a471dc92946723841f1ca107760238a5500e20d141ab8223085e1a7c5e68bcf15d2157c7328ecb0b120772522ca51148a3a9252ec0471cda083c5e88bd30b12) (ReplayFast.packedGroup 6 0x169c2d484eb05ee1e64a29941b0d220b6c145861a8d7307bc00a86a726a64d6c0ef821109363e4a353c1ef26a64d6c0ef8211041e1a9c01380151e091a9e29e938d088e09b41efc55507660e54206847b079109b60f7935326b6077c10882258b320f04321826c838f071c11291d915d20f7c8e78a4d266d0f7e0138029205244247a1841b042a505435c800d00f508960f783df282a4d4c9b0935b03be08943c687ac844b126c24f9263044a448c012903c87bf009c3c39353002a4d6c77e821503bd071e1ef91d9038e473c24d8415282a14f49b0938d0f420de20e3c3df23b22be41ba83650a7a071c8ea855514d1071e8ec853d271a2c0c9fa93530eda4d6ca0a878f0ec2383c70585cb0e8a2c0435383ab03d207c41e483cb0822139c0e34b0389d210641e64b018c661594266844c95f30dd47078e0b06ca123c249849f0932442456f91d5282a14f49a987610f1e4e349ad876d07562bda56fc55515bd0eae2e586a70e8a07a40f883aa95ef0f241e5840d0836139427990290f7a45da1d5c3f107551d1610986890b851a9e2e581e103be16942d383150412146417b83ab87d2071e21287430c6a1d142b28567038e0eaa1efc3df282a4d843d686a70f1b4cdc3c646a789361e321efc3df0a7e2bdc3534379882a0de21efc3df0d4d29a61d98395081a29a2353c1ef26a64d6c0ef876d0a7a4e343d686a715230f242de85a68d4f14f49fa8a8087bf07bc1ae849b0926127c24c8af90a82151429e93530db24e349ad81df15221a9c9319123044a40f43d383df24911a9e0f7935326b607843b694150ec21a9c3d64a9183de2a42353c55503de1264249864307ce0fc41f480150d4e3d9c69385cb0e6e0f5c2d289ef07360bdc33e862d0ac92be624d878d15ef127c24781ef005e1eb4206853d26a64e349ad83cd03c2077c27284f3058e085457b8af90f0200547934af9802a3cca57bc0151df92bce013802920192bc6273828303612bb61078aeb852a06c2574c49b093e473c014910895cf0a2c4e747278a7a4e341e684f30e4d1bb6376833a8fb30d443ec4727a82a14f435c9339271a01f40d883cd063a0a2c14a84e905b605dc148c6ed0e4d06fe1f883e9050606c40d7820d037e1092141c29105061092572c0151e012b7e1d9839695b729341be4ad787861142566c3ed13552b2e18884d90a752b0e163878094d34e349fa83c907ce29a41b64ac1957a2afe7a1801723992af60118ab9802a3d7a55ac26504a92ab614d82bd01f12aae0e09416953b0e6c2378310952f00848434a91952213941e54a9183c20b1c3344a8f87ce2a36237837295030f9c534837294f31eac29e4a7786de0dcc1cd8a7588de0df4537d3d5089929a6237844c85c30b7c1704a6584ce0952170c2e106b51ece3d989ef0cf9298e85280131ea929468f88a3b8042425a505c47308ee4262501d20d08ea429a4fed2050042426a0d2c1b3034927ce2798395072e10342478991879a50743c4497f89e61e24497d41d0e091f5623b82671abd1f261ae89908f8b18b4a0a8da70c3113e627c810c8f7f17540f485a687bf462c72284f305a60f2c1e6812503c60fc419083de8f7b25fc3c08205058e078a3d6c78723b11eae9fa844c8f534e1c1e447a7808228ea3d0c3c9073611ee1f3836e81af035c067825508f60392397c35f0e5d1e4e27982d3079a096438c87508f1b007c859478989e61142397c0290e5d1e1e00f90ba89f314ac27c433983220ce23c1c31f28ad1dfe1b1937a8efb0c644f941f7863207da3bdc58726e1088e30582228d7f110c35f447d8b8211f23bcc69916ad1dde34c89fc8ee71a6ca1140e98a2e03a2328c1910f8912ee32884ba845f1a7411747718d3624ba1fdc51307f5117634c845c8ed71a6c501472b85760a62320c69b0c8118fe34d863e82b706440ad4159832205620aec19102b91a3e34b868e8d231a5c348468b8d2e1a2a346c6970d1918f634d863c816f065405b40b3832a02ca086c193021904260c981088217064c085467d8d3219f233fc6990cfd176634e85d88ddb1ddc37647198e561c6236cc76b0db11d563d087548e231e8438847538f921d4a392c7c90e491dbe3c987a88edb1eb43c647618f7e1e223acc7bd0f4d1d3e3de87868a7b1e0c29e45378ef214da3a1c7730a6d1ce63b885368e6f1dbc29b47358eda14da19dc73506751cce399833a8c530d749b34177831e05da0bcc18f02f105d60c78174816b065405a417b831e05ea2eec5950c51066e22085dc812b066c04a40af86c202ba08ac2fd0229054e0ca81528e5b1a74505426b805209aa394c02b18951c8e15f810e8e3725cca0840c1833a030205dc19d017502fe0ce80be86df0d741b740bd833a02f20afc19902bd058e0cc81628ca300ac32843e186c20f820c6c197031906260cb81888bc31a7c2f045df8d3e177a1b9c35d06e511a61b1846888cf0d8c23347058b1e0f2a1b6c35d06d90e5e1af839687270d7c1c9439586be0e52235c36308d511b61b1846c87cb0d841f241178336045a088c19b02210f8e1b083e28deb03149a6418b832e062a287c19d0a1d03be0cd80ee8de30c3ca3046cb84b21c540f04425867614dca31873684db09b421291f5003e434a212c9dd243d09b6365826d23f6007c86c426d84da47dc00f90d484db09b421281ef2685))) (q (q (ReplayFast.packedGroup 6 0x2c7e12185de95932b2408d8a72963b0ec41884b1b8b961ae42d343d7883608541eb4b198bde13fc063846a96230e6c2ba43d7a6a64d6c9b48a1d07ad2c3e15e829a961309040604b05882a0f22580c02120e92b9e1698ae695f337846ef835a95ef0844a0b4af393de51da1ebc3d703bd2bc6314842c95732ae49634abf86560b8a55cc02121b52ad686d80131f0529a627f80c709cd27f614a90128f830a3412c46b786c61ada0d4c36303511d460c480a48e8b35946b1835a8e0b3d7400b92468df311cc85e46a589c25082332c2490bbd18ce1c586f88c33462401090888b8707940f0456789360df20c3c1870d210f7e782801320110eae247802e819f0e6c247839680df01bc0018b050e8a033c9a9853d282a4d6c9b48a1d0e7e4ce41d58b090ace077c1eb841b07be40c401291cf15d644421efc3df15d62bca2b3c211042a473c1efc02720510eae8e9821116210a8e30c875080df0eac3a2935326d201bc58282a3079210544fe42a38e8a0eac29e873f26a64da40378b19160a0fb41518b0924090f5e1e4859f0b890eae3a293b52746505499c9353143a4da49ad806f16322c141d581df03c607cc16383d707921c1420a841b09ca40c47e991cf07be031c0628b0115710f7e314854b161d0f5e2cf85c5082a473c0d8828b23e50eae3a2853d0e7e4d4c9b4806f16322c1410891cf0f822c22151c0c7018a2bda037cb050e8a4d4c9ad936900de0a8c38284e5075619940f143ab84222afa151c06f0e8a505499c9353143a4d6c58c8363160a0fb48e68e1d1c4229a410881df0b3e1714206841908360a8c904855515e22bac88742a387da386c70f83f3282a1d841ba83ab0c6615941cd83950a8a2be2037cb1b0d4e1d149a9935b1636077c0f994152672287458c8b0507ce167c2e285c3081a106420d869705462c7403780c7018a2bac55c406f87be0f9c58c8b050b3201bc7ec8b050b322c641f3806f1aa20d943a294150ec20dd41d58633156a159a037c62907ae01bc2a583b10d4a14ea58ecd791afa0f5c1d8853a87af0f5c1ca42a38e8a4d4c50e8b1b26b6077c2cf85c508362c6458290290f820a8a58dc74526a64da458c85ef160a084410a90291c2238343e082a30e0a139458d846a8547383470883f31f9618a41518b1b88fe14ea3d0d3530a7a4da43d04b19960a033c8e98b05019e1d14108941526722c460d8828b23ed2c3e2f7866a961310541e684e509ce123c99b4b058e8a4d4c0f7935b03be08443c34b03a6a64da420a853d0f431cfc3d04af189662bc2580d17f23e60a349c14af99fa24d9c8174af7a2fa443c3de91f095e30e5c1da853a95db2bb400b801321312bb67a480211e152ba62f78469094a14ea548ca9100d10a8e2f7800b062251cc234429f85460cfc14f47a18f420dea56fc2d3276d2b5e00b8f4e94d3031c062917d221e29a48f84ab9a1fa443414593e6956b07047744a91861e07ea534c29527cd1f0606380c50f8245da4c8c28d274924be247837c8f8344248e587bd851a4f9a3a2c74514c51eb67ab8013214d1e367a1801321251e261458f288f0f005400f8f0c8e8b005400f8f1c8e4f0f9c1b94355803e42021a5c39b06dd066600f8ef880df0d541a58199033a07ec03746b98502285227cc48306e5139e2f7846c8933005c77d44938172019a238c92f08a1104620a89aa850b426c0098f4a844b096c3044207879a507422741f1836607a62e58568837f008c0df41c789e626420dfc01f21c5011e023870883770a3455a40cf8376033c0df81c703d2084435341bb837e033c0e381e9044a0fb470d8e1f0422124c24c81bb1e9107a690580212149071e0f7853d26a64e349ad81e1058e13e40f781bf26a64d6c0ef8211002a033c1f68f8e837f033c32181bf23b2382c70791cd07da2b34a0a853d26a610642088da7271a4fd49ad876d15ee0f2c88484e7093e113423884730e721dd41a887cf038e172c2dc861b0c2a0a1432041c78b4e168c0f8867c837f033c0f781bf0a7a4d4c9c6935b0eda077c54883ed157106fe0119258819f071c10380cf03d206fc1128211282a14f499c938d0792105457586b8837f07a4108849b093e06fc35cc53d26a64e349ad83c90796078c20d84e509e60b1c3e090308d4f14f49a9938d26b60f2c0f1866789ca1996163826c837f126c7128e230932124c1088f4b037750549a9941726724d6c0dd81df03e206fa1d5d41526a61d843c7935b0eda0eaa30cc6ab03bd07a60f482110a7a4d4c9c6935b03c60b1c11284f98796104e272826c87bf15541d9839484db199c2a38664844b08449a9935b03be14f49fa94150f1e167c56b85c483d3190c24f848f0422505429e935326721e3c9c6935b03be078c0f481f1044a15541d98adf07222bcc2068726844b126424982250d3a172c2e6859f1c562bc41e542258b86184c0d840cf840e190c1129217093614f49fa8451093650549b0837f082e40d429e93f50f124614206837d26a64d6c6d39339289e38c427284e70f7a445c14a80e50362186c30c81af089a13440678039041a0ad427c4225840e111ca0a9339044a009c014903515da445a112c53d271a0f7c1124207888e190c0f794150a7a4d4c9b08da727ea4d6c3b681df03c2084410682070d4e005435c826d0f12156c7c9837d06fe0e6c21a841308f6) (ReplayFast.packedGroup 6 0x3a641fe850308a211f45f240a9812600b434f85470b5a083407884ef0bca189422a864d0ab216d45f78bed0c8e02a45f28e7107fa140a2dac559091e00ac34f85b90b6a2fcc5e883810ae22eec2ae8e4d1bc20a2473c45b58b72191c2da8be7179e1a8e1e785028c9b39fc6f382891ca516d632385f5015239dc225847da7ea08ba054c647015237741448e4a88ab00ac34f8b9f173a2e842dc8b95070215c45c9855d1da23aec7668e790c8e02a2078c69f0a7212d45cf8ba101e21a0c3408e9b097a11544b086a312d103c625a8ee51d02261472a4093805a1a7c2a385af0b5a083429c8353068a03c40018027005219340c694210b6a17bc277829d096a024c0b6847d12921aa45ca842d079e0e3423346a982da00a429c83532842009c1a2818d0d3e085c35485bb1ba60e344ad8c3892930d141a9829d096a05b42f7869f08aa11644a48a49042e16ec6e9895b93f6037455b494982da2e845cd86810c8e3b922dac20d01e2009c2da8365005a1a7c2a385ad005614e4243896d12b6118c5eb8bd917b625245ee842d079e0e145ea8571176a191c4bbc55d1da1256e2da895a92db0d9429c85b5090e0834078802906a600b434f83450bd60a7425a816d12b625a661a85bb172d256e4ad89c91d85256e23984791b7d25464a28ba692931a7c5ee8bd70b722f1a4a2c69f12922ec2357c6470ef117c630e807f096617c2078c0f10d3e151c2d684010d5e16ba322c5f71719148676286831d8d118e1ab8353069a0d1458586c71c790fd673786831cd903c610683650d3e151c2d684070b5e018c02e846306be153c0078065005a0f9c015834d068a0fd42f5850305ca03c44a2842d031a00bc0a3861d015a28a43228521129316e45d54945a73e1034398c731081d1f6e1b2802315d91cc62c389aa81e300ac25b8625005e03c43cc43f5841a0d9434f85470b5a101c2d7806300ba118c1af854f001e16d41a683450be21cc406182e307e91cc6106869f0a8e16b420385af00c60174231802b0a7212f41cb8731077d118e1af854f001e00ac1a286b708c603140c4802f0f33027421645b586ca15e2117c5b50a7900b634f85470b5a00b49f68eb2805b083401680a39ca209f49be8a07096e1892016c3c1041a166434f802d0c1613bc2f585e51d7e3b7c2818e7d1db613c449f80a3078a0c8c117864901524f6c67b8527088a1f6c3c5422f8646182c34f8c4319f218742228ce7045e149c3cc94530f150f160428cff0bee17d49fb82548147083401684ef1d7e17ac76f84f10782140c34f85470b5e16b405189c112f5028e106869f0a8e16b42d783c1005a13bc75f85eb1dbe13c44a28e7d0b16179476d850307ce1924054825912ee1c5c326938d014610341e2494589de17ac28189c112f124fe5f58be717d202a632493f880ff0d4c1a2829c805b1a7c2a385ad0b5e01fc3268d93078210b476e820d06a60d140548029031a0a8449f802d00ea01cc2db493f92a2256c03c893e8153364c34f85470b5a16bc32683c1085a0834015835706a60e5439889491ad234f40e98b2b14aa02a44a249498d3e151c2d6853908060efa03fc3c10146103434f85470b5a0f9c03f8e688f9350543b0856a81470834013802b005e0e5434f85470b5a0d5c1a28e510e622fc420180c10142028c020899b0cba06244a48edf01ea0f72398c35706a6072c36e420d92d60832350ca4514aa1a82363c215042235fa351c5f51dc514c673785311b35103e71480151a69082e34f820a841b1a8c2148b35044608342078eb28d2708449a1440f9d3a3abc29c8d35077a0e8c39842238d3e152c3638982841b1f2459a86a3085225a410687c900823b2c752853906ae0d4c1de8d3d074607547658e690d3e3944595865d13362c5c4b689a4841b1f247658ea51cd21a8c21485990d3e14e45108b49264e00941de8d3d011e088c7288b2b092e25941d1820d162e103c34987db845e1e7c3ed4b49966a1a8c21489699b2629146c98ecb1d4a14e41ab83bd1a7a02fc1b783a3080625a40548d6894431f2459a835d0d4628846c9800f148a10a41a6834516923b7c51682e50279288659a85391442100c1de836e94431a8c2148a2101412d26734858f06ba00ac34f85910b5a16bc2a883e703ca17bc2f58ebf03ba4d14238866703c11f2635184290a721f244f0c3bd0e61260e34f8357069a152c61f47c98b0e1a8c214839b169210543e489831cca27840ab8ed08f934cb435184290e362d2420a839b0b0e2cd459983a30fa616ec3e48d4316af191c9c847c98d3e3334486835d005614e42c885ad0b5e1f242a884030bde17aca1c84b9180e32fc2fb860d1dc12d261cd86a308523a845a493b913052d2672f85870d3e25cc5a2855d01062fbc0ab8eab0c924d720abc69f0b22055a5a2c9730d3e2fb42dc8bf496873abc74e839d1d0d2cd659d8539076e1a8c2148b3496833aac74d839d1da12cf62dc8bc096773a440108dc484172cec1058b48967725cc34f8b750b762dda59cc593007e10041f04b3593be1cc2599c08f12e6125a398c69f0e6225cc5db85b917792bde2c48af68d470d3434f85930b5e0d5c35185ac965f16240ef4b2b9a7a3b2c0e08e50965338447168e331c2608440474b27964a349470881c11c592c965928d39037234a2592c1b703863932591c59307c1)) (q (ReplayFast.packedGroup 6 0xd1420585dd05c508362f7838e8103139427e8a1105b23812016c0810b2600b4106835f00561a7c2a885ad0802260a1dfc4730895088e394829881270fbc4d54081805a08341af802b0a720d5c1a980810446024c2c881cb0dba0efc5948b250aa21a7c43a887b0b7621821e2c8af0b7222a2049c09301023a6c00b8d42871708440d642d1a6b64da40f189730799024e049822381022cea078c69f13c5028e51385bb01462ea2067c5711cc902a6054861a8127190c04989bd068a0d341a9835701263964730864305ca00b4106802b09de32cc31085031cc609f424784f1144e4f6c22887630e32095412d80a3078a180c4dc40a38b761072049c643069a0d1417283c7005a083404980a309de32cc281856a81470f1c7408eb705aa033c2da40938c860d341a282e50102083401583530c161a0c2bc809304e6170c0b684b501461dfc13584b311e210b421180ac81470214321834d068a0b9429c84870a0603c44b9813d085a1e040568a0d18f1024e3418643069a0d1417283c71d6a26e41c5408184460204051827d05a2024c2318e6b087a39fa231c02d0ba110f6106835f005a00ac2a8857b0b650b461a2835305a2182c051829d04fa0204276820d06be00b401582230aa216441a682e50af63acc7348e7d05aa118c6418c810c8e31d4281826b081a10f2231c2d51d6618b476d89610a063afc27887410c1a31e2051c08105a213b4106835f005a00ac11185510b220d341a282e508c639a40518e7d07ba0b542818c1d12c218b476d446385a20204276860b041a0d7c016802b04461544341899f08fa25cc108846281030b44276820d06be00b401582230aa2164476f85c701023b8c2e8cab30c05171e168860b0b870d4c1a2829a81270b44305809285a308341af802d0056088c2a8859105a2084a2dbd38d27ea2a041e442d1841a0d7c016802b044615442c8834d068a0b942bd82d11dba3a0475b8e6d05aa395410885b5928a10f2168c20d06be00b401582230aa216442bd84ef0c42140c24785b51cc20b4473145b5805a0834659856b84fa15ac73a85b385aa4e922b5c02d041a32cc0158621091e09f4277869f0ad63afc73b82d5139e1b2c12c897303ca1c5c4b785b28ad713c43a08e7d08a21d749b483cd12e61dea276c20d06be00b401582230aa216441a6834505ca15ec3778eaf1cf2399476884ed1d9e13bc65986211d7609f424784f10e8113b610686ef1cf23b4416a8eaf1d961a0c1c5cbb1019f25cc21e4081805600b4311820d06be088c2a885910af618b45a280930716009c231941508321bbc1ab835301021a041c081cd011d02066d38761005602040d38615019e15aa231c5910af60d5c1a9834d068a395c724843d1c7902061fa8683010110665a2869f0f950e2e5a2842d08c62f3a1a5c21103610b462788a24842738ec00f8dce812708341af802d0056088c2a885910af61bbc04982d11d6e084c75c42d1841a0d7c016802b044615442c8857b0d3e0b447378ee50c5a1b949da8a15168a1aac1c5874f1356185c1f385b303ca077c2dd834b0ac90b4634f82131a2639b437286ab087a25cc5a2841903c618e431b82d109da19242acc5b917dd13b634a8083010a174c2e8866f0ce2109221ec53d271a1b94355869f13560f341f383d90b8616ca109c62d0d06082630b80a987164ed2049c02b0d2a343c7578e651d9e3b4434193b5010602141c5866f0ce2185c30d86310c5e123c049840d083600bc0138d8e81274d4c50e853d271a26ac1e6895f087a13b41098209084900b634f85470b5a0f9c01680a912e6024c1fe873088ab4ec412a41578c3a01fa078c0f10c8a2f62078c5f502ad024e04980f082af17ec5c740f19c42005469840a981261a7c2a385ad041a14e4054808517ea03c40ab84ef0bca115410683fd0dde140c5f589c508fb1bbc4c5415781522fd40418093041a0d5c1a981571d321bbc23e8ece82af02a45fa8083012608341ab835302ae1bbc4b8847d8abe074c57a44559d2a121c2e341579c860d4c1a2829b143239c2078c0a901260d4c1a285eb01e20a6c7218e7114323a62054c093005a1a7c29c8353068a02a42f385ef0bd60a6c0788e431ce23a642438e95051625a45cf85f5174103c634f85470b5a083437783fd0bd617bc2f3802d07ce16bc2a7835f01e23ad42c381571cd503c61a983450536115472a8e4d01e2392222ac1e50cba115473a8eb71d5e0a2c3168b9e88ab14e42c384550d0212f43d3842d0b6e2d1420d876488ab4d0c73640f18b0e18b45a289aa8153024c016869f0a8e16b4106802b06a60d14054827d18ba17c414d829909de00a401780f108aa390c7388e8b1d2a11f41e7893f07b24f0223ece8b1d0e140c278893e88ab1a7c2a385ad0a9e08341af834d068a0ff421685030f4e0b9c5068ba9083b19245f440f19d36395c1fe86ef1d723b446a18587155502a6049802d041a1a7c054841d091e12dc2598455173e2e745d085b901e22e5474d83810dde25dc5c9441d841a00a4049869f0a8e16b42a7835f00560d5c1a9802f0d02189474c8ee51caa0ff43778d4103a610b476781c10f4e142420e4455812600b434f85470b5a083424784b70966148422a868301e23a641fe8eb70a0613c45f444559cae3b941458e8281e300b429080930d3e151c2d686830c8e) (q (ReplayFast.packedGroup 6 0xc0602c8eab0746350a129c55d010601641cd855b005a094c76c8b411dca0e94188862d0c1a11bc9da8ee327be25842268ec684a70b44272855d010609b416382530a9a179c1fa83a50a5618b43078281a74a39fa129c2d109ca09b4163855d010619842bd85490a5618b430782811d4e180c12d86e50e32094c73942818aba020c2a4852b0c1a18b4214857b0ab61a7c29c82810a6639847348e6b082a258425c8cbe85030e8c1d0855d0c6a0b44269839b0ab6285429e8281271a0c041b789de8603020c291802d0d2a0f9c1e48eb11a1a3acc2d187bf0b4e1a24288830108490f261e484151a7914ae214855d01060b4429184d300b21a7c34a8d131d6e3aa476e93cd0742500466783e70a221acc3ba83230fba1a3a258c69f06ae0d4c0e6887487d70e541a18b3286c700b41f542d1805a0b4475885630aba0e6c2ad802d00561a7c733858f06c614f49c683cd081a4c9c1ca80270686364452a8aee87eb00b42f385eb1daa18b476b4363805a3a8c733939d09610b462ae839b0ab60b44993861e85a30e941cd836307ce16841b783f505a2118e1f686e50a7a1aac9c681df079a25cc7484459882a3a421fbceb907da3a6a1face6107da39721d2c5810afa3aca1b1d38b00b23ae42ae839b005a0d8c202831108de0e9475a8961276a118c75643a588de00ac2f9862d0bee3adc2f58621091e0e9475693e108950e9634f8353069a114c13a8c0a86c70e6c1b782d19d0e0e9c69a4059873600b434f8643074a020c168857f07ea192432386730cea19b402c836307ee1014657850308b24e2c3d88eb488b31a7c0168405195e140c041802b08b210f43108cab0c1a4e2c75b43f7862214ac1fb93b527be11bc1b289610b52123c225938b1d5916a6041802b0d3e33943068421089e1f1a295c6430a0625841fbd38b1d690d8e041802d0d3e33dc63d8cb50a1204dc09f8409080a04645448ad900920c44192852f02b610f436d89a719d636cc51880dd02ed01661fa83a501061924321869f00b2303c63d405987ea0e9404186470c860d341a28059023214241748a2682631a0c76d405987360e941f383f505a20dbc2bf808300b214ac098808316ae3a1a098c2d10ab60e6c1d283e707ea0dbc04180590d0a309c336853907da2d0c75a84ef0bca04c202cc2d107360f9c1fa836f00b216a4269843b0ce61a5439b83630e020fda2d4cd0b07da343202cc0591bf10fde321839b074a0b4404183f50c8e19cc33a83f70cda16a41d383ed1a6916a6281808300561a7c7438e9507e617a4300815b087a188453f860d184d0fde1f3869f15060dbc0ad83f707e63a1a1b1c2d107ea19cc269869508761cd46d9877507ce19b41d280830c8e1924321839b0d3e14e41b185a90a06289c1b7812b184e2b54343860d02ee339406c84bc8b530fd416883e7074a020c323839b0d3e0d4c1a285a9025604dc56a832502ee0dbc06c8c270c1e0a8462045a987ce0b441fa866d074a020c32386490c860e6c34f8a2706de309c3068c6d08be10f43008c6706ce3a521b1c7bb0c8600b4015869f0c1618f415885a90a0604dc1b185ed11d651ba2d4c69f06a60d341388c0a87eb0e94321869f069a0d141fa850319f20f64149c2e518f906460c882ff00a60a4a205c70102b50fd634f83a51a0624ac1cd892905a215fc01583f5081615442f48a150502168c1f3836f184e18b475a83ed1d29102e2a3869f074a24ac494802b0aa2190c016859687eb1a7c49589290bb90b461d28643005a00ac34f8eb105a224a449583f519f213c475e840b0ba63b5a205c083005a185a1fac69f074a0b4468180830c8600b428183f51dae18b43068ed519da17a421e860087eb140c1cd802d005613bc2f68ea30c420e7421e83111d1d0b460168eb1074a020c73386470c92162c016935305a23b4a1d2c5c3073615741d2802d0816162c29e938d07ea3b4a258c39b005a0e7430e43f5805a162c1fa84b108522d5c3e943f58b16190c1a6834509da2d5c1e684e505ca0fd2205c55d0b9619b42cd85a90c92191c76d8643069a0d141728643005a3164205840512c2140a2d4c643005a0d341a28535080a3b6c4b082e50a060fd2276c02b081a13b45a243a58b861574321839b005a16a41d285cb0b3e32e420283110b8e140c67e84f11d7d171e237802d197210142c58961142a1d642fe8eda874b15742e1802d0b8e0e9476b84ef07d73a8c1d18d3a874b0e6c2ae85c30be201242e385a9046a34242c58441005a1a1434193b50bb21dbc3d183a519721014188896108de17f476a43a58eae00b4688869507f617f476a89611d1e0e941f587748be300b42048d670be232e230ec36f1d1d16a649989311a1200b42d485c70bba186e76b86178d063b4a2f8c36f07de3a3a2eec643005a00ac2e9c5ed28dd171e321802d1d7a140c2788cfc8b53162c2e585c70d7216a22e3c3e707da0dbc74845c3805a3ac42e58eb28b6b0a2c4ab45799a72004c6e0456b8736187c2b0855d166d13b61a1839488fb005c6924463a7be113a21ec4530a05108e2f2860108de00ac7318d6b1cb50a8e2c782a30791107620e87cd07b228d220ec69f083a0f643238c7d1902157c586441d944e102c2af8b2d0c922c1a205ccfd0c9231d21faccff07b2320a016c65300590f1e1fa8e6886ff29bc1bf438f869a) (ReplayFast.packedGroup 6 0x4a42b6c02b0d3e0d5c1a98359039615ca000c02b0d3e15b42e380011afa0d0c5548e111a4a15cc1078e2d03822b822e3c02b0d3e0d5c1a980270252072c2b98e2c8adb00ac34f853906ae0d4c1a683450ada009c01281292842072c2b98b2515f234e44da81031b8115b6015869f06ae0d14000802906862aa40c680bf0ae62c94549894315c201cc00a8d1a800310ac000840f005a0d5c1a285590442364c7698a45016215b41d4806a8b870d4c1a282990c4916a63c894748b4f0b544e7459785aa4d721fbc02d07ee3b622bdc549196915ae2ce8b4e8ad31a7c37143ef86ae0d4c1a6834507de0fcc4d083ed07df00b474783ef1acd1596015853906a60d1406380c3084a12f22acc357068a10b4110820a8a9b1b241d64549997216745b74533805a16044c78ed28a570d4439c43eb80560faa288c0231d1d0d66016835889db275c00744b99dae07bc71b44b1810a1a7c2ac8bd0892f0814052447b8106166c0424471810602142e587b6844b00b435e8683282a1b949da80851b4e1c649ef861508a211342fa83d908de3b54112825688c74f949eb407d808a13f41f1404783c6011c03e4421807e003a209ce6f078e294c73543f5945225421dec03f07fe0f821dbc59f0b3a316a1d4c3e70b0226aa1b4c02d06ae0d340ff84090ada295c1b48d69042a35621b4c3f303e61e5473441e186ae0d3401681ff083639a436a894d00ee2cfa0eecedd09de3afa094c42903ba078409483f500b2156c34f8539077a0dbc1f3836907524dca1b4c581005a1a7c72f87b51d4a325c1b48c8a8133026431443698cda25cc353880483bb156c29c83bd03ba078409483f50b0211ec1b48ea68753172c20a8c8a86d34d444d541e182520fd402c802d080a14e42ad83b706d20fb41d48e5d0b024d4c231935b09ca078416383d904da0fda1d4c69f07510da60168357069a0da420943f5805a077476a81291cce163c02c8e7b0dca0fd438c8dc3091e00b4733826704aa095c13e82c705aa0b4c3128ed91bfe2f1427f826c87eb00b4733858f15b63a8a0eec129005a07747518e6707ea258424b8471005a00ac2478421178911c601689611d7a29dc1f3836b08e2180427885e71db1125e01681dd07ea25840948e670b1e0c44237802d1cf600b475e802b1ad614f45e287aa87eb00b40ee81f19d1e00846e141dd825201642ad802d0a720d5c1a681dd03e20fd42028e5d076e0fb4209c1fb16c50fd672f89611cc60fd42118601137e29d20f8c1dd0ab614e40f883b712c20fd4300836b084612e44df84130b3a167c656441380561a7c31089bf19da168465543f58a720d341a285e50bce12e44df8e6f0a060b943cd41f183ba04a42c0805903e206cc1fa85690ec250521fac5cb1cd107c60f8859d0f5e326a0f8ce130d3e2c5c0e18d2a83bb01642ad802d0d3e14e40f881dd12c210141db83690753167c2d08c9686d31a7c643859d1911088e6a480131a31077602c812904461804237858100560774310848f149a00ac1b48d6b06fa3a7a1b4c37d1ce5077602c812903e2088c300846f0b02156c34f8539085207742e58369199e322c2d083b706d6328a0eecebf03ba29e21b4c1ef082a389a111c581069a0d142f285e70bd20b94a0a93610a06156c01684290dfa088c2e5841506f21cf452342238a7212e41b441f18252160402c8539069a0d1411185e50bce17a425c850305ca10a40f8836983ba1e6c76f42238252016411189610b0210a40f88b3a8447180423781290b02016421481f11d7e4d4c29e935b0e764fd40f082c704463a441f6836884471804237802d00560d7435685510b2e104c22741f18ab614e49a9935b03be08144f041299cc200b475885831d3a04a475b941526c21d84759802d1d6201642e580830aca18341be41299cc23a740168eb10b0601641a683450252088c2f585ed282a3ae417285031d661d840f8841c844700ac4978620825339840168eb10b06293202cc12906ae0d1402c842904460e9610e8418844704a499f8ea4825304a411183a500b20e6c1ab8345043a0ea41fa89ab159a0f9c1b793aa88b307bc5c144258532188a094c39b00b23acc2768223074a39849a98a1d025251d2208c55b264e125a1fac02b081a2d141ca8027079329546c943a98ab64c9c04743a18b1e1b9429e86ab271a078c33383cc85a31b949da86ab27be078c333845084a70d4c1a284ef09660a72111c059073600b42ad8357068a087476988190446195c9938b30844700b434f8357068a087440c8bec80b301641cd802d00560d4c1a2855d0ac60b44272825307423b641fa826d04460ea21d0c2530aba020c16885230ac601641cd855b0d2a0d5c1a983a50792345472b81d31a8615ac28883a0879313940158353068a09b41d485eb0447088c31143a98ab60d341a282e309621a7c1ab8353068a0a6c1d484b503a62bfa1d4c35f005600a41ca87a708590e86372940709a6158c1d48775282e06bc3ee832307410f0e016835706a60d341a28ed91c7207bc73743a18c1e1a3a1b1c9ad06c6384c0f98d5486c707bc0fa8d5886030d3401d804102c5094e1b182531b6e004c699425386020b4427282530bd61984214857b0aba0e6c1ce83a31a6a00b434f8357069a0e841e483c3199e16840fd8b7487931a7c651836f08b10e861f384111a79)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c045839506d609d42b58c0880cb040c6a1405b805a237202bc0d9068a0214a16805b031a0624032830300ad019601681f108221024038840506ca012404180850b3a074c047835f0002103c34a809900ca265405483cd0326135c09d8139018e11141d78153150e09b40b98a611d8e13a429b4099912a02645274057805a07c42088409023201c402480850106074c04780010056053c28e815b0dc21c7c6dc87cf02a619f42f985f502da018c04583ab00ad05b629c87fd12ea1adc24540a99086285c527405b805a07c420884090092020c042859d03a61a541d0805b015226cc4ca89d5031e0c0c28e815b00c61b8438f8701127636e43e7823b088a054c33e816f02e20cec31d87368153016c1d0802d03e210442048049080a020c042859d03a61a540c982b709ae02a40b6816f02e20b441e683030a3a056c38f87010676175c39b43cd949e018c49e42d182e2135c0c9802d03e2104420283650812012404280830d2a08ec22283af02e61d0c6dc800d016d05ce28e851514d60dac53e416d86ca01245528a4300c60c0c28e894102b60ebc38f8ac50f9e0dac33e85f5159d02a602d83a1005a07c420884090092020c042859d01522a945218063060614744a0815b02a6055e6dc86e08153135c15b8193005a07c420884090092020c04280d9081e160434a80db01ba05b402b806302ae08ec22281530d8636e41a88173015218f20b9c6790cee1ccc0b9874282af135c15b802d03e210442048049010a103c2c0808f127a0c0c28e815b00fe1b7c30584ef06a218f416885f514f1015e01681f1082210240248083010a16740e9808f06be000429c8895149e2dec181851d02b61b8438f8db90f9e054c33e894f0be617d402b8b79001e115c245405b805a07c4208840506ca10240248083010a167406c808f0002016c0328061154a27544a780db01ba0ebc0b68b7b16ca055c1c0836b0c022ddc04f8b7900ea17d46cb43a1869a0464a2c802d03e210442028083074225841e6841d0c5a283a20ec3cd011e103c01681f108221014377858103a63b440378e64879b023c2778447005a07c420884050dde020c76785cb03b90e8608c80850a0a0f341d085f505a2103c01681f1082210142c0808f000200ac4f984f306d633621e6c40f03e203642c0808f000200ac29c860b097a00bc20682d1093e071a1d0c1190a0a02140e9840f074213cc16843a1950e28bc1c6c2b709ae1de2168c08f005a07c420884050dde020c1298eba83e300b40f881d31db2103c1688ebd0a6600b47338e4f1032197427f826d1cf6128416389ce85a3103c0168e6703a63b642998e2f1da614f41c682d112e616dc288438d811e00b40e98ed90002103c015848f005e10347338819074107c60e9802d1db2023c207802b09de17ac75e85331da61884733848f1cf60d0c76a853d14f20b4423989730b6e3a3a0e9c02d011e074c37781f1071a00b404781d30dde10142088683079a11f4710441188f614d21e6c1d3005a023c37784050c860d5c1a683cd03f60fac28184ef27a50fae34f839116d62dfc2cd8b7c879b023c0e986ef081e13c41e684ef27e10f3604781d30dde4f4a1c8c1e50d3e4d242b4438d811e074c3778b3a870b0adc26b863f09d61e7c3dc4359838206b21a1c02b12cd094e2e58ebe83a715e40e984e50c860d5c1a98c0f03aa10720e9c40f0b16190c0478001005a00ac34f83430a12140c27781d326a64da41e6840d005e09ac22f843d0c020d641f786b70ca6094c25a89990a3e22621acc3430c86023c000802b081e162c0e9935326d20f34206802f087a1c9a1a1c5790c860d5c1a98c0f039610720e9c747081d04a616a8e7a81fb0b640f1408f92d604a42bc40598d3e00ac1ac400186ae0d4c1a68345000238f4207802d00561a7c02c8571011e00a401386ef070a0e24058944d080a170c07e8d991dae3b74613821708362efa07ec353068a170c150818d01fa1a044ae8de51b260a541a18a48811f1a7c01580590ae20e6c2b981b30002397c04780251baa074c25d8e6c83a7128c14a8398811f000472f80590d42360202cc00100b204a47324059881e14e41ab8353068a00a40139421031a02fc0e9805907360e141c485c30542023c1c68d731a3636640e08295152a2bf406e89ba871b0d4c1a285c305420e343a583910382350414a8d2087232a6c5908075128d0e361a98345054214e4a10802d071a0e446f18d211bd216040e086110f910e4614a80e101be35040e08996871b1a7c1a18c2f15f6157c618434382da106c3cb860d1db9023e1a983450b860a840c68357069a363c57c8ecf01fa0a540b685430c1a1e5a02cc0011cca00a41c885c3071a0164208835706a6074c0138345005206341a183eb011e2cac6c9807915310e461ab835303a6009c05f8029081e0d141508391071a15b402c841112ca28042e38d9908363b722e3c345031a0a54307864b1ae515b6016835706a60d341a28d8f1d922be47678581052a505499c81af27ae2caa1c8c027005610b41c843c9851209521acca130ae100061a68357005a07ec2e9800100561a7c1ab8353068a086c2b6848f155215cc1ac81290052170c15084b907921a0225cc02d097115b62e980010b8e0d5c1a2821b155215b41e4808f0712258a1e4c6c70791174e00080270b8f) (ReplayFast.packedGroup 6 0x12d20a3c0d900ae01940978133023e026420781f100560d4c1a281470232071c1d082d10bd610920f4d4150ec207a2168c53906a60364a10805700ca04bc099811f013201240e98345097a0ba414e8d131d023734168831f055a0e341db83911456036c56943b79482036c4c9439183e2074c34f8695060614740ad86db0e3e514c19d868f0d1a14bc2e78ad0871b0c7c29380e101be1a3c4d889870fae0c0c28e840a85a3047c024812f00ca015c0e982d10992149c1c8838d157603744ff4391947e03744c6438d83e2074c34f8695060614740ad86db0e02514c39b868f0d160c942e68ab685a330f452f89f70faa0e320e3c53906a6508420781f10b020d147318dab038e12f414e8e6d0c1a183c52f89f7019629e20e3c345069a0d4c1ab8e591cc600ac2f584230c461884735827d091e1f520a3c0d900ae01940978133023e0da404cc1d31cde02646078a2d028e38241688ec7076e071c38581d31d8e0264516840f03e2160404780010056071c247802f081a1e4c74141c7881e13cc0f8858100020d5c22881c712fe1d7420683e726b601a41c880bf092e077a1dbc1d31d8e103c0f88581011e00040158539097a3b94017860d081a071a168cc0f03a6023c2778ee50c1e0b4204cc15301310b4604784ef081e074c73781f10b021a7c1a98345018e02b414e8e83183e306c2ce86ca8277099c5fc411f81b204bc099802d081204ec03282d1145a303c0a3811e85a300b406c812f0266102409d806505a20edc016840903e2103c1f983ef1aca35646ad837306de0e8450283431ad90ede06c812f026600b4204813b00ca0b441ab834d03fe074c1b1853906a60364a10834d14962dc455089d3056e135c06e8b69097a182c3bc85f30bea17dc2458275169d0da61a6834507550b462f7814f05a2082a09dc15302750b461ab834d005a07fc20481f1081e0d4c1a2845b05c618041b9827507de0ebc6f683631b3e37cc1318b4c84170d341a2820a829f031c27f81448267015c032812f0266053c111804101620b440f0c357069a00b40ff81f1068a10b411081e11a8a364c2ac81f31b010786016840903e2103c0f0836885a30d5c1a6802d03fe10240f8840f068a0fcc6a2842d04420da4168818487431604037422386ae0d3401681ff081207c49ba826d09ca0e8411183af8d3e0ebc1e683b718ad0f3634f8ac90b3a2b1c08d8a70875f2d64525811b15410e860f8840f02d64eb2111c1f1081e0fcc11142e9881e07c42c08ec500de398a0a7c14f023f074c6b7802d081e24e42848e09081207c41ab834d068a07fc73782e907d607cc08f812116b1047e51e8aa3023e2a7a0eec5ef075504ce01d803d081e07c42c0808f07420ebc09981dc875f0e841a68345088e0eae282820a874310b40e98531081d04ce0478001005600ec216802f068a00f41a681330bce180409a820b85c609b209ac4530a0904ce01d8057005a23741ab8345044210b40f8808f081e00b4105813305a2106c2028d8d0dde13bc3b2413386ae0d14110842d081e07c42c08a570e3616844d5412f869a05b40978133026a5162168c973168e0b421b2c40f03e216040ee808e82670d34136813328b107760ee806f1cd10b4634f8973167907de1ab8345044210b40f8840f1aee37c4701841b042a295c105412f82da023c1af800103ee09b413d812f001d09ee2a5854f0cc104be1a6812f28b107de047835f00020d342768171869a0d142a5854f0cc604dc171416f869a0464a2c416d83a6084a0a7c1f103a6103c0168357069a00f40208e6f03fe102405e89391ade366c093c1f31542253403a8073054502660e9808f06be00040a7406581b2074c047835f00020d140c68189008202640328127025604b4136814f801e016c1e1889280cb03641a28189031a0104047835f00020194054800f0273152c2a78661027e198a032c13903a6373c06c80990a720d4ca108065011e1bbc0e98ed103e21a7c51985cb1dbd04e609c809901b20d140c4818d0082074c016853906a6101409d80c7015250846e7848907ee286c0658ca88277023c1af8001005a003c02d889300da0d8a09cc09901b20d140c4818d0082074c047835f000200b44208139080a29cc0a783f68273026434f8a8b01b20d140c4818d0082015c0f881d3011e0d4c1a686ef02da04ec09c80c701522a145338e8302de34547688ec70a46182c1a185d503ee09d452d416d9082023c1af8001001d026604c830302e1026606c83450312063402081d3013205b20b9c001005a1024314840482e303641a28189031a01040e9816d82a603641a2818906a60d3409380c701523b1c741816f068609d40b6416f9d063b1c06c853906a60d1414e84bd1dca0a3424f8a5e82db14e42458ee30bea17dc52c415383e2023c1af800100561a7c1a98345001e016c2a782990c4612d4440859d11a9053e00780a9827604e4136409981b20d140c48099005a102428e811903e2074c1ab8353069a080c054867d0f9e1c7c0ac815b04e2074c0a786030bce288a0a7c40f03e20fcc71a81f5135e2d32054c69f06a60d342f985f704f602a45a885a1180102a62cd859d1699026628e814f01b20d140c4811903a601240ad871f0f9e19f42f985f50bee03641a28189031a01040f8808f000200b4015869f06a60d3402d806d080a)) (q (ReplayFast.packedGroup 6 0xf642bf800106ae0d14048821d00fe0f449e481e50ebd026610980850d0615fc25c875e8123084c042805b07b21a7c1a68345011f16ec149407f8e3612c202dc21300560d341a282e500b619b4042807f078e18843118659015a123c109857f00021b9429e940727ea023c51384fd2661023e13e808500561a7c1ab8353069a0d142e585bb1cca15cc0d981ab1c7901fe109805b0cda0214341834d068a0b942bf802b0cb20b540568e810c42188c247807f0b9616ec73c869f005615cc0d9821305aa09f437294070356390203fc2130cda15fc000836100561a7c513892909fa14f42a88e7727ea0f541df844b151a39c2037c2d5274d016e1a6835300b6271c1098ee11372284202dc2130afe00ac311827d0ba226e4140405781e2020a02ac42707c90006000816c807b1a7c2bd400183e2023c207802d06ae0d3401e8055000200242a7827b03f61ca40b8806d06c6221c1f9806e8003015401e805703e2023c1af8001081e00b41ab8353069a0d14007805b007601040ff807f07e605ac04885050e8a13cc1f54091811e0004015853906a612cc1358091022e03e203fc08f06be00ac0008057001e016c020807f0aa20d5c1a6802d007607fc18081f100aa104401e840f0d3e026413586f50122197c1d78d4f1c0637c40f980b0813300f4047800100ae0d7c007805b008201fc3948357069a00b401d81ff03e20154208840f0d3e14141f59359013202c40f9806e8163047c5b640999cc613cc6f8407f869a0d140ee406f881e07c42c08d5900de35b202dc03d00b60d5c1a2822103e2023c207802d069a1cbc05881ff03c20fcc5a381851ab208546a2405b811e00ac01e842d04d60da202ac08f005a1014377803d00ae07c434f835706a601540b9805b039a2c9c032c87910ea167442f4055811e103c0f88581000200ac2168055005e360425b806f1b310156047840f03e21604000802b085a051c0178e69096e01bc76e403d80ae01540f8840f0266054c6f28065007a05cc0a38d7280cb01546f281f1011e103c1ab834507e60fb46a68dd900761bbc09d8d730442378420d85cb0ed100f602a805702a637946ea840f06ae0d1401e803b1ae610b4110841b042a2efa01ec34500ae054c01e8189069a058c111403d80aa37540f8840f005a0d5c1a68345007a01042048d4d03fe06340588d7307e6049a02bc055081e07c42c0802d0a72019420480570132375c0638ddd01e60dcc245834300fd03ce02a8d9d00423762032c05700c902a623b93e880cb002c02a8dd7013201946ea409980aa103c0f8858102de075403fcde900de3752032c055081e07c42c0800100561adc6ee8d9d00de37a42f5862303aa0d0c13e848f0faa379a02bc34d068a031406183aa80ab07c40e98001081e00b4015869f0d2a14e41ab8353069a036402b806508f60fa41f881c7013201fc6788d031262167c5c381ff01522b740c7805502a605bc35b84bd2842182c101820b09a2041466f8daf1b7e35ac245405580ae01fc0548add06ae0d3401681f100ca1a7c681859f170e07fc1a2803b00aa053c11089811b2601cc5f940a981b2026402b807f06ae0d3401681f100ca1a7c681859f170e07fc1a2818901e602a40a9407f811e036402b81c70d3e01940f8859b19d60d5c20783ed07ce14e41a983452842080c03f8d311a7a0dbc1c083a480ff064c06c80570d3e01940f8859b081e0fc41f4847b03a61a540818107025e2b6406d820b188a182c03f412f81b2026402b869f00ca07c42cd8357069a00b42d08b8303fe249c20783ed000204bc6da420b8a5e0c944f5409980ca015c06c81f103a614e41a994211a860264101c69f1462166c51b41f7864a1a420e3c1f100ca11ec0e386130c16015c06c8353068a07dc2cd829d189107de0f8806508f6071c309860b00ae036434f8353068a0a7462241c7891e019402b80d903e2074c047869f0a720d4c0fb84cb092a080c2778c271dca1bbc0e38ecf2842172c51842039d8e075476241f783a6123c0fb808f000200ac01781f100ca11ec293840f07e20fcc1f480570d2a1dd43a187dd1b721a3c19b8325064610b403880b30406166c5f9808d1301080e34f8ad9011625f20fbcd151a2607560159466838f111c1b2416f869a0d141d584610415053e02b8357068a10b41108418828f106c1d4412f868a06340c480a90c51047e2dc85bb054502660818dce80cb015c0e9808f005a0d5c1a9834d023e101437781fb00ca0f0c0ea809915c5019606c805700ca00b408f84050266023c000802b0a7204bc1cb8395062204ec22b84bd0bd62acca06413b80022bc2099c0090016054a097c08f005a047c2028357069a015c03281fb01b2000429c812f070204cc09d86b7097a17ac2b2413b800e03640008345031204ec32980a482770d5c05f81f702de019a099c08f06be00041ab83450c521b4c110865d08323942097c05701b207c41a983450b860a8425a869f188a31242ce8b54823f015c0f8802d0d3e0d5c1a68cb503f6152204cced11a86070c71d406583e200b434f8357069a1024101857a80af019402b80d9011e04bc099811f0132054c0a384ef029e17bc105865d08b611843008353069a09d41a2829d06ae395425a8e411ca63694306813a82a7023c1af800100560d4c1a28153001e153c14c88d90c46) (ReplayFast.packedGroup 6 0x166000853a80af00041ad403d85aa0b64845402d85d60cf4176402b84f20d1c13b400180ae016c2f3807f0102015c02d85e700021654106802d0d3e14e41ab8353069a07ec1398083005618b402c8e330b962e0c6068d0306c616842fd803d19b60ffc243405980ba020c015862d06a6015c02d85e7069a09cc1ab802d03f6020402c81ef04ca2d4a02ec083005618b41a68357005a07ec04080590d3e39f470c85cb08b100ae0158e19002a34ba015c00100ae01640408583142a4ecc015869f0af215cc0d9805d010a4e9416382d304da14046f6408580b202042c18a1527661a7c015857303660174041828b1c21020e1a9805700b6179c1a6827306ae00b40fd80010b2a0e3c02c80810b0628549d9802b0d3e3b7474084b91c6e19ec13281b316a215cc2e58ece810300b4553405d83de19ea02cc057005a0d5c1a9834d068a01647368e5900ba139413682c71cd24cac9e58e3c80bb00b402b805b0bce39ac0008595041a398c1a2834d06a60d5c734932b0a7a4fd422784771b51016e00080570b2a0d341a286610cc6140417140598002015c2ca838e80af084c0168357069a0d1402b8083010a0b9402c8ed31cd239f42ce809080b3015c0428083042600040168357069a016402d84110b3a01740fd8b77079e023a02ec02d00ae0214041805b0b3a0d341a282e506ae020202dc05b00ba1794109802d0d7a3b5c3728719013101664b9805b00ba1794109802d0d7a4d4c372853d26b61bcc38c93f500b2026476b405980ba015c0428083042600b435e85cb0b3a0164237860904b6077c015869f1cca384c0d2857280b3015c04180850b3a0d341a282e500b2084c016835703f6113c5b084e5011d02661a6834505ca015c02c8213005a399c73d82d5044a09643088c8280bb0d341a282e500ba01fe71a80151a7d01761098057010a0174016866d0252399a02ec057010a020c0168357069a017476a859d0101017602b8c83010a016422385390bea122c634405780b2084c01686bd00b60d341a280570bca0b9403f8e671cf63b5416a805d005a01fc733821300b6015c73d82d500b2179476a834d068a0b9435e83530c8e4fe49f9827517f901fe109802d0d7a4f8402c805b00ae1794109807f0cda39fc3238649005a1af42ed845080ff01fc24780a304260f6402c802d0d7a289203fc00100b6015c05180ad008a17944dc821307b2026402c802d0d7a151c34f835706a60d341a2862504fa01fc4e185cb1a064d4c372853d0eda287438c93f50b4616941f383e1081a51d40eb8e5904aa17e4227407f80ae1894000805b014602b40228099068a153c015869f06ae0d4c2b8821d053201fc061898900020d843d340a381320d341a282e50d3e0d5c63e85bb043a2eba04cc34d068a016c02b82e50bca0164109802d0d7a3b4c7348edb1cfa19b416a805d99024e94372827d0e32189412b848f0bf229e202bc0571dba01743078099005a084c35e93a5019d017604c834d068a0b9402e8c808133084c02b83c705aa39f202ec05700b2084c32380a280af0f1c109868312b2084c02e834d068a1a0c172802d0d7a0f1c76b80cf05aa02641ab821d00ad02662ce85bb0ebd01761e382130d06033c16a834d068a0b940168ed70d3e31f42dd809880b3016c109802d00ba01642f485ed01e202c430d40f182623b82058c05d00b601642f683c70426033c16a866d0161033e0678e7c81630d341a2805b00b20b9402e85ed078e084c016835703f62d7c0f784b90d0638ca02cc05d042600b402d80010d3e0d5c1a683451cc63af475f80b10bca3b0c1728e770cda0b5432c8c7d045e13942dd85b901e21cfc09e8baf1d76088421380591d3d017602d8213005a021402e85e50bda3b0c3368ebc80bb02140418213005a0d5c1a6834501e601747318ebd0b3a0b9473b809185aa02060fd8b6080bb021402d8213005a0d4c1a683450bd20b9402e8e671cf63b5416a8c8304e617dc5ff405d869a0d1402d82e50bd21a7c0158571010a020c2a7854704260004016853906ae10442ce866d082626e47708edb16c2024404081ff00ba0f941ff89db077103ce02d8213005a03cc7648ecb1d7617a423840f3869a0d14172808300b6084c01680f10bd203cc7338e7b1daa3b5c16a862d190503ce04280830b9619b476d40f1805a094c75e40cf8d063a02058c5211d7d028e01686bd1dba1b5c73e409180b6084c1a9834d068a17a423280c5018e39fc6f3829d05ce0a341ee405b812200b402d8ed31cce084c1ab834d068a39ec17282d5043a0fd2048c02d00b6084c733834d068a39ec17282d5005a3b4c000836100560d5c1a2821d10322ec444d8baf0c8e15441ed80a2811f0f643248b8080b7016c109808f0cda3b6c73e860304b6016c734821305aa15fc9d3408f80b639a41098e7d05aa0d341a282e5070e00b41ab81fb16bd016e109800106c200b4015869f06ae0d341a2805b07b2023c2a881fb05ca220c475859d11dd023e109805b07b215fc000834d068a023c3368647010610442e5859d07a202441728a290ebd0246015869f1cd63994300857106d639740118e12811f084c02d83d90d3e0d341a28085011e021404883c700561a7c1ab8345043a01fc5f7840d0b96033c015862106ae0d4c1a68345043a38f403f84370702397a048c21300b6))) (q (q (ReplayFast.packedGroup 6 0x49ba25ec4c1097a136c1ca45dd831202722edc5f70eed176612780bc8baf17a4001813308d117562bb85d38ae209340e545d1865e0a6a2e7c02d05ca0cac0a245cd860a09c22e4c2bb0395171e2a282bf0aed171645a88b906ee22f22e1d1c9003e42b22dbc3ff06dd16d694e8217248110462398410890f083c10b9290881f0b547a04225863a089218bc527062d102e205840e81fb163407e4045808a121a1fbc04507ed0d6e2aa835a8b3f0d8401380430b3d16ce10885890e1d16a616082728b4f0a7c44c45a586be4e022d1c30705c5167e4a584ea8ab313cc98844eb884e009c27545438a864d8499c837b0ab206b22cec2d326fd166e10890a4890f165424343f78b2a0fda1ccc39d03720e622bfd17f018644422bdc4d90c4d038e0c7819301c515e62bb824d0bbd15ce01090c28adb0084864425ba746096c12b456b89e64ab22b4c4f525fd159e01090768acb16242c6917087a30f4432d455983662c422a4c2bb053513a62c484e88a8717242e2447185a611c20a7c589029d11c614584708a7749ec2c292788a734ab42c292aa8a6f0b0ca104535842a078a230c28908c114ce2ab86208a63170432d446185aa1182290c2d52815147e279926c8a2314442c5858522c514468b3858722e113fe2c4858f22c500c6018863c89430a3425044ed85ae1f02275c395032e00ba274d4152672084457544e785aa3d6a25dc59507c912e688d80c3230d12de35a87de832f065c03f44b5841e169a1e5c4f7079512c616a919689434414144919489330b4c16b91ee84b7096c303449785a60a2499e449584ce4862245c29521bd011e0b482d3042a162402343ad8c7e26dc1d6448984ce11520efc1ef03bd104623c90c684eb140413a425988220962243c50107c51216169933288fb4f9423dc28927ad11c610793c088cb0b5c952446184224f0222fc32b0311117600f907a88b7116c06380c521f9116e8c180c32225116688780c322f90e362c7838c88af07449ec810a88a30d440e8444b8046108a223c01d1f8510f600d843c886f3f4400d8436887b007c7db437d84d24b920a3c37d27aa051a21bc019213110967e680192129108e00e80211f5d0d4e23a8352883b272c3e8441984c63eea0e4c1c90dfe1e92209c26504c6432a1a9c473219506be1a993bb035d0fbe1f7917c8823049436c8716870f099c1c3426f841e09ba207d0e7003e4832205c0230042429a1fbc50107c90fd601183f3803e433a1f8c3f12536162497b43f18afa160c94e41af837206ba1f7c0151e710fae84c80151e2506be14481ae87d30e747a843dda22e030c8c243d9a3f207048e543d787ae15f42c2923487af48c42bf923a87ab0b5c2bf93ae87a31c643e143cd803e005478b43c9802641ca1e3c01f1e310f0e0098f4e877f0054011801f1e250ee600a8f06876f0cc40c443af88ee29e21bec49d06f90d161a28ae5205d0eae25983968753136424643a5860a09ca1d0c5890dc90e461938056871f0c24a2c438d85a64eba1c0c38120ce1624825438785a6095a1c0c5870b1e413a1bccbf9155e03744f3437186e22ac406d89ec86e3038406f899c86d301a4187806a86cb090405f40e58eb603921b1c2d926650d6e01483b5095a0e5a1abc1b9052a06bc319878483fb13ec0fe435384ca0f221a6c4f10b164fa21a2c023093108960c982248447161c11143438afa16a218bc6970f050a060c98280814f064c05341e98afa07a20c8c51b03210c06291877c853b0c4c14e405d807e0172099c35d026502b617880ac85db16041eb42eb89aa1afa174c1930ee50a4634c865083a3135c14841a58a3a06920e7c1d1069e073a0b6c4d702d903c62ca80f085cf147422e42e1865a1caa103c32f040d065e021819685bb159c24d8a6e85a3107c10b895685470d041a782988543134c2ae863e853b0bc41538732852f0d3c1a482708527042c14b87210d9d0a4615b863e8503135c15b86c484f70b4c14588c684f300fc1f142778b121a4a0adc76702b509d62c9803f08020f8a0abc157016d09b6278938a84ab126c2da40a7856e135c05341f78a5e07da129c7b30c8108be6dc8732844b036c15586ed02f5053e1088ae680bb0ffc1de83e3029e01741b74223882a0c441b9839b07ce1ea41bc422182a601620b9c17320e5084e5058a02841b138408b420b842a16242e2420781ea0622101c24701810806242805883ff165433041fd8bde139c082846a83e3154ca0f41e1862e0b74148817883bb284c1b741d5843a02720e9c57d1635067624e82890fa9065e0ce8197004e109c04f41c784c6095a0d5c52f064a05e20d2c3030cf906160ad8157016505ce8028169210d05c60fe8349040105be2c38b0482db0adc31e416b89ea113a0a9c4df09b20e5a0a7c043084e0f820a3c49d089904f609e81470836107c9664147a5b2105c968413da0ba415420a90568277090404680bc8267016426d84d906e104c62788206825f4b3c1cf92c2825313ec27341278762016208fc245060e015a083c2430bc1041626c805881e716342d940f189f60f8a067c32b027e0622058c30f28b102b618982a728ed028e1fe8b228133136c27180fa812315142b9408f88060dba042c06d00d2091c05f400180022b2a041c00115d1020600082e080ff0004a39405d8002351a02dc00113b1) (ReplayFast.packedGroup 6 0x11a42538058871305340a2830902c90dae27e879f0c6e1e941b5838908cd1e9634383108f3f153c236812700010d9604683648caf100432b83730f37137c02c479784222cba19ac145066a052a2ebc349069e09ca158c5270bad055e0b0804d02ad07262fc82b0806f066c01b8561039118fe291831f0c1e1a3c3ec863e8f2b00d415584d502151e4639d879120e91aa67e286a91f9119168c3864522f11e4e22184d5006a0abc06494428ebb013c0648ee68c8313341b389f485630ac4320463d81b60aac08544cf899e18f219bc1650692030219ac32b0319061619b83350309175e309868e8477111411d410d855e0432298c2170422414a278c1051855076e24185d6826313c42c782d50262113c3ae935b03b614c40f147658eae1d943f04791851a51aa3c4c76d0e891e1693e8265249d08e63c287891e5d08c611c8231111d1e2e450890d0b76244231ac00b000a002431a47858eda0a547c347298e5220423c1d029275e41123bfd275038647623becf5d1ed609947a1477ba28e126c8a44779a2a2446413291728eef1f9c3b9c03510d51db614682891ed91dae3b58f2c8ecf1d9c345876b9e4a06e4793476787b21d9c8848769838644a23b3c1b703820a2c91643d987b206dc0e1924a8ecb00dc40b4763a126070485045a187ce00242a581e5033e01442d0806b0b623f6a3b0c1b91ebe0e747b0475f83723c321f4cf4b07d23d223a2c7451e8d1d6e16b82d31ef51d66437886b06ee21ca3abc03300721fca3a3c747025e1d123a7c4d109aa23da3a5c5c305aa3dba097c12f07460e9c95f47479e8e47cc1d191f88e8b3d740dc8f8089cf3d142738f468e7b21840cf887c8e770a2414590848e73219c01c88c88e6f1cdc46880db10b11cde06e80df10991cd68a9915d074e3caa399c0d1019220ea398c33f04391cae89191310936449a394c803034e202a393c87d00be20ba25bc2f505fe0bec5a542cf859e14bc16982d502ee12dc347469d8d3a08e44f247218a5214bc490463d8bf20ac431e471fa40200547c341ad835a06dc7c3467d8016002401683290cf91c6e14488988d831b0488c4717896e1e2a37cc54f00161be2387c0050a8a0e5c385c4ad00b10b067bc91ed252a433413185c3053e450c144810311620b0440846ff89b212a458c81888dfb23441bb88c88df3137c26d84688d83008c8ad456f8ade073a33fc43f0a3202cc33f89ef0d811bd606a80d10ffd1bce49889170bf2230a377c54f0c0200aa2e9c1cf0a8a138c16185d287770eec2ae86f31e923d2c1ce86ee8de715740e091cd074e1bbe47e855f11f5157643a88770aba21aa31dc63b03151b8e8fd923304ce428a370c8f10b82226a325c64b0dc1084e1099207244a11e484f46e1a40612648c346dd803e424236dc76702b11b5e27b82d911d11b56949826921851046208929908ee43121a9c353253d048e38486d902451b4e26882b70bea1dda367c2450d970c1c0fc46c985860024087806c8d8f16ac0b846c58d8a098c13492e08d8b43cc13290d68d7f0b0c0e5410d81a2043230ec2b10ed617dc30e437d8d7e098c1be46bfa1b2099487b46bda1c2099487d45cf801600242e746bb847a087235cc54f0c0e42f21d0c2570e320e822b5c56b25611ad68ce84f1233d1ace0058009060a173a356c6a91ff60b4c7e446a985b20b547e343ed8d5207bc7f783ed1fe11aa67e883ed1fa91a9e19d871f02b11a8647788ed0bea239234fc83b06ce20e234ac04d009e221a349d083217a0a2486e46919e5e005488c468b9ece3e7c1458f80847708ec05a42c1858250aa344c1690d751a1e23f8058822f03e407f84e1022d1a06012817d01f10eae01483aa8cfb051418482e481cf0a240d8941301cd19ee2c284628cf319e47a38f5704ce3c2a33cc6791f0a09a4788467984ca098c78f46779f3a3d441328f808ceb14242364673890619ba338c80b0ee222aa337c13308d11966a0281ac8aa323cc47a85508baf19642eb41058cb204121bcc65906f1088632c822083fb19640fe42018cb2080202ec65900b904ce32c8132823f196408f41278cb2049a000c6590001020e32c808281031964040407f8cb201fa02dc65900b5016632c805880af196402b466d84921782333c0630405045e15e811687070e0c1b746658c921de22c9c3fd0b2616b232fc5930b611976107887c886710cc0ba465b8b0e297232cc6591a3a007c6914659802a004c6d0465787fa0dba03dcdad00f5025616180948ca7137427084688ca3092c060464da07e410c20a903c8c970b64322c2d522f518ee19780fb288118e629386490d1e2c4c33e454d89a600dc2b1854d016915a631c91b50ad24bf231cc639260613dc8db463989e613c48dd463786c2273231ac6330c6a003c40381d7101518d640481d7101918ce4098815001d18c618781f88c5f091c0fc4625909e2144007461f80c2058a30ec9f90c810e461c88e891b7a11e47604391872236c423b8e92872311cc23a8dc686430c840bc437985720e421b8c37106f1186e30d9187230613c48c0461ba44213dc27a921c844308842174617a502464427b926a8a3f147c939918f09ee49a228fc51f09ea13c48c6451f8a3e465a30ac3cf0a1118268c88169225917f62d586648be317c492a925b08ee42c22f8c5f10df242da2f8c47908ea)) (q (ReplayFast.packedGroup 6 0x21aa369c8c1101e230c45d86d3106103a6460880f10ca21fc45d88310bda0bfc07449518e66126c43b88710fce20ac2fc804d1f7524ce13192368cef15142bb880310ca21ac2ae87e7006a19da37ac00b000a03ec2a2854f0c4e1bd44998825101e207440885f90e661a4a499c93311ae22c446785f901a243e2499c0df22621f1c3bc87c910611bd6005800501f624744688913117a17e437a8692922f457c3bc85c490771514002802f093e1d1c06f915f2232454449987c68bb70a9443b8865105621e42ae80650bb51476152883b122e245428e85f704a51cce37a87331039253e33c8103093510260ff8408929b23d4443c347067e153c2a586630cc204fc17144118efe10448ec81c12455168e2a7854b0cc61984195813f0b451a567ee8ff303de400a029c69500a6221a4a5c7e528b10e2e0f6838a9293026c10f4931865e2c3a493c92712622472499c2630b89024e98592b325ea4c1483490010b1e105c04943bb8efe0eec91542cb867e0b2a493c9331242183c4684903865e15222afc55f124e158447e455f8abe158c47d41d1856e0742208cf5508223da241cc571039d2036416887f0192201a029c69500a620b234ac80d009a1a52406c7e300a220e23fac7ef04a21fc23f2c54f0a9604b43f246958fea014e34a80530fd120163f48035100d090e121821c8fcb04ac334477b8016001407d87f90fde1f9c3f080df08f1069641981a511b102b618980ac850f158c93b422f850e08ba3b5c289240206e497146dba5aa127496e41a5834a147436d472ba022403c108901680ef092c0e5407580ea212403b87e480eb01e403a87ea838747740e192768947450c898820f203111d628a8519120504562a2854f0c4e002c3298005072e138418884a322a244648b5915b022a1bbc23a82631175128e27083110946201490d44a389c20c442a7800b0ca61274913802325e5127e395849f24ca1274938449f893e128c930474785160a543bd4241800a002410e821f0482027a23cc76b0e8e11e23b4c80d0e6e20023a3c1b70ed11cfe42480dd101511e63b59109038244521d3c6ef0622174c302857707d221dc432887110d619e410985f90d8a0b6c1d390e687d3153c302831107d2084c26888f687d3126c2a7860506220fa439f88b487d3153c302874707d2098c45d88c108f211d42b19312928b25140e081c32051251e107821524e9251681981b7208125064a28941207125161078215249d121e24385c29287087c4524487890e411a4a0c21120b924f62e1828b228524d687f828b220924b635289128f9f44343e7907891eb133447a8935124224f4496460d91e21834476493591ea133449a893d899a24f224ac49504c609948754495892a426a49fc8c50c1a230249ec005001603e407f82bd0ebe224a49dd1e1003e430a49cd10d003e41e249ac29f126224ce306861111b524c649a861311ad24be457860d115524b614f88d10c1e2472495c9fd207124a6900802300364b2c2db8ff891eb133447a490d89c6016247ac8dd11e742a40098f5891bb005400f8f209127153c2a58662899b1514a3344c5898a133447c48518a2e144c41c478b872e10ba371c13710a10df61be86e28b43168444f43c58f160f142e085bd12591686430889710fa1fac2d088ac899b1334263891290a30c2417143e989a20fa440cc1c3036e495a1f4c3e91f151d86194866287d31d841f44763834e16f4821462f80c618ba3afc3270535054677981511e791bc609b86f089371d7c24d8762902b01cc834480d82ce123c39b80e11021202624f829511a1179e2f38600900b008c97847df8f863e2c0dc8f5e83a3074426b87c1a7b204221e8c3d10f8107760ee826704ca3eba0f4c39b03d1151e580912080fb13f403e854708d61e5e082846c87170e2c99d87968faf0ecc3d247d5a87619b42d643b7813e0edc050449b836e070c85c4115a0fa0454842447788ee420c8ac847522d111de20e907f08f24552239c1c30d89107623b847320f5045624d907e821b043420e811485230a441898319186d0a46634831f182903562fd80d505211f2e29387ca8fa71f4c3ea85150a2e29ca3eac7d314da147465447d38a26146428d8a7a8fa3063c0c9839113511d7601a875c8f9f098c134914e8f9b006c7d647cb8d2e27c23abc7570ebd1f2606480cb11751f1e39d907889a31f0c1f483a7073e484a086c4d102191f0e7a49209038247323afcf1b0ebe3c2a3dfc34902c91d563ed8f8a8e873ba477981b91dd5190621d85130c81061e34b818687f7144c26687430eaa0fea3ddc1b703723dd23bfc4110efe3da2208c1b703723e6a1a9c41106a64aba3dcd0d521ba11cc867473f8d8a070c33c4419a13e43c413290d483bb3f7c20c8ff682df105439f938d02de0f9c0ee47b7840230aa3dac39d10d51ece10b83428f631ea47a241578466055a058c069016201aa3d7c687163117962f286270f5712bc02c47a9803e3c3a3d2c001072d18a62708058804b00943144493805215141cb809900b100ee01d84928f3f163c9d2444b88961e7c78980111f6d1e7e00c80131de11c9627a84f7254d13c6278802e80ab010c02a463782a6016216dc26325b611d496440ad85e20944056872505b517b62f881b70425047e194811e86f30c141bc421b867a0d2410d44678bda) (q (ReplayFast.packedGroup 6 0x16407480890012066c0968085006e018c04480370a1e066c09c84db09b20c4409783f7080a152c2d7419b811200dc0c58341017d04be044813900b204bca208161895a10ba097c08901d2140421640e9811200dc09c854f001600242a28161023201fc02c800109b2137423580bb03360cd425680bf0a1e0214333824b052e15c4302812f01d1066e3f281618112153c2a5818b065619aa025c7290095055e0ab82fd05f621020abc51d042617c43dc847704ca0a240d2415185160e62073d0a500363ee2044c037011602242a2813900b2136c00084cd0192093c2f08577110e117a064c54f0a8a188c00283950ae20f140e783bb10ce21dc2ae887b0c1e4c62025c6350b8500de09c803701da04e426e8110806f012c01b830d129502b62a285c70ba9012e01b865d0a9e1f94025860302721364099848c8097153c3039459071e0d241a381cb0ee500de32e84cd0a9e00242a2803700d2019c064804b0c0e02b412485ab03f6178c1a3810f0aed02b628b80ac806f00dc064c15b005502b62a285710192073c162404b820a04e201bc139020a153c302854f0a9600dc1958662806f02b40c480d90096079401b84cd0cba055c28b854501ce06cc2bb875681cf145c155874f02121b4438081e502c20c0c18880e7039e156c0e89093004642c2073c5450aee254443240c98a8a117c2bb80b7893619da025c0ad0cba04e42a2804b019202dc1a08245049206242ba870f00b2136437f85e707d219da025c0ad0cba22143f4882d100a066c073885f110a151402585771122158c0a8419b905a2034025c04b1dcd056e09c81050bcd02de01b80ad0cba03240fc86cb068e072c62389590eca1dda01bc0ad0cba259426686431022205c3f087ff016e201c0b885990192203c15382fb006e07e436583471026072c413831310061a64173823715e500de1138245047a09244018729006e208a064c30b052e07e205bc8170fc2110c3ff8965009a032407388030eca0aa405b40e7857e0a5c0e540c98fc21ffc026823303ca205c2218965101e03243b2880301ce072c19f834703162afc412807110261a6c0598db90539039e1a4823f157e18d440982511fd902de68b80b6819308ec77482631dcd02b608c865d099a190c073819b02b6117c0e7824d068e0afc2ad81f9045e02b447e8817119220dc3f988b5009a032418181d11f6102b6266865d0c860464073819b02b6117c15f81cf0ab609341a381f9045e02b441287fb107e07cc46082330f2502b6266865d0c860464073819b02b6117c15282bf039e156c126834703f208bc17589650d36134c15084410fc2203c11980ad102604fc410863f1051110601a87e30fda032418181d10b863ec40f6909286073ed484b81ed21850746144828b03a10bae40887ef106622c406482ea85430a8411d84d30d36259411887e10ffe110c05b42a18b863d0c0f68eea84773d1c7b881ed1ddd08c6144828b08ad08be4408891110a203443f8807100a3c2c7868f1104ca0a243b8415b92ca21dc433886b10061f9c415869b056e00d422180b710be056c0b840b785fe08cc02680b71dd608bc777415b8b3216ac43c886d0a320c0c173804f02b5066e073865d0a9e152c2a281b30eca15dc3a1819b03e6158c41b87f3009e01342a886c7110907ce3fd883f009e013448386c7112106d646b85631191066e32e8545036615dc3b2874301ce13347ba8f5103da066c3f788331102013c36388ca833719742a281b30aee1d94266854f0c461a2a073c65d099a04e40b3848f0a8a15c40f9859904621d942af87450e863d9c7ba8f51036a07b411d84410336039c3ce882510220d4414582a08883168c44240e789aa066c07387a30fde4f44144810a8477168c44740e789aa066c3d1808727a208ec085820f01cd08c62a28571039e219c43588030fce157443a80350e5a3d9c7c087a305124f443ca41f38a8a15c40e7817103e621ac401885f0fce15744158035009a3bca0f9c1710a8a15c43b282310e8a1d0c4b4855f1ece3dd47cc81f311222214447888108820a2c1c281f304ed1a562a585ac8cbb01fc09c45ed82e23eac7f986950cba3fa228bc7330f9220c2266c13900fe04e407a829f065e0a6415e82b90576016424ac5450aee153c26c84ab094e124e30283e9025e2192089c49525a6044c8f944738056207c412880f102e209c40d85f706ee1254969416d856e1f040b64161922a20fc3fd88910a2e058222fc5450396073c12685708273190c47a894d00b204e4266845e825f073c01583110cf204bc24a849311ee11cc4384493842617b436283a310d5117e2a7800b000a15142e880fb0132124c32984e10dde24c42e9857707d221c443b886710e6219443d84cf063e1f64158413991ea04e42a7854b08be198a4b8d20100464b2a4b7c8cd1132170446d496d924e1bd24b5c17d085d055e41988811192233c3f784430196145c01a8156827304e447a49698ffe201c02687e092cf17e4349496392c6127a4b2c19503261f824b1c74712c33f041448ff892bf08a4353495d85121b6a1bec217042a170a032c86500ca0df23e4c7330f92203a4adc6050de924c63058931124d1dce4ac84d18eca1f9c3b9880288e700e42688473101d25662a285770cf2230443288b511661d142b18f7505a63cf2097c12f07b2) (ReplayFast.packedGroup 6 0x7862a2800500fe0e541c081a703c219349c8903e83c3002c00282890e5603dc0e8c4dd00b104360869062834f213444088cd118e046e29682f303ae078205dc009006e0014052809307ee01d408c800b058e0b7c05d82a5034e046c2d480f703b207440f5c13503cb002400280a503e60e049d741d1801200dc00280a5001603dc0ec805f10fa2124450889903a222ac405852d0d36036c11281eb20210766814902d02ba1c6c80641a7858e002401b8005014a024c1fb80750702069c815815d26b9069e05d8075001200dc00280a500be066c43e8849114222640e888ab0e7a0be4296869b05860894405419b83e6099409a411b801200dc00280a500be225c45c884b116221fc460815d031e0c7429682290d360c843758db30e2227940f582190b82231205dc075012604640048037000a029402f83a50102092c12780bb023604d40ae8265117e22e4458876310c905760fc9034826b07dc836411b90fa21244508899112e2184454818f063a14b415382f90d3a36cc0bc40bba05a07cc39e889680eb024c1fb8009006e001405281390a8a01d40cd806280eb00dc044807504a2057203ac037011201d40498009000a029402f80bb1092228444d831d034e074409a811b054a0a9c1d280bc83a3017c43e82350a1e22a20d3c8a107ee04e40028545083e106c03f839518664a8a09ac87d05f2057208dc037109214b40c78643030e22ba05dc0370112024c1fb805f027200142a2837d063602ec08d8855108e08a409a8845034e49ac20b9263033701fc1ca413580be00dc42380750c86092c04082a505860afc42d8801017a1a6c0c982f913ca514c0e8885c823700dc044807500120014052805f00f2222405f837d00ea092c2eb886f017a069c0cf91d88177046c4274093801200dc00280a50176024c2878074823701e447140938126002401b8005014a017c09c800b023640b40f99021208e21f4424889b024207bc0f688a720b63ea459c8063026a020c282411b8126002401b8005014a017c0ec819b03ca21f442488a1113214b4128889703fa407c08d89d1105d07f618e818f05e60b4c80e901b1aea05e413f81e70dd907960f282d3042240720f2d02b003e401a0cdc89b11c616fc3c1821120a24ebc81540bb8126002401b8005014a02ec0cd41d9a046413c81a906d05a6099412b888311364e8c0ec93b48393094401588968337153c2a283c50c46408c82e904f208609ec83740bb8a8a04e4049803700fe017c2b881cf0a8a15c404482030176057601580bc817702ec1be8947256502ee44d873d04a247e204fc09f0336225a049c0930176002401b8005014a04e42a7800b0a8a016426c84dd09b603dc1ca806312de188c0e482e3067e0e94a2c815c83930c14184815d8a2e1e4205dc0370272153c00580050a8a02ea049c037000a04e42a7800b0a8a024c05dc1fd00b2137431180f70979024e0498545000a19741ca82c7001200dc05281390016018c05d807500b2069426c84dd00c21bbc0ae40bd912e22e403c884a817702ec8114093801200dc00280a50cba152c1f08545072a02f4171833f00be16c41c7836f0012151403685ed00a601dc2ec85750406024a05ec05f0012152c1a483090b6201b42f680bd00a5057607b851721b642ec864908104de402202fc13900fe017a09ec28b051a44b2044c84d119a01e444c40698f22437c86b909720f20d5c8574063827a07cc450405f80be153c2a587610d75017e044806900be018c123804902721514321805909b213740f2815d0aee072424d823b8dde145a0e4c36f105621c4401886b10da032c1b381c882bb137426c84c306de073c0878723045e156c28b85df0fa6166436981c902ba23f430e88fe839308ec858415d8fa61a7c17d815d0a3a1b7c1b383510392241a11dd0e5042243120f2c06306de0794393889f113a228c405836701960faa117c54510710436108904880d3022401b81390a9e002c00280090a8a016426c84dd09b600040868205013a08bc2bb8571015a091408785fd0bbe18141a382bb00d2516407b8275163210b403a872b07be07cc11d823d04220a241a988ce847b005c81d423b9dfe084477e422f800a0024102809d039e19b4042820306fa066a086c13900b2136c26e800109b215141178245039e043c3918571067e177c12188ad0b321fac44e88a31016225c01a810c845f15142bb84d10eaa15142bb81fb047a1784101c55f0ab907ee44e88ab0ac621820fcd02b042240a20fbd051042241120f9c941090d07460fb868d10b6183c426419ba08241a4108904c816f153c2a586610dc6198a04fd0592066099483540898336199c04f819b0cba04e42a7854b011206941e78660813f50e405b4089801200dc002809f043e066c0b8865d0b56022404240e9885e02462558058811300140488009013a03a4044886110ea16f443741a58002101a05bc1a5016d02262af8088834b066c2a7854b0cc21bc433140b780b205c40cd85ab0272151426c84dd09b6179c2b885170406073c05b419b83360924365889280eb01d442a87f700e622820cdc69502e104be42787f100e6226a074c07506fa228205dd06d20ce413c1c690348113251478140858a8a15d4042855f0efe48aa042c5450aea0014004809d108a1f9c430855d102900de01b80890176))))) (q (q (q (ReplayFast.packedGroup 6 0x22ca15ec1df006e00b48bd91e10dae47d20efc03703be480a158c54f0016001432984a9054f18ec07c40b1a18e007c8f3403f807e02c2150c05908fe0ec41b6429d8a821802149c68307a109fe13f928b08ca466a13fc29304fe0b6496b4293a3560b548dd42919f2e040c876427f85ae0b4c952421d894a016202ec05d0439065e0f7870c80ab1654013804300aa109c0cb8501077a09fc143419b8aaa0ecc0cd4287876e030458483410ea109fe01484270e160e4a13dc4830bcd05662aa8159072d09ce3ef88190f8509be00c801b00223c2a136c26d05b20b548d4426da87a466212bc2d504dd09267908015215107168478021236505661da8058812f135c0ac80970dbe0714228423f89ee282211ec583282908d62c6828b0969076610b81d88453218c430800e844b13542658b14843b0d84210420988360854a0540af8c5a082202ec00307fe30ac02e80af070618da02ec00300ba14fc1ed84f08433004c77441e783ce426a109cc2b0f3616da0ffd09303fb00647e541f980263d1a0fbc3b1094a0e5a0f5c0131e99079e00c8fd283cb004c7ad41e380263cc20f0c01f1e21077e00f90e083bb007c85a41d98d1211ea0eac4850e2a0e1a0e4c2890b65069e00f90e8834b007c862419b8af215c2086c19b021a40ea0cdc5b5041e085492c41858d5a1aa47f682d71fe905ee155829282f30bdc31c415d83360572031c43100c505c614a876a82af055c49a40c78aa6179203ec0c700f9058e2c5826c82b7110c2a6415781b2128201dc46f007504ee2c181de8273031c1b54069864a01a209ac46f0989048e2c485348237030c34040e7863e0ac205cc185067102de06180f8816705c41228a90814f15543eb409384c640d201bc15b006d020e15582b711ad013614f8801009a2042036c04d10a5019e169812303c5017e1be8082807700ec37985f51181015e23584bc809b11e43c480db07b2209440b828d05120a1a01dc5fb0de500de02f81390a8a00dc01d804d067e0d3c15d82bd016e016408284c309b6145c2bb849b0bc2176a026c139006e015c1a0804d0545015e033854b0a9e00dc02b83270cc501ae133893280d314bc0bd4067806e04e419e8299009b1eac14d403b8a9e152c2eb83790cc500de02f8009009a00ec033806d006e10b4022806928b100de02f80090076019c036803700d30cf405b403780ce017c004803b00d602e403480570056013402f80090076019c0358365000a002c01b813900b2137407b84d900da01fc1b7848f058a51640e780451632156c03a87d1010219e405982c7014e084c04980bb84d20b6a049c36f0be2084c3dc841901261cec132884d11924f6c6e485250c81029e44588a310ae233c40e891512320be4114831d014d02ce059888b1146233c40e891512320a4417c8229014f183c34d80a6816700541094081800a002c07b884b116222ec40780db08ed01a6033804d00be002401d806b01720d9401b806d067e5164040833280cf190c09c805f009a00ec0338069043e01c409d807f06de00ac05983a903a2145a059c02b00a60dbc7d98fb51f763ee47d78fb70b1207749da887f0fda22d441888b70ede0bfc0f781e706ce19fc2ff4093805622dc4658967120d01a6033813900fe00dc04980590016001426e80f700d1027e0f782768127019c01d8139009a017c01b8005001215143288053013a024c35f81cb057e0164217842d044212ac02285171f7a039c7d88fb31f6a053c7d64093827201fc1a7845e80cf00ec09c804d00fe00dc002800900ce1944042809d08be0d1c0b180450859021611f87310395020e8f4820f23b1019e09c8337007601fc02f8037000a00242a585450aee1efc041809d00ce0c342d085b10bbe080c042837d013d019e01d804d006e058c02280668107153c2a58761043901d602c84ab0851019e00280090f3100ee09c804d00fe00dc0058009000200ec033815f080e0f3c1c440678076001400580370272013402c84dd01ee136403f854500c2019c377845f09a215dc24a8679109622c4432880f01b61d9a033c037000a002419f834f03aa01d201dc005001600dc09c804d00b2137407b84d9098601fc000805f0012190c015851700d2019c08c8143163205141e7842d034a101401d85990102073c2ad81570da5019e09c804d00fe0164002800b006e137407b806900ce04e403f8001080e0f3c2a7854b08be0cfc1a382e30cd1019e09c805909b201fc02f854f001600242a5854500ce092c22f833f068e0b8c0e785710bbe100433484290106514203ac54f085a0f3c0ff406989b213740158517091e15142bb84950936219c0348692809b00dc2a7854b009a1d84120404d80be00dc0028009014a024c08c80750176046c43e8849114222643f5818f063a14b421c823302f21bac6d98db90166013441781350392225c17c82a713ca36546c182651af504d644c88490016001407b880b03b2036c0f69010823701d404983f7006e017c321811b058e002400280a503d6057208dc009000a02940ae819b026a07cc08c800b0286069c08d830d04e60afc0e4804b01ee1cac0f2828901b6170c0eb8846823722cc45c884b023621fa0e4c30d0b5102ee03a809307ee04640048037000a029402f81390016151432180bb029a139403f839500c6078444c81c91135) (ReplayFast.packedGroup 6 0xdc01688c7007a01e4144828d02be0164253813302c3497401191dc82bf013c2a7800b0a8a05cc2cf8623098101e601e80790b8644b41d09109007a098c83a4079807a00dc03c8211228a442c2c293af2282057c0908023226d057e01b9145220200b489e84f50a0e23a2090c54f001619ca03cc355222d013e01b802d00160014004807902c2510409086330c4a013c46380db043e226c395837d04421822027c161053e013c074815e8243057c2478161009e103401e8037057a09a4169818502420a244ab827f0122087c2d3426982c20af40af848f007a00dc2e1828904d2087c136821705a2226413f8091053d09a601e803705610886107913e830b00f401b82d30309057e027815f085d086e39b8769103d057e002800b00f218ec0b0804f006e00b42a780090a8a087c1108059163a14cc14f892702be086c319889b0e6e128a10dc21f02c201e415e826d06fa086a0b0c07900160014153804f02c201620efc63311be00d43f8418582420b541079026824300f401b84b10b8501e602780050a8a016426e84e30f15013e1348079007a00dc027812105a60b5c956818520a50486027826900f2048480f919d030b106c1364121830a01e2027c03704d21424027890b00f204848d39027232e083c10f88a082431954488404f921609a403c804f007a0b4c09081df058a2152158c2b120a509a62a5800907ca03b40274079809e00242a5807907ca03b601b854f0016141c329805880f309a401b802d0016002400280ed0c4a087c03c40eda88200dc016826911d2013c16281df11e2238c2a780050a8a03b4075802f11ce18ac46385690c260b8c16d8559262d0b8e812841723790b6e36b84f526110b162a7800b288203b4236404f806e00b4027821f058a238c44d86e104d223a430b82db25724aac27b91a285b700dc016820f2046419c36b9070858b013c136803d006e0b6c2e182e305ae4ab4829853105890b8e8ce901f06fa0b1216dc03d006e0b4c16a91bf232e409c10882c588362282136c03d006e09b416982d5238d01e601b802d11c6226c37080792046419c83886d7209d0af601e8037057a0b4c16b9144857b00f401b910105aa441a158c2d7203d09b601e803723460b5c95c421b8e7e22920efc03703be1ad48d341df8e4a00dc2b54185807a00dc16982d50dba192a0b9c0370a1600f4016851f0b8623a416984b0809f00dc004854b07ca013c283415f8fb64192027c04f00b1032624d8f1b1e2a1ed4789404f8a9e013c2a280050df20e5401b82b1014209fc01e854f005603242e2825101ba03f6310829e81bb1bf446640c98056152c00483e50562510437c83e108a6129c000829f01ba145c0af945908020d2410d85df0191037614f802b006e00f43c8884d116205cc35e80f3082502862a280050df20e542a5800907ca00f401b802d0016237c31988e3014200ac16288b306ee239c22984a711ca0a7c0688791118d02862a7804f8902180201fc0cb106900f607e81f305b600dc2a7800b0a0e016432980a105b600dc28382bd03be0164005854f08d21204015879b0c2a00b4002800901ba022c01f815f007a238446f86330fe222cc3ae8834807b028416d80370a0e0af40ef80590c2a00fc0af800b0a9e11a4240802b007a061445b8831009e1fb206ec0a105b600dc28380590016153c234848100561514310802d000a03e414f80dd124e00f41b8915083bf0284005854f05b600dc2838469057a152c2cf802d00120f8417b879b11be238c473805906ee120416240a181fa081416d82bd006e0014004850708a6077c1e782e3014a028402c81d10952062419e833f0c3e09c413642e383e603f2127c8e501a222ca0efc2bd05b603f401b85070012152c1f0807f0a8a077c102805909521294217824f0bc215dc2a7800b0ca6114c05681cb068e5164136c517218642bc10890da849f00140048341049e17720efc2db006e141c229800b08ce01fc2a2857103be073c10141df83be00dc01682e725c64b7c34188f0835b15142b881cf040613447c040fd84da00dc01688ed00b20b6c07e82bd00fe00dc283802d04da129c254829f11e2231c307892881fb00dc016826d11ce077c2a785450c4218348d8929501fa1c0c99c9253035a4802136c2bd0012152c171826d05ee0f82136c2e304da0b8c45281df0a9e1514310892f23620b6494a426d83be00dc16d86150016153c28384690f360dbc13680050a8a18dc13f805909020be4015803d05ce0e7445a42ff8c1e494a17cc545010a15da171c03705b60b8c0ef854f0a0e002c229866f05f10bf6307915085f7227c451836711390be6011826c85ef00dc16d85070016153c23482bd079e1e6c02c8037000a1514005854f08d218dc13f8481005600f42e242eb8a9e151431042db806e00b416d88e903be248c324892485b700dc01681df05b623c432388ee85b7077c32a864f126d0af613482db00460af2173c1df251e0b648d642df91c62444324890e85b70b7c0ef8037005a46a496082db25110b7e16f803705ce142c00a82bc85cf153c005866f0f2e09a601b8508807b0b8c0ef86d505b209a401e42e3806e192c8f040dd8056002c002800911661894473863301ba1f3a16fc1df006e00b479b8f711efe0b6e28486d684d309a48d742c5805600dc016827f0226)) (q (ReplayFast.packedGroup 6 0x17e4324851504a5023601b824f011a22c446288c305120a2c3249174811b094406888ce810b012403a88c711662394068879080eb01242e180370e960b5489981032181012688f8f5d020642ba018c54f0a8a012444e803103a2202c042889900ea023415f803d1156225c44d8251115e188c17f408d806e072c1a0834904960b943f5889b006a1d2c7ae40858546172403ac89d001600140048545045215dc0fd80391ecd01a601e83270531013e18e80db086618f2018c48f081a00c432c81b312ae012444e854503a2202c027808b1092036c2bb8478809f00e426a8193055201c40168037000a002404e87eb0302110c11b80b50d86021c358810b05120a3c7c48f711a5a0cec17782cd05ca226a024c031091e10342a78545011a01244ab865904fa07443b286230471012602484e5011a00c4247840d005a00dc2e181d1006613447ae874b28163d8c27e93e31ec900ce17c81ce806300cc0188049009e002c2cf808d03a23d8404284d0809f13942e1840d006e140c10e924924ce148492f4049813600b400580490e3900c6019889d006222640e8880b009e024445588af0c1e42fc89881031ed9013e8918f6101b600d4424808b0fd500f601b804e806700c401b800b00b21374034803d0b3e12940198503009222744058899047200e401a88610fd6092c0e5804f867e0d1c1724049806e026c33e403d80b2136426e80310092013c44d88c7011a00f2027c05909b201a426e80010062013c0e780a1011a0ca403a40a1913a202c44c8735052a0a42027c54f009d01a601880618a9e15143114031806e0a7c0488031064e0b941a3829880930b1c019806900630a8c14f80ef00b2130c26c84a700920184018832d05f201d626882430141018614f860b005a0014004889d1156202c04e87eb056e0604221803505320eb415d81fa809301c40168119006e002c004808d0116030444e88af1092228c38e8143009201840d58503113e0bec37383c10876144c3a983f880d30b1c019854f0a8a01a426e8623097d01a602c82c7006601a426c807511322324408808d05f21fbc08381cf006a02861018f9080eb00f4046808b1016036c4244069806e451c89c82d522c100f62a7803d09a2073c027c0ad05f2225c3028112807b3df41448f2a806700b401b800b0b3e016425280910a06137414f871d0136022c44e880b11321fac01a8238805b00cc00a802d007a00dc01fc4990c8900ce016803d006e1d6c2078f348063153c2a286210c4612bc170402d809e00dc016800b000a00242a2803f11ce01a401888e3005e03b4478803300ea029446380ff0c2644648b7915f0b72105401188eb22ca456c0518b1e806700dc016803f11ce18340b380ed006e00c401688e3009e00f40198183014247149909239256e1634011853d275e4be436c931d0242049427a9314814323c437085b9048623aa019c0ed006e00b401888e300d245bc0c483310dc100c601f854f0a8a188401b802d0066231c018831f11e100c601b802d006623b40508813007e239c4638611055a1324027803d0016001407580ff0136022c44d87f1032a03e4116803100b222cc080c4e10ddd03e68ee9239042247b2018c69b04ca097c01840eb806e00b401f88e70066231c3088069007a24f4898916f0aca4d1a050c037005a00fc47388c70c221324034803d0016001408080fb02ae446449e913122de45d41b185650e0e4ebc9d181c702d900ce0348037005a00fc473804f007a002c00280090142026c045832f00f2226c3f880eb045a23c43198697064603b414d8549057221a4476860d116600cc140825f1eb103b601f82ea814300fc2a78545014218840058005155a0a7a050c037005a00fc0058009000a013c2a78545067e0cb404e82eb053e03e4076807708da21a402c84e109c60e5c2bb86ef07d101a601b802d007e00f42a7854501b201a414480fd118d01e6175829e80eb001400480a5065a0902034c03f0016153c06c806900ea00dc01688e7000a00242a280590ca618cc31080df053e231a03ac04f007e00dc01688e70016167c2a785450c42127a034c037007e153c005867502e500fe02c8037005a00fc44d88f1007a002c00280090986137426d863311da237c15b8069118e0c7c0af807506ca252417c87f10c4a041c01a81cf01b6080c1188f2680eb001401b802d0012002c26e863311e201a4463831f02be153c2a2862309b212f423580a10a1101a601b802d007e226c196817a807f013c0388037005a002c00280090a96081403c820711e2029404e862500b201fc26184dd09b218cc47288ed056e05ec19e8075053e036438784a900d210a428386e907c61ac430f803f021101d603c804f000a08140048207014a01640bd833f067a00dc016800b09ba18cc47682b709b22394312818f11e20c8c34b809d0a96129c03a850707c623a430f862f0a1a20d44418271023a032c25b895e82f7137403f817b053e0a6415c82bb092905ee26c807f006e00b42a2870f095e12a414d8549057221a42bb83e880f300dc016807903a2204a03cc037005a231c18d807911e201640afc0d9007a00dc01684c3095a12bc25484db0a0e04cc47688df11d2183c0af818502f646cc97d84f525e506168dc930709ea4c020bdc2ab073e0e74118415f82f649741cf926480f3) (ReplayFast.packedGroup 6 0x12e01980310586012a027c49f0c2625844ae914322320e2c8b74049806200cc16180490097508401a803100660b0c03b8001006e153c00584c30ca6138449386a30dde045447c87f91242247448988bd1236110c0ca8697099e1434291852a809300e40188033058601dc2a2800500020e5c01680090a961b240a4812b026e047c04e83e3085500e601a803100660b0c03b8001005a0024024803906d2052413882450166508435281cd0b32130c493855b022a247c48e88bd08ea1872024c035006200cc1618077000200dc2a7800b00b2130c32984e1124e1a8c18886ef022a246c30288f90ff2248447389130722110c18040398a9e00042a280350c5600c401982c300ee00141cb800b06de00e4025846f026a11a424f804f0a2601b402487f30fde10ec1b38613063e3a5c032406d893e236c480874706ce4b2c144915a8093153c2a2862b000a0e5c005846f08d2127c09a8049118e237c18f806c8093065409a843f0a261a5c29387750fba153c2a2862b000a0e5c005846f08d2127c18c806d1192184c073804905aa0a248a1406d887e0654289854f0a8a18ac1b3892700cb4b2c34b85270eea1f743e5868f22b61184950404f800200d401888cb1212184c08a8058809700c401982c300961a9448c404b806a00c401982c30096013635288ce809700e40008035006200cc1618613022a5082024c613259600747fc40398a9e00042a280350c5600c401982c300ee234449088e7125a1fe447c8443120a0dbc0168119001204d428983670072223412280b3287218c42cc88bd107a035448f40398d2e065401b805104660bcc7fe8fe71ffe1a1414140358a8a00042a780fc8067000401881110a9e002c2a2865309c215dc3108311053e249c08a8873123a23e448986ef0ac6181445e922d017643d2018c035006201dc01a80310a8a00042a781cb054618ac01a803103960d0401b834905ca0a8c1268227039e156c08780330092000401c8297009900e6002800b001200e405180ad03be028c4b2825105e2012c40281d70b864a3494a88092269012e48088f911f616ec18b403992ca22644648811118e236c3f788d508860abc18a82f10b761b3201ac031000200dc2a78545067e0aec01e82bf0c4e249c02582430072073c2ad804d006a028c7c38fa3118e0b547bc4035815a013c4648811006a1fba027c965009e207c3f08825102608b4032404f8a8a153c313804f006a08b447c88fd11be019617880aa809f1fe43fa80df22a1013645888b5101e1fb401a80a2807300c400082bb006e00f42a2854f0c4e249c15f834f017e022c160821b210a45448ba911904c600e2025c22f0061012600580010a9e11b401684fd0a8a00141cb842880730b544594031800201e401880710a8a000401681190a9e00e4045821b009211e44018867108a08940278627000221cc4358545000a0e5c025861110ed012e8b683a322bd01262a28576807315142bb84d1006201c40028001005a153c00485450ef600e404e81810c5613444b280370146219c44c88c911b620443a2822b0566110c34b8323016a021c19d82ef05ca231c27382c90f7601d201cc0310002153c2a2809b020e18ac10d80a300923cb2018c545000a1e2c000c02d006e153c00580090a961514018806d00b2137426c857700020d9405f850f06820d2412382a3052e080c0c682e500961814042814d018202042d6803900c90006018806d00b213742a28577000213440468107010a07ec3d8804d041e3bec0118f00810b00dc7818f67010a3e02046c4d10a8a15dc01b81ad04063c0c7b380859f423dd412b8f2c80db025402c806d08bd02064f484a50d4501b604284d9098601b40188001067e0d3c0aa803d057e063405f81cf0ab6024405180ad09b2153c302842f011a129404040ad913a202c01a87ea811b05740f98251025d021601884ab085d01b601880e9053d00c601882a30b9200c414f80ef00b2125415c8d5d0531013655e8f4280932324433856111a900c60308030807300e423c80db10a500c6024803100e2151402c84c309ba136422f8577011a021405680c1063601b4026880280db117c06085450aee00b408c808300da21c442280db02ea1ba4358810901a21734432406d807201b2060c739102102b62a28577006e028c43381b50e8a3e840798f74811b012402c845f09ba00c403880010116134404683750146219c11580ac814708e40518f5c815b232446b886702b61fba046c54508be15dc26c84dd005a153c00584c108d604b411d80c8810b00b4005871d010a087427e8428810b00dc00584c10b3e140a024c06103a201244128811007a204c01882050a9e20a402c860f09b2207404282bf101e181412885f925cd02162a285770e52200c0e18f6c809300f42a280850aee0184024849b10d2219c05080748093021403081d1000201242a28577007a00dc04680a3118e219c273802304e5028e11c876d1e4d02362a28577007a134439c8103011611e449e884510d221dc43d860f059d01262a285770a9e012431180a307b21ce40468876814708e43a28866811b012411c887b02060bf2042c03d0062153c2a281cf057e156c02c8623098613640428091047202840468103226a08448a640a18e76122c3e34091807a0a9446b88c71162236c46788d905e2))) (q (q (ReplayFast.packedGroup 6 0x1ae487590cb214e437487390f902a20122019c04b005a00dc2a78545006a139409680590066180c02786270af6129c247803b0a2e432c87d869321ba1d04878404f8066012c01a8059005a04b4067804f020a145c03f404f8a9e180c00080050a8a00bc49386f509be11cc03c806d01be239c48e891f117a17dc01c4033809600d402c84c3005a04b4067854f000a151401586ef0be60804240810502a615ec493804f0d8201c401b80330512239c48f89210c924ba2027c81111ae236446d88c71066020c3324035805a00dc2a7800b000a00242a2804f0056180402c82010902136426f81530af6249c36080350d66052a01ac927006a51b401982bf0b8e235c46480c110ce158c7cf404f8096153c000802d001600142a2805900c2015c02f802f08da249c0958035009e1a4426f80330db65124028807e80bf130c2a786030002002c002854500ae00bc23689270dea2814239804f0106247448f8921107a22f448d85f70d5d013e00080050a8a00bc2a7860308e620ec036404b805a00dc2a7800b000a00242a28075028a053433e803d061251b41728603064e188c07b804f00b2015c025404f8002001400480a500a607cc0278065051602f402f837d0f0901d603a8085820a153c3008133005600ec205404d810a00ac14582d5009a22c2042c5c305aa4942040c24f102501fe2a785450c461804015803700fe028446b88d9118e236c45885f70c9243ea03fc54f0c0200dc2e190bd215e430416a86a080eb00b400280b70a8a153c07e807480ef00ac00080050a8a00bc4328759022501d603a802d000a02dc0008545005e153c00580090436189c03b8143007a249c02c915f210a454488c84df04c617342e2407780ea00b409b807680f300040028545005e245a03bc5450a9e189c10d802d000a02dc000802f006e249c02c915f228645d48a884df05aa0b7c46f837711cd01d60168005016e00dc2a7800b0a8a1804234802b00ea01e410d8627124e140c8b5877922e630ac20e88ba80eb00b400280b70a9e151407e802d000a02dc2a785450436189c03b8165026e0c3c03a4077805625b203ac92700e9015e000854f001600142a284d900ad01d601b91752286454488c8fc105aa07b44414073804648e201ac035124101c600080050a8a00bc01b85c3093e494c94382d511cd01b600080050a8a00bc45880dd21da4b54131921a80cb014c495828d0e55013e002800100120294458896f0112013a029c8af1156183c44c405184c622c2027c093201100ee01d804f11750126338900b041e42f2000c05900920004016800b000a014c26e84ad00ca014422f40658002016402984a90092137425684d90dde15142bb854f0925014e0248001005a00142a2839700a6046c217405380b201242a7800b0a8a194c27083a680a30aec4b580f68093016426f86ef00fe002c0028001013200b4271811b016e05fc028854f0a8a012401e86210ebd01462a7854502aa188414d404989be0004016807f09c6046c018c0310092013e01d86f30bee2452024c5450a9e1884302804d009e00e4024892f1149013e2a2854f0c421814473860d1026093c87c404da1964a4c13191ea80930124928820f20bd012601b82d5247a007c87d4039806e4b9c99182d5257500c645e88b31176225c49f88c5118600ec18a851502f100062a78545000201fc07e800100fe153c2a28627000201fc49380390062000403f80050092016437c804d006605640b881c30145012601c88d7056a1a6c018800100fe00b408c8037009220440c9805909be1be4467804d0ed2236c02788c70632014446986a3025a214441980cb05ea025c35340518caa112498b404f805a00dc2a7813f02561acc4ad404da26244640db8f2e8097086c3484049921a000201cc059000201fc01c8867124e1a4446d803111ae138c16588110ed20634045809b0fde226411681cf0ade156c46a85bb088a0e1201cc031000201fc02c89270d221be4271800501be200c0198159039d00ce4ae849e8063000403f8921000201fc493800100fe00cc43980310a9e15143158039121a00d201cc91b005a00dc005800902961acc2e788bd060e223448f819f0c8e48fa019c031000201fc0198927006a138c29b40359236153c2a2862b11a200dc01a88e70caa4ba4943828922e900d648d85230a9e151431588d1063e00b408c80370256086c33e8859228644c40bb88a504221c5a019c02d006e002c004814b0b9e00f41a481ca8063153c000807f0a8a18ac4688059124e138c26f881f122600c441e80cb21be1cec85f40318a9e1514315802d026e04b4473821b10b2450c1679150800300b408c8001006200cc1618077006a00e402486cf00960dbc02688f90ff22484482888d087e0144027813f026e216441e87210a3602e403880731285013e16180770ff224140288697087e0654004854b07c6246c1f6852307f624b2026c6cf0a9e151431582c300ee00141cb800b009a236c48489010ffa225421d84c700a2013c2368962809f00b408c813f026e2174421852901c2352c0c8404d8d9e153c2a2862b058601dc0028397005a0134309804f026e014c4b08fea809f06cc2a7800b08da013a026c5270d2e0dbc01681190012152c46487ef11962204263843b032a01440c88833009a04dc1fd83e307d9) (ReplayFast.packedGroup 6 0x26633d90a480eb026403a405380a6472c029805681470fd452840538f1a2b040298015003e3c8a029c01f0036005477388dd0b160a34051803900a6076c3be8454814705a416b80a2814b069c90740a389ee096204fc2d526fd026e062805b80b61504343866e8133163c2c3858b2571025e2c3858b2475016e135805b075502462528158807b12cc0628a690079022e94184ed2509022600990c4810f0ff432f407f8b160f2a03ec13900f9011627b8292803b0a2c22a93a50f8a02bc4aa826104ba0c6429381bd030d000e00880070006487c8f280951e9900260f5909c800701fc00880450fb6007484c90a50b0e000c854828b0ab6126c4aa4003a14a156c0048003093607a4851401d80220074576406588361eca00ec01300fe0194008801d09e600e406180111e8a3d540e48f24803b00740454065802201261e1909e808b00440438065008a1f6c05292050092482a022c0450afe01b41ee404589e600740448091008a10543a4874d26c24f7c1bd8a9d089d02462ad809d00e248c2045c0130ab602340388f528113156c0f380712429019604387db00fe0044044909b2132429424e806481130a240088089093a485c00885b323c5022606b8d5f089a0334072408780fe004484f92110042481c043845b244605bc38484850161021e008909f0042481c908807f0512488c0b786fb03620844058408383f2425a03fc011212e00440fc4077803e0ee2038c59100e101d614481a280d3010400740118022005400f80691e39003e1af8027001d01862aa806080d301fc57b4061876627ca02bc01503c101262798a38808b105432d403d8bde00a42598469054e045c044820c806b4324015c41b03b100762c08060802300543d4400b883e085c01e40098bd6155c01a400780120244043859509f6007413c4005800e001407840098016021c00480110426481a008c009010e2b5a005c009010e025a004c00b00120044022801d87fe2bb2005c009002201141ff83f7081a09d41b0801d0016013c01183f109221172005c04507fe09d401181a5002a3c040058f8c803b0024008804507fe09d41fb8361003a109c02787db25de4bb495f91530afa0a24a0a933906964a5a00ec009002201141ff8275003a00ac011810d07e20fcca0a86e526721aac0d8828900ed00ae0048011003a01141ff827500464124944809b07e24f9200ec009002201141ff8275003a008c0268074803b01141ff81bf06b60162008c0090132004400e821322f9007604c8a97002300241098099009100261b08069003a00ac04f800907ee1034027808b00ae004400c8f25093a0a242cd895680af3f740418fbe8057007403480990b2a028c04f802b1f4e3f0c10783f7008a10341fe8fcf1fb609547f085eb00ae3f641a18fdc805700ac00e83f706ea10ba015c069013200aa04fc0690849007603480a7003a01540f3401d814e01a404f83f7084e3f4c00e9204814f01a4051800907ee011420683fd04de3e9c7e98fdd1fb61ecc0cd8fd8801301a404c8008814701a405140a58fb6116204fc09900d2111c8be408384220a2424e895680d302640418069008a0ff400d80151dda3bd404f8ef6813744dc23d929c8133021c57682130136021c04c82d326fe0272051c423086d02860a791188137021c050809b042647c2050c087011502761378fdc8137021c51d4099810e109204bc26f1fad02560e08af681273e9c00c90048123021c046c26f04323eba045c26f1f9d022619f818a80ef455c03b9014810f01e410983be810b006c00f8fa48107008c21e4081883e1eca002c3fd09f6001203fc1a104ed01e600a801f00363b9a02ac427004e0154093839280ef083c09d4075a52e418497592ed0372160c0cb400b83de002a038c4030fa901b620a85870f4101a600f87cc80cb10541bf846f0445018603093e880c7004c844406188de4e6c1b94025804e029a000c00100490176000805c80bf00042d24057800207c2029c0010d6d014600081a8809f00043d3404d80021cba025c00113b5003e000800e8093008c1f7403d8f1e150a01cc039006d00ee0b18a8f069900e600a801f1e1100de0f19086806b00041ae94288067254c37b40038aae000c3d2403183b607dc02c402d9e76004c846402b8032421a005c5830281002684380191f8500162f78408800300243148009121a0214005854f08d200040028545005e002402c81010ba615dc30083e900ed0026000854f000a15140258009065e00ac034829f0532182c15d82b90c06016426180310076136426f81530aee01dc239849b08f2040c4a788c1116a158c01640318986153c301860b000200142a280330062136426f81530aee01dc23984790206253c2e28f94806700dc86e90cb217a43ec85382d511da204c43481b705d100c6040801f006e47fc91e82d523d500ae02580090a8a153c07a8621005500b600085c51172230445a82b7086a0eb2015c02d0096016400480f502fa00042a785451206174410f834f007a0ae4301803109be15dc03b85e1078a1042004c04b000200b401b854f00160014004854b006603640be80fb00b2123c26c84af095a1804099802b043e00ec01a812d02560f940318049010200e4029804d250a14c498f4049806e432c85e90fb201608d487c40358a9e1804015803b0a2e)) (q (ReplayFast.packedGroup 6 0x2a015c001050900860008021003e00cc0168285002a005c098846f0079008e1048092804300040048021003e024c01680350f1a0a14026804700e900861b0804f003e00b43c68075003a118401391e2803b00cc01a805d050900667a18efb1e9a3d4c0328f5080171c2403393f501a605aa000c03314c60004005806d23c9002e00c800a803741cc24b909280331624581400b8012000600b800b003647648fe8007003a001c91d82d5276a1b944d193df0d56445ca079035214a00647ee83ff1856000427c846f07ba05ac911401b8036424c00d800b0f6e07f200dc01b000e00b200dc0170016006c00f82d5042200d41ff85b7185613e41cd846f0056008c9e0827d018d006e00b8007004248bc003801a8043020c04f80168017005c00591d9005e47f2005c78d002e008400f800b0cae00d2005c0070b121eb404f90ab246a0754133823d08aa0064144828b1fc6446c25c923f0002154c00590368043020c00b802123b200be852806b000e0074037923a804300842c9866d010d00860178589010600c484991d323b6475c8ea93a9047a0ebc05485cb058e0b4c3c7849d09ca45dc01091090f0240a2018c02f0b12020c0038031007e42ac9179229246a07540548081033a4ea48c384e5206e2b0c88d403f807e126c57b403f85aa16249d440318422023491e402f8b12020c017909323b64ea416a82d323be1ebc8bb402f800e027c00d922e805b0794855402b8092051c03a402380920b744794021883e082a00ec01d247616248f7401d8b1a16148f4401b812a3d6a00bcf450026425200ac005009200541e38005803a001400b80c50035007600b80c50045006e0008034802f13bc00b8005004e024402c4017802e2ad400b801b0b12015c108801d2296505499c83591e51007600b801b00ae13a438f401b9276005e002802700a200ac00b8043005e00fc00e801b004245bc990828901e5008609e8020803b005c015802f007e00440189239008604f402d8643008a00b470091c1003a470a022c0110c862b7c389944f01c6487c91b801d245500fe86480131eed00be015802f002200e424b80a0807b2c7402c402f802e010c015803d005e011401f8078808b01cc8804043800a009c021842700ba0a1a01fc02f007e4aa495a91a105ae011201fc02f051626444aa81b9007d00f60158017002209ec8f6800500aa0a2c025913b2282161c01e404b8022001402a91e50b0e012a015c005004e014400b802b24fe49148c8813d05a6025c00280550f3e49aa015c017005643fc88e82d30b12014c89785e9090601f4892827b2266096c27c874d07ce01fa029c2d3275e4422015c5c300a616243de80631e65005e00b8939002e2ae403b802b002e13a44b84077802e15cc944402b8e0a005e0028027002e00ac89f912d22de014402dc28b220603cc16991712796021427f402b800a009c028802a807b122483b402b802e00ac88291310b3a450a015c547051616cc03b4017800a009c02d80510056005c8e2927f05a60a249d280f30b1e4c84042930c802f00f4015813d011603cc00b931f263606bc91d4017810a005a00ec58f0039022e0458085012f03cc940403d800a009c028803d00fa00ac09e80170115008607993cb05a6471a00bc0112416005c0108f3f05a64f2c2c790ee8117464493582d30f3d02160028043084e13ec25d405b800a009c02d8051011501f6042807c8117022c0b084970389022e27485890f7a1862042c05909020a7203ec4eb000901e68d292bd0512368a00dc58f003501ce017913b226a450c8a282d70d0608fa025c28d0dca115438c8413212a29948f5402f8b0e006a011c00500be112a00dc0730a72162498740058066001401182a107fe0212002c033000a006c01182a1005e13bc00383ff07fa0f5c0259119247211f4900404b800e012c886911b00f2445a025c00707ae0a54231809c8047008c004801b80220016002803300360a841ff81fe8037001401191d0800b00cc002804b05420ffc277801b1fd5012e01181dc800b00cc04b807d043a0a841f383ff07fa0014017808b033600c4025408b80363fa2025c04b2746022c9258fe5249a07d40e9408b811644cc87f912b07aa44ba025ca1f0a764ed2017c2a1043a031401785410d0e11a2017c029018a00bc1d583d3009500c601884830539022e30581bb0116464a002c0050251025e01183cc811b16342cb408985b2048a03cc28b0cf501ce2c68538808f0a2433d403d80e64be2015c56d2539008e2778023003f007c7888015212d007e00f81f88047008c01e802b008e007c0098f24808f0ee4839403580f20232015c0230066024c3d78039006a00ac1244035812600e401a802b803e004c7aa802b1e8500d602384710069011e85d90ad0836011a011c4ef0045016e3ed808880670efc576402380660f0404d8345006603141e0805b0066112c02680391582028c011808908e20292044c0891ee5008e01180171eb211c47a240338066024e04981991df5024e00a801320090216042809280ef159c89b40579eba004c85740539eda004c85f4033806624e4029805700eb0f2479240578782144400f89dd2109014e03b91088067014c03a805723fa480c900841b042e00cc575405780ae01d603a8097013211f491d40998512095c04c80131e89) (q (ReplayFast.packedGroup 3 0x1e34026849b0836085403a800d00f5002600b83b300123bec1768f53011e00d2004c3b3006a004c049808f05da428a003c00b0f1a001c0044003803e005c0198589000600ac013800b00aa00e400a800900c20b4c007937f1e85003e01a801d00bd000e01980410056002c0108f43004a3d44001800e804300ac005802500d20076009878d00064282005c0010016001600282848017007c00580210072186c01784990012006e011801680170124017802b004200b401b800b0002004c84a801b00520072005cf451e16002c77d402f806600ac00a802d005600bc01d8008805f009c000801c801713d42c28089042a) (ReplayFast.packedGroup 1 0x43c3878c800300445318001000a007c0198007000600ac005801700120054007800d00720b4c279801a801f0f0400c80710069003601a80130126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34168 : (runProg 6 (evenMask 217) (s34168,get4 s34168 0) p34168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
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
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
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
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h57 h68 h74 h82 h83 h85 h89 h104 h110 h111 h114 h119 h124 h126 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34168 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R Z7023 u119 119),(R u65 Z24 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R Z5001 u127 127),(R (R Z7520 u82 82) u89 89),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1960,Z5621,Z1960,Z1960⟩,⟨(R (R (R Z2993 u114 114) u124 124) u126 126),(R Z6333 u119 119),(R (R (R Z2993 u114 114) u124 124) u126 126),(R (R (R Z2993 u114 114) u124 124) u126 126)⟩⟩,⟨⟨Z330,Z4322,(R (R Z7184 u74 74) u119 119),Z330⟩,⟨Z1368,(R Z5182 u127 127),(R (R Z7629 u83 83) u119 119),Z1368⟩,⟨Z2165,(R (R Z5750 u124 124) u126 126),Z2165,Z2165⟩,⟨Z3184,(R Z6528 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z565,(R Z4586 u127 127),(R Z7295 u85 85),Z565⟩,⟨(R u32 Z1534 32),(R Z5360 u124 124),Z7780,(R u32 Z1534 32)⟩,⟨Z2341,(R (R Z5868 u126 126) u127 127),Z2341,Z2341⟩,⟨Z3517,(R Z6738 u68 68),Z3517,Z3517⟩⟩,⟨⟨Z764,(R (R Z4901 u124 124) u126 126),(R Z7403 u82 82),Z764⟩,⟨Z1796,(R Z5502 u127 127),Z1796,Z1796⟩,⟨(R u49 Z2687 49),(R Z6124 u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3771,(R (R Z6833 u68 68) u89 89),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z4102,(R Z7071 u89 89),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z5033 u124 124),(R Z7545 u82 82),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1999,(R Z5662 u127 127),Z1999,Z1999⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6364 u82 82),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z349,Z4390,(R (R Z7209 u74 74) u82 82),Z349⟩,⟨(R Z1411 u83 83),Z5213,(R Z7650 u85 85),(R Z1411 u83 83)⟩,⟨Z2208,Z5791,Z2208,Z2208⟩,⟨Z3318,Z6580,Z3318,Z3318⟩⟩,⟨⟨Z634,(R Z4690 u127 127),(R Z7322 u83 83),Z634⟩,⟨(R u32 Z1580 32),Z5391,(R Z7851 u119 119),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),(R Z5968 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3572,(R (R Z6762 u68 68) u74 74),Z3572,Z3572⟩⟩,⟨⟨(R u2 Z895 2),Z4926,(R Z7428 u85 85),(R u2 Z895 2)⟩,⟨Z1824,(R Z5530 u126 126),Z1824,Z1824⟩,⟨Z2754,(R (R Z6178 u74 74) u82 82),Z2754,Z2754⟩,⟨Z3830,(R Z6873 u68 68),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4182 u126 126),(R Z7101 u83 83),(R u65 Z231 65)⟩,⟨(R u96 Z1235 96),Z5067,(R (R Z7568 u83 83) u85 85),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z5698,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3078,(R (R Z6408 u83 83) u89 89),Z3078,Z3078⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),(R Z4458 u124 124),(R (R Z7226 u74 74) u83 83),(R (R Z405 u68 68) u104 104)⟩,⟨(R u96 Z1451 96),(R Z5267 u127 127),(R Z7689 u89 89),(R u96 Z1451 96)⟩,⟨(R Z2241 u111 111),(R Z5825 u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3393,Z6641,Z3393,Z3393⟩⟩,⟨⟨Z664,(R Z4783 u127 127),(R Z7340 u85 85),Z664⟩,⟨(R u96 Z1645 96),Z5423,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2512 113),(R Z6024 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3651,(R Z6792 u68 68),Z3651,Z3651⟩⟩,⟨⟨Z999,Z4943,(R Z7475 u119 119),Z999⟩,⟨Z1871,Z5555,Z1871,Z1871⟩,⟨Z2807,(R Z6212 u74 74),Z2807,Z2807⟩,⟨Z3869,Z6930,Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z288,Z4258,Z7128,Z288⟩,⟨Z1314,(R Z5137 u127 127),(R Z7598 u83 83),Z1314⟩,⟨Z2122,Z5728,Z2122,Z2122⟩,⟨(R (R Z3152 u126 126) u127 127),(R Z6464 u85 85),(R (R Z3152 u126 126) u127 127),(R (R Z3152 u126 126) u127 127)⟩⟩,⟨⟨Z531,Z4518,(R (R Z7247 u74 74) u89 89),Z531⟩,⟨Z1508,Z5313,(R Z7720 u89 89),Z1508⟩,⟨(R u112 Z2281 112),(R (R Z5851 u124 124) u127 127),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3455,Z6704,Z3455,Z3455⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4848 u127 127),Z7369,(R (R Z720 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5463 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,Z6072,Z2647,Z2647⟩,⟨Z3704,(R (R Z6809 u68 68) u83 83),Z3704,Z3704⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4973,(R (R (R Z7501 u82 82) u85 85) u89 89),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1920,(R Z5574 u124 124),Z1920,Z1920⟩,⟨(R (R Z2891 u104 104) u119 119),Z6272,(R (R Z2891 u104 104) u119 119),(R (R Z2891 u104 104) u119 119)⟩,⟨Z3974,(R Z6957 u82 82),Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4064,(R (R Z7049 u74 74) u119 119),(R u65 Z29 65)⟩,⟨Z1152,(R Z5011 u127 127),(R Z7525 u82 82),Z1152⟩,⟨(R (R Z1974 u104 104) u110 110),Z5634,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R (R Z2998 u114 114) u124 124) u126 126),Z6348,(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R (R Z2998 u114 114) u124 124) u126 126)⟩⟩,⟨⟨Z334,Z4338,(R (R Z7189 u74 74) u83 83),Z334⟩,⟨Z1374,(R Z5187 u124 124),(R (R Z7633 u85 85) u89 89),Z1374⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z5759 u126 126),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3229,Z6541,Z3229,Z3229⟩⟩,⟨⟨Z588,(R Z4618 u127 127),(R (R Z7307 u82 82) u83 83),Z588⟩,⟨(R u96 Z1548 96),Z5369,Z7801,(R u96 Z1548 96)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R (R Z5872 u124 124) u126 126) u127 127),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3524,(R (R Z6749 u68 68) u74 74),Z3524,Z3524⟩⟩,⟨⟨(R Z773 u111 111),Z4905,(R Z7413 u83 83),(R Z773 u111 111)⟩,⟨Z1800,(R (R Z5507 u124 124) u127 127),Z1800,Z1800⟩,⟨(R u49 Z2694 49),Z6136,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3794,(R (R Z6838 u68 68) u89 89),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4118 u127 127),(R (R Z7082 u82 82) u83 83),(R u65 Z129 65)⟩,⟨(R u32 Z1203 32),(R Z5044 u124 124),(R Z7551 u82 82),(R u32 Z1203 32)⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R Z5679 u127 127),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6372 u82 82),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z354,Z4406,(R (R Z7213 u74 74) u82 82),Z354⟩,⟨(R u32 Z1418 32),Z5225,(R Z7661 u85 85),(R u32 Z1418 32)⟩,⟨Z2219,(R Z5800 u126 126),Z2219,Z2219⟩,⟨Z3326,Z6596,Z3326,Z3326⟩⟩,⟨⟨Z646,(R Z4714 u126 126),(R Z7326 u83 83),Z646⟩,⟨(R u96 Z1600 96),Z5404,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R (R Z5980 u68 68) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3596,(R (R Z6768 u68 68) u89 89),Z3596,Z3596⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4930,(R Z7434 u89 89),(R (R Z957 u3 3) u17 17)⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨(R Z2759 u50 50),(R (R Z6186 u74 74) u85 85),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3847,(R Z6890 u89 89),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z247,Z4198,(R Z7108 u85 85),Z247⟩,⟨(R u96 Z1242 96),Z5091,(R (R Z7579 u83 83) u89 89),(R u96 Z1242 96)⟩,⟨Z2084,(R (R Z5705 u124 124) u126 126),Z2084,Z2084⟩,⟨Z3109,(R Z6420 u83 83),Z3109,Z3109⟩⟩,⟨⟨Z471,Z4474,(R (R (R Z7234 u74 74) u85 85) u119 119),Z471⟩,⟨Z1471,(R Z5283 u126 126),(R Z7694 u89 89),Z1471⟩,⟨(R u48 Z2248 48),(R Z5830 u126 126),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3399,Z6656,Z3399,Z3399⟩⟩,⟨⟨Z668,(R Z4798 u127 127),(R Z7346 u89 89),Z668⟩,⟨(R u96 Z1649 96),(R Z5430 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2516 113),(R Z6036 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3663,(R (R Z6796 u68 68) u82 82),Z3663,Z3663⟩⟩,⟨⟨Z1014,Z4947,(R (R (R Z7489 u82 82) u83 83) u85 85),Z1014⟩,⟨(R (R Z1894 u5 5) u33 33),Z5560,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2840,(R Z6223 u74 74),Z2840,Z2840⟩,⟨Z3875,Z6945,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4270,(R Z7159 u119 119),(R Z295 u66 66)⟩,⟨Z1327,(R Z5147 u127 127),(R Z7605 u83 83),Z1327⟩,⟨Z2133,(R Z5737 u127 127),Z2133,Z2133⟩,⟨(R Z3156 u126 126),(R (R Z6480 u85 85) u119 119),(R Z3156 u126 126),(R Z3156 u126 126)⟩⟩,⟨⟨Z543,Z4534,(R Z7255 u74 74),Z543⟩,⟨(R Z1516 u85 85),Z5332,(R Z7732 u89 89),(R Z1516 u85 85)⟩,⟨Z2306,(R Z5856 u127 127),Z2306,Z2306⟩,⟨Z3463,(R (R Z6717 u68 68) u82 82),Z3463,Z3463⟩⟩,⟨⟨Z735,Z4860,Z7380,Z735⟩,⟨(R (R Z1733 u33 33) u50 50),Z5475,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6088 u119 119),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3733,(R (R (R Z6814 u68 68) u83 83) u119 119),Z3733,Z3733⟩⟩,⟨⟨Z1099,Z4981,(R (R (R Z7508 u82 82) u85 85) u119 119),Z1099⟩,⟨Z1927,(R Z5579 u126 126),Z1927,Z1927⟩,⟨(R u113 Z2927 113),Z6288,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3990,(R (R Z6967 u83 83) u119 119),Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4074,(R Z7056 u85 85),(R u2 (R u1 Z36 1) 2)⟩,⟨Z1161,Z5016,(R Z7532 u82 82),Z1161⟩,⟨Z1980,(R (R Z5652 u126 126) u127 127),Z1980,Z1980⟩,⟨Z3009,(R (R Z6352 u82 82) u83 83),Z3009,Z3009⟩⟩,⟨⟨Z341,(R Z4358 u124 124),(R Z7201 u74 74),Z341⟩,⟨Z1378,(R (R Z5192 u126 126) u127 127),(R (R (R Z7639 u85 85) u89 89) u119 119),Z1378⟩,⟨Z2191,Z5775,Z2191,Z2191⟩,⟨Z3235,(R Z6556 u119 119),Z3235,Z3235⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R Z4646 u127 127),(R Z7311 u82 82),(R (R Z613 u68 68) u74 74)⟩,⟨Z1572,Z5374,Z7817,Z1572⟩,⟨(R u48 Z2351 48),Z5934,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3540,(R (R (R Z6753 u68 68) u74 74) u89 89),Z3540,Z3540⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4913,(R (R Z7419 u83 83) u119 119),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1812,Z5521,Z1812,Z1812⟩,⟨(R u113 Z2712 113),Z6152,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3821,(R Z6850 u68 68),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u2 Z154 2),Z4138,(R Z7086 u82 82),(R u2 Z154 2)⟩,⟨(R u32 Z1212 32),(R Z5051 u124 124),(R (R Z7557 u82 82) u119 119),(R u32 Z1212 32)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z5684 u124 124),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3056,(R (R Z6385 u82 82) u119 119),Z3056,Z3056⟩⟩,⟨⟨Z374,Z4422,(R (R Z7217 u74 74) u83 83),Z374⟩,⟨(R u32 Z1426 32),Z5241,(R Z7672 u85 85),(R u32 Z1426 32)⟩,⟨Z2229,(R Z5809 u126 126),Z2229,Z2229⟩,⟨Z3335,Z6612,Z3335,Z3335⟩⟩,⟨⟨Z651,(R (R Z4722 u124 124) u126 126),(R Z7330 u83 83),Z651⟩,⟨(R u96 Z1606 96),(R Z5412 u124 124),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R Z5992 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3616,(R (R Z6779 u68 68) u82 82),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z4935 u126 126),(R Z7442 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1846,(R Z5541 u127 127),Z1846,Z1846⟩,⟨(R (R Z2785 u114 114) u126 126),(R Z6193 u74 74),(R (R Z2785 u114 114) u126 126),(R (R Z2785 u114 114) u126 126)⟩,⟨Z3858,(R (R Z6904 u74 74) u83 83),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z263,Z4212,(R Z7115 u85 85),Z263⟩,⟨Z1255,Z5104,(R (R Z7585 u83 83) u89 89),Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z5714 u124 124),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3119,(R (R Z6436 u83 83) u119 119),Z3119,Z3119⟩⟩,⟨⟨Z475,Z4490,(R (R Z7239 u74 74) u89 89),Z475⟩,⟨Z1481,Z5299,(R (R Z7701 u89 89) u119 119),Z1481⟩,⟨(R u48 Z2255 48),(R Z5834 u127 127),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3433,Z6672,Z3433,Z3433⟩⟩,⟨⟨Z676,Z4814,(R Z7351 u89 89),Z676⟩,⟨(R u96 Z1653 96),Z5439,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R u113 Z2521 113) u114 114),(R Z6045 u82 82),(R (R u113 Z2521 113) u114 114),(R (R u113 Z2521 113) u114 114)⟩,⟨Z3670,(R (R Z6800 u68 68) u82 82),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z4956,(R (R Z7493 u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨Z1900,(R Z5564 u126 126),Z1900,Z1900⟩,⟨Z2846,Z6236,Z2846,Z2846⟩,⟨Z3879,(R Z6949 u82 82),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z300,Z4286,(R Z7169 u119 119),Z300⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5161,(R Z7616 u83 83),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2138,(R Z5742 u127 127),Z2138,Z2138⟩,⟨Z3165,(R Z6496 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z550,(R Z4550 u127 127),(R Z7275 u74 74),Z550⟩,⟨(R u32 Z1520 32),(R Z5337 u124 124),Z7739,(R u32 Z1520 32)⟩,⟨Z2312,(R (R Z5860 u124 124) u126 126),Z2312,Z2312⟩,⟨Z3488,(R Z6721 u68 68),Z3488,Z3488⟩⟩,⟨⟨Z742,(R Z4875 u127 127),(R Z7394 u119 119),Z742⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z5479 u126 126),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R (R Z2675 u114 114) u124 124),(R Z6104 u74 74),(R (R Z2675 u114 114) u124 124),(R (R Z2675 u114 114) u124 124)⟩,⟨Z3760,(R (R (R Z6818 u68 68) u85 85) u89 89),Z3760,Z3760⟩⟩,⟨⟨Z1104,Z4993,(R (R Z7512 u82 82) u89 89),Z1104⟩,⟨Z1932,(R Z5583 u127 127),Z1932,Z1932⟩,⟨(R Z2942 u89 89),(R Z6304 u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z4006,(R Z6974 u85 85),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z4084,Z7066,(R u2 (R u1 Z40 1) 2)⟩,⟨Z1172,(R Z5020 u127 127),(R Z7536 u82 82),Z1172⟩,⟨Z1991,Z5658,Z1991,Z1991⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6360 u82 82) u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z345,Z4374,(R (R Z7205 u74 74) u82 82),Z345⟩,⟨(R (R Z1407 u83 83) u89 89),Z5198,(R Z7645 u85 85),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2201,(R Z5785 u127 127),Z2201,Z2201⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6564,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z618,(R Z4670 u127 127),(R Z7318 u82 82),Z618⟩,⟨(R u32 Z1576 32),(R Z5379 u124 124),(R Z7838 u119 119),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R Z5956 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3561,(R (R Z6757 u68 68) u74 74),Z3561,Z3561⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4922,(R Z7424 u85 85),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1817,Z5526,Z1817,Z1817⟩,⟨Z2734,Z6164,Z2734,Z2734⟩,⟨Z3826,(R Z6869 u68 68),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z161,Z4154,(R (R Z7096 u83 83) u89 89),Z161⟩,⟨(R u32 Z1219 32),(R (R Z5055 u124 124) u127 127),(R (R Z7562 u82 82) u119 119),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z5694,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3067,(R Z6398 u82 82),Z3067,Z3067⟩⟩,⟨⟨Z382,Z4438,(R (R Z7221 u74 74) u83 83),Z382⟩,⟨(R u96 Z1440 96),(R Z5255 u124 124),(R (R Z7684 u85 85) u119 119),(R u96 Z1440 96)⟩,⟨(R Z2236 u111 111),(R (R Z5814 u124 124) u126 126),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3384,Z6628,Z3384,Z3384⟩⟩,⟨⟨Z656,(R (R Z4732 u126 126) u127 127),(R Z7334 u85 85),Z656⟩,⟨(R u32 Z1633 32),(R (R Z5416 u124 124) u127 127),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2482 112),(R Z6008 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3620,(R Z6783 u68 68),Z3620,Z3620⟩⟩,⟨⟨Z993,Z4939,Z7459,Z993⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5548 u124 124),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2795,(R Z6202 u74 74),Z2795,Z2795⟩,⟨Z3862,(R (R Z6913 u74 74) u119 119),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z281,Z4230,(R Z7122 u89 89),Z281⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5120,(R (R Z7593 u83 83) u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2115,(R Z5722 u124 124),Z2115,Z2115⟩,⟨(R Z3130 u57 57),(R (R Z6450 u85 85) u89 89),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z512,(R Z4506 u126 126),(R (R Z7243 u74 74) u89 89),Z512⟩,⟨Z1486,(R Z5307 u124 124),(R (R Z7708 u89 89) u119 119),Z1486⟩,⟨(R u112 Z2269 112),(R Z5846 u127 127),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3447,Z6688,Z3447,Z3447⟩⟩,⟨⟨Z694,(R Z4825 u127 127),Z7359,Z694⟩,⟨(R u96 Z1657 96),Z5455,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R Z2626 u83 83) u119 119),(R Z6056 u85 85),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3680,(R (R Z6804 u68 68) u82 82),Z3680,Z3680⟩⟩,⟨⟨Z1046,Z4967,(R (R (R Z7497 u82 82) u83 83) u119 119),Z1046⟩,⟨Z1907,(R Z5569 u124 124),Z1907,Z1907⟩,⟨Z2864,Z6256,Z2864,Z2864⟩,⟨Z3883,(R Z6953 u82 82),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z320,(R Z4306 u126 126),(R (R Z7177 u74 74) u89 89),Z320⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z5171 u127 127),(R (R Z7623 u83 83) u119 119),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2156,(R Z5746 u127 127),Z2156,Z2156⟩,⟨Z3176,(R Z6512 u89 89),Z3176,Z3176⟩⟩,⟨⟨Z560,Z4566,(R Z7290 u74 74),Z560⟩,⟨(R u32 Z1530 32),Z5353,(R Z7764 u119 119),(R u32 Z1530 32)⟩,⟨Z2319,(R Z5864 u126 126),Z2319,Z2319⟩,⟨Z3503,(R (R Z6731 u68 68) u74 74),Z3503,Z3503⟩⟩,⟨⟨Z748,(R Z4896 u126 126),(R (R Z7399 u82 82) u85 85),Z748⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z5493 u127 127),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2680 u114 114) u124 124),(R Z6114 u82 82),(R (R Z2680 u114 114) u124 124),(R (R Z2680 u114 114) u124 124)⟩,⟨Z3764,(R (R Z6827 u68 68) u85 85),Z3764,Z3764⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4997,(R (R Z7516 u82 82) u89 89),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1946,Z5592,Z1946,Z1946⟩,⟨Z2962,Z6320,Z2962,Z2962⟩,⟨Z4026,(R Z6990 u89 89),Z4026,Z4026⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R Z7027 u119 119),(R u65 Z25 65)⟩,⟨(R Z1147 u82 82),Z5002,(R (R Z7521 u82 82) u89 89),(R Z1147 u82 82)⟩,⟨Z1969,(R Z5623 u126 126),Z1969,Z1969⟩,⟨(R (R (R Z2994 u114 114) u124 124) u126 126),(R Z6336 u119 119),(R (R (R Z2994 u114 114) u124 124) u126 126),(R (R (R Z2994 u114 114) u124 124) u126 126)⟩⟩,⟨⟨Z331,Z4326,(R Z7185 u74 74),Z331⟩,⟨Z1369,Z5183,(R Z7630 u83 83),Z1369⟩,⟨Z2170,(R (R Z5751 u124 124) u127 127),Z2170,Z2170⟩,⟨Z3222,(R Z6532 u89 89),Z3222,Z3222⟩⟩,⟨⟨Z567,Z4594,(R Z7303 u119 119),Z567⟩,⟨(R u32 Z1535 32),(R Z5362 u127 127),Z7781,(R u32 Z1535 32)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z5869 u124 124) u126 126),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3519,(R Z6742 u68 68),Z3519,Z3519⟩⟩,⟨⟨Z767,(R (R Z4902 u124 124) u127 127),(R Z7404 u82 82),Z767⟩,⟨Z1797,(R Z5503 u124 124),Z1797,Z1797⟩,⟨(R u49 Z2688 49),(R Z6127 u89 89),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3773,(R (R (R Z6835 u68 68) u89 89) u119 119),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4106,(R Z7078 u119 119),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R Z1199 u83 83) u119 119),(R Z5034 u126 126),(R (R Z7548 u82 82) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2001,Z5668,Z2001,Z2001⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6365 u82 82),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z351,Z4394,(R (R Z7210 u74 74) u82 82),Z351⟩,⟨(R (R Z1412 u83 83) u89 89),Z5217,(R Z7652 u85 85),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2209,Z5792,Z2209,Z2209⟩,⟨Z3320,Z6584,Z3320,Z3320⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z4702 u126 126),(R Z7323 u83 83),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5393,Z7852,(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),(R (R Z5974 u68 68) u82 82),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3589,(R (R Z6763 u68 68) u74 74),Z3589,Z3589⟩⟩,⟨⟨(R u2 Z897 2),Z4927,(R (R Z7430 u85 85) u119 119),(R u2 Z897 2)⟩,⟨Z1828,(R Z5531 u127 127),Z1828,Z1828⟩,⟨(R Z2755 u50 50),(R (R Z6180 u74 74) u82 82),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3831,(R Z6883 u68 68),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4186 u127 127),(R (R Z7103 u83 83) u119 119),(R u65 Z233 65)⟩,⟨(R u96 Z1236 96),(R Z5072 u127 127),(R (R Z7569 u83 83) u85 85),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),(R Z5700 u126 126),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3105,(R Z6412 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z443 65),(R Z4462 u126 126),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u65 Z443 65)⟩,⟨(R u96 Z1456 96),(R Z5274 u124 124),(R Z7691 u89 89),(R u96 Z1456 96)⟩,⟨Z2242,(R Z5827 u127 127),Z2242,Z2242⟩,⟨Z3394,Z6644,Z3394,Z3394⟩⟩,⟨⟨Z665,Z4784,(R Z7341 u85 85),Z665⟩,⟨(R u96 Z1646 96),Z5426,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2513 113),(R Z6028 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3652,(R (R (R Z6793 u68 68) u82 82) u83 83),Z3652,Z3652⟩⟩,⟨⟨Z1005,Z4944,(R Z7483 u119 119),Z1005⟩,⟨Z1873,(R Z5557 u126 126),Z1873,Z1873⟩,⟨(R Z2809 u51 51),(R Z6216 u74 74),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3872,(R Z6932 u82 82),Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z289,Z4260,(R Z7133 u119 119),Z289⟩,⟨Z1315,Z5139,(R (R Z7601 u83 83) u119 119),Z1315⟩,⟨Z2125,(R Z5730 u126 126),Z2125,Z2125⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z6468 u85 85),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4522,(R Z7248 u74 74),(R (R Z533 u3 3) u9 9)⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5324 u124 124),(R Z7721 u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z5852 u126 126) u127 127),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3456,Z6708,Z3456,Z3456⟩⟩,⟨⟨(R Z721 u110 110),Z4850,(R Z7373 u119 119),(R Z721 u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5464,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2648,Z6074,Z2648,Z2648⟩,⟨Z3706,(R (R Z6810 u68 68) u83 83),Z3706,Z3706⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z4976 u124 124),(R (R Z7503 u82 82) u85 85),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1922,(R Z5576 u127 127),Z1922,Z1922⟩,⟨(R Z2892 u104 104),Z6276,(R Z2892 u104 104),(R Z2892 u104 104)⟩,⟨Z3978,(R Z6958 u82 82),Z3978,Z3978⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R Z7050 u74 74),(R u65 Z31 65)⟩,⟨Z1155,Z5013,(R (R Z7527 u82 82) u119 119),Z1155⟩,⟨(R (R Z1976 u104 104) u110 110),Z5643,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z2999,(R (R Z6349 u82 82) u83 83),Z2999,Z2999⟩⟩,⟨⟨Z335,Z4342,(R (R Z7191 u74 74) u89 89),Z335⟩,⟨Z1375,(R Z5188 u126 126),(R (R Z7634 u85 85) u89 89),Z1375⟩,⟨(R (R Z2185 u74 74) u110 110),Z5764,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3232,Z6544,Z3232,Z3232⟩⟩,⟨⟨Z590,Z4630,(R (R Z7308 u82 82) u85 85),Z590⟩,⟨(R u96 Z1556 96),(R Z5370 u124 124),(R Z7804 u119 119),(R u96 Z1556 96)⟩,⟨(R Z2347 u111 111),Z5914,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3525,(R (R (R Z6750 u68 68) u74 74) u82 82),Z3525,Z3525⟩⟩,⟨⟨(R Z774 u111 111),Z4907,(R Z7414 u83 83),(R Z774 u111 111)⟩,⟨Z1808,(R (R Z5508 u126 126) u127 127),Z1808,Z1808⟩,⟨(R u49 Z2698 49),Z6140,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3810,(R Z6842 u68 68),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z4126,(R (R Z7083 u82 82) u85 85),(R (R Z139 u68 68) u83 83)⟩,⟨(R u32 Z1206 32),(R Z5045 u126 126),(R (R Z7553 u82 82) u119 119),(R u32 Z1206 32)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5680,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R Z3051 u127 127),(R Z6377 u82 82),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z359,(R Z4410 u124 124),(R (R Z7214 u74 74) u82 82),Z359⟩,⟨(R u32 Z1419 32),Z5227,(R (R Z7663 u85 85) u119 119),(R u32 Z1419 32)⟩,⟨Z2223,Z5803,Z2223,Z2223⟩,⟨Z3328,Z6600,Z3328,Z3328⟩⟩,⟨⟨Z647,(R Z4716 u126 126),(R Z7327 u83 83),Z647⟩,⟨(R u96 Z1601 96),(R Z5405 u124 124),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R (R Z5984 u68 68) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3613,(R Z6770 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4931,(R Z7435 u89 89),(R (R Z958 u17 17) u51 51)⟩,⟨Z1840,Z5538,Z1840,Z1840⟩,⟨Z2776,(R (R Z6188 u74 74) u85 85),Z2776,Z2776⟩,⟨Z3852,(R Z6897 u119 119),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u2 Z258 2),Z4202,(R Z7110 u85 85),(R u2 Z258 2)⟩,⟨(R u96 Z1244 96),Z5093,(R (R Z7582 u83 83) u89 89),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z5706 u124 124) u127 127),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3113,(R Z6424 u83 83),Z3113,Z3113⟩⟩,⟨⟨Z472,Z4478,(R (R Z7235 u74 74) u85 85),Z472⟩,⟨Z1474,Z5288,(R Z7695 u89 89),Z1474⟩,⟨(R u48 Z2249 48),(R Z5831 u127 127),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3424,(R Z6660 u119 119),Z3424,Z3424⟩⟩,⟨⟨Z669,Z4802,(R Z7347 u89 89),Z669⟩,⟨(R u96 Z1650 96),Z5432,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2517 113),Z6039,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3665,(R (R Z6797 u68 68) u82 82),Z3665,Z3665⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),(R Z4949 u124 124),(R (R (R Z7490 u82 82) u83 83) u89 89),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5561,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2841,(R Z6224 u74 74),Z2841,Z2841⟩,⟨Z3876,(R (R Z6946 u82 82) u83 83),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4274,Z7160,(R Z296 u66 66)⟩,⟨Z1328,(R Z5156 u127 127),(R (R Z7608 u83 83) u119 119),Z1328⟩,⟨Z2134,Z5738,Z2134,Z2134⟩,⟨(R Z3157 u127 127),(R Z6484 u85 85),(R Z3157 u127 127),(R Z3157 u127 127)⟩⟩,⟨⟨Z544,Z4538,(R Z7262 u74 74),Z544⟩,⟨(R (R Z1517 u85 85) u89 89),Z5334,Z7735,(R (R Z1517 u85 85) u89 89)⟩,⟨Z2308,(R Z5857 u124 124),Z2308,Z2308⟩,⟨Z3464,(R (R Z6718 u68 68) u83 83),Z3464,Z3464⟩⟩,⟨⟨Z737,(R Z4865 u124 124),Z7381,Z737⟩,⟨Z1749,Z5476,Z1749,Z1749⟩,⟨(R (R Z2652 u50 50) u51 51),Z6092,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3756,(R (R Z6815 u68 68) u83 83),Z3756,Z3756⟩⟩,⟨⟨Z1100,Z4983,(R (R Z7509 u82 82) u85 85),Z1100⟩,⟨Z1929,(R Z5580 u127 127),Z1929,Z1929⟩,⟨(R u113 Z2930 113),Z6292,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3994,(R Z6969 u83 83),Z3994,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z4078,(R Z7057 u89 89),(R u2 (R u1 Z37 1) 2)⟩,⟨Z1163,Z5017,(R Z7533 u82 82),Z1163⟩,⟨Z1988,Z5655,Z1988,Z1988⟩,⟨Z3018,(R (R Z6356 u82 82) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z342,(R Z4362 u126 126),(R (R (R Z7202 u74 74) u82 82) u83 83),Z342⟩,⟨Z1379,Z5193,(R (R Z7640 u85 85) u89 89),Z1379⟩,⟨Z2192,(R Z5776 u124 124),Z2192,Z2192⟩,⟨Z3236,Z6557,Z3236,Z3236⟩⟩,⟨⟨(R Z614 u74 74),Z4650,(R Z7313 u82 82),(R Z614 u74 74)⟩,⟨(R u32 Z1573 32),Z5375,Z7820,(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),Z5946,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3555,(R (R Z6754 u68 68) u74 74),Z3555,Z3555⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4915,(R Z7420 u83 83),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1813,Z5522,Z1813,Z1813⟩,⟨(R u113 Z2713 113),(R Z6156 u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3823,(R (R Z6852 u68 68) u119 119),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z158,Z4142,(R Z7089 u82 82),Z158⟩,⟨(R u32 Z1215 32),(R Z5052 u126 126),(R Z7558 u82 82),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),(R Z5686 u127 127),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3060,(R (R Z6388 u82 82) u119 119),Z3060,Z3060⟩⟩,⟨⟨Z377,Z4426,(R (R Z7218 u74 74) u83 83),Z377⟩,⟨(R u32 Z1430 32),Z5250,(R (R Z7674 u85 85) u119 119),(R u32 Z1430 32)⟩,⟨Z2230,(R Z5810 u127 127),Z2230,Z2230⟩,⟨Z3337,(R Z6616 u119 119),Z3337,Z3337⟩⟩,⟨⟨Z652,(R (R Z4724 u124 124) u126 126),(R Z7331 u83 83),Z652⟩,⟨(R Z1624 u127 127),(R Z5413 u126 126),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u48 Z2463 48),(R Z5996 u68 68),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3617,(R (R Z6780 u68 68) u83 83),Z3617,Z3617⟩⟩,⟨⟨Z989,(R Z4936 u127 127),Z7451,Z989⟩,⟨Z1847,Z5543,Z1847,Z1847⟩,⟨(R (R Z2786 u114 114) u126 126),(R Z6194 u74 74),(R (R Z2786 u114 114) u126 126),(R (R Z2786 u114 114) u126 126)⟩,⟨Z3859,(R (R Z6905 u74 74) u85 85),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z267,Z4214,(R Z7117 u85 85),Z267⟩,⟨(R (R Z1275 u9 9) u17 17),Z5107,(R (R Z7586 u83 83) u89 89),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2110,(R Z5716 u127 127),Z2110,Z2110⟩,⟨Z3120,(R Z6440 u83 83),Z3120,Z3120⟩⟩,⟨⟨(R u2 Z477 2),Z4494,(R (R Z7240 u74 74) u89 89),(R u2 Z477 2)⟩,⟨Z1483,(R Z5301 u126 126),(R Z7702 u89 89),Z1483⟩,⟨(R u48 Z2259 48),(R (R Z5836 u124 124) u127 127),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3434,(R Z6676 u119 119),Z3434,Z3434⟩⟩,⟨⟨Z689,Z4815,Z7353,Z689⟩,⟨(R u96 Z1654 96),(R Z5440 u124 124),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2603 113),(R Z6046 u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3672,(R (R Z6801 u68 68) u82 82),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1040 u68 68) u83 83),Z4957,(R (R Z7494 u82 82) u83 83),(R (R Z1040 u68 68) u83 83)⟩,⟨Z1901,(R Z5565 u127 127),Z1901,Z1901⟩,⟨Z2847,(R Z6244 u83 83),Z2847,Z2847⟩,⟨Z3880,(R Z6950 u82 82),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z308,Z4290,(R (R Z7174 u74 74) u82 82),Z308⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z5163 u126 126),(R Z7617 u83 83),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2144,Z5743,Z2144,Z2144⟩,⟨Z3166,(R Z6500 u89 89),Z3166,Z3166⟩⟩,⟨⟨Z551,Z4554,(R Z7280 u74 74),Z551⟩,⟨(R u32 Z1521 32),(R Z5338 u126 126),Z7752,(R u32 Z1521 32)⟩,⟨Z2313,(R (R Z5861 u124 124) u127 127),Z2313,Z2313⟩,⟨Z3496,(R Z6725 u68 68),Z3496,Z3496⟩⟩,⟨⟨Z743,Z4879,Z7395,Z743⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5480 u127 127),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R Z2676 u114 114) u124 124),Z6108,(R (R Z2676 u114 114) u124 124),(R (R Z2676 u114 114) u124 124)⟩,⟨Z3761,(R (R Z6819 u68 68) u85 85),Z3761,Z3761⟩⟩,⟨⟨Z1105,Z4994,(R (R Z7513 u82 82) u89 89),Z1105⟩,⟨Z1934,(R (R Z5584 u124 124) u126 126),Z1934,Z1934⟩,⟨Z2946,(R Z6308 u89 89),Z2946,Z2946⟩,⟨Z4010,(R (R Z6978 u85 85) u119 119),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z4090,(R Z7068 u82 82),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z1195 u83 83) u85 85),(R Z5027 u126 126),(R Z7537 u82 82),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1993,Z5659,Z1993,Z1993⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6361 u82 82),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z346,Z4378,(R (R Z7206 u74 74) u82 82),Z346⟩,⟨(R (R Z1408 u83 83) u89 89),Z5202,(R Z7647 u85 85),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2203,(R (R Z5786 u124 124) u126 126),Z2203,Z2203⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6568,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z621,Z4674,(R Z7319 u82 82),Z621⟩,⟨(R u32 Z1577 32),(R Z5380 u126 126),(R Z7839 u119 119),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z5960 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3563,(R (R Z6758 u68 68) u74 74),Z3563,Z3563⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4923,(R Z7425 u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1818,Z5527,Z1818,Z1818⟩,⟨Z2748,Z6168,Z2748,Z2748⟩,⟨Z3827,(R (R Z6870 u68 68) u119 119),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4162,(R Z7097 u83 83),(R u65 Z221 65)⟩,⟨(R u32 Z1221 32),(R (R Z5056 u126 126) u127 127),(R (R Z7563 u82 82) u119 119),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),(R Z5695 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3068,(R Z6400 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4442,(R (R (R Z7223 u74 74) u83 83) u119 119),(R (R Z401 u68 68) u104 104)⟩,⟨(R u96 Z1444 96),(R Z5256 u126 126),(R Z7685 u85 85),(R u96 Z1444 96)⟩,⟨(R Z2237 u111 111),(R (R Z5815 u124 124) u127 127),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3385,Z6632,Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4750 u127 127),(R Z7335 u85 85),Z657⟩,⟨(R u32 Z1642 32),(R (R Z5417 u126 126) u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112),(R Z6012 u68 68),(R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2487 u104 104) u110 110) u111 111) 112)⟩,⟨Z3639,(R Z6785 u68 68),Z3639,Z3639⟩⟩,⟨⟨Z995,Z4940,Z7460,Z995⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5549 u126 126),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2796,(R Z6204 u74 74),Z2796,Z2796⟩,⟨Z3863,(R Z6914 u74 74),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z282,(R Z4242 u124 124),(R Z7123 u89 89),Z282⟩,⟨Z1307,(R Z5125 u126 126),(R Z7594 u83 83),Z1307⟩,⟨Z2116,(R Z5723 u126 126),Z2116,Z2116⟩,⟨(R Z3131 u57 57),(R (R Z6452 u85 85) u89 89),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z518,(R Z4510 u127 127),(R (R (R Z7244 u74 74) u89 89) u119 119),Z518⟩,⟨Z1489,(R Z5309 u127 127),(R Z7715 u89 89),Z1489⟩,⟨(R u112 Z2273 112),(R Z5847 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3451,(R Z6692 u119 119),Z3451,Z3451⟩⟩,⟨⟨Z695,Z4841,Z7360,Z695⟩,⟨(R u96 Z1658 96),Z5456,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2628,(R Z6060 u89 89),Z2628,Z2628⟩,⟨Z3699,(R (R Z6805 u68 68) u82 82),Z3699,Z3699⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4968,(R (R Z7498 u82 82) u83 83),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1911,(R Z5570 u126 126),Z1911,Z1911⟩,⟨Z2865,Z6260,Z2865,Z2865⟩,⟨Z3884,(R Z6954 u82 82),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z4310 u127 127),(R Z7178 u74 74),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z5176 u126 126),(R Z7626 u83 83),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2158,(R Z5747 u124 124),Z2158,Z2158⟩,⟨Z3180,(R Z6516 u89 89),Z3180,Z3180⟩⟩,⟨⟨Z562,Z4574,(R Z7291 u74 74),Z562⟩,⟨(R u32 Z1531 32),Z5355,Z7768,(R u32 Z1531 32)⟩,⟨Z2338,(R Z5865 u127 127),Z2338,Z2338⟩,⟨Z3505,(R (R Z6734 u68 68) u82 82),Z3505,Z3505⟩⟩,⟨⟨Z749,(R Z4897 u127 127),(R (R Z7400 u82 82) u89 89),Z749⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z5498 u127 127),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2681,(R Z6115 u82 82),Z2681,Z2681⟩,⟨Z3765,(R (R Z6828 u68 68) u85 85),Z3765,Z3765⟩⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z4998,(R (R Z7517 u82 82) u89 89),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1950,(R Z5597 u127 127),Z1950,Z1950⟩,⟨Z2965,Z6324,Z2965,Z2965⟩,⟨(R Z4038 u124 124),(R Z6991 u89 89),(R Z4038 u124 124),(R Z4038 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R (R Z7039 u74 74) u82 82),(R u65 Z26 65)⟩,⟨Z1148,Z5004,(R Z7522 u82 82),Z1148⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5624 u127 127),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R Z2996 u114 114) u124 124),Z6340,(R (R Z2996 u114 114) u124 124),(R (R Z2996 u114 114) u124 124)⟩⟩,⟨⟨Z332,Z4330,(R Z7186 u74 74),Z332⟩,⟨Z1370,(R Z5185 u126 126),(R Z7631 u83 83),Z1370⟩,⟨Z2176,(R (R Z5752 u126 126) u127 127),Z2176,Z2176⟩,⟨Z3223,Z6536,Z3223,Z3223⟩⟩,⟨⟨Z569,Z4598,Z7305,Z569⟩,⟨(R u96 Z1546 96),Z5363,(R Z7783 u119 119),(R u96 Z1546 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z5870 u124 124) u127 127),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3521,(R (R Z6744 u68 68) u119 119),Z3521,Z3521⟩⟩,⟨⟨Z771,(R (R Z4903 u126 126) u127 127),(R (R Z7407 u82 82) u119 119),Z771⟩,⟨Z1798,(R Z5505 u127 127),Z1798,Z1798⟩,⟨(R u49 Z2692 49),(R Z6128 u89 89),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3774,(R (R Z6836 u68 68) u89 89),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4110 u124 124),Z7080,(R u65 Z125 65)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5036,(R Z7549 u82 82),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2002,(R Z5669 u124 124),Z2002,Z2002⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z6367 u82 82),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z352,Z4398,(R (R (R Z7211 u74 74) u82 82) u119 119),Z352⟩,⟨Z1413,(R Z5221 u127 127),(R Z7659 u85 85),Z1413⟩,⟨Z2217,(R Z5794 u126 126),Z2217,Z2217⟩,⟨Z3322,(R Z6588 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z4706 u127 127),(R Z7324 u83 83),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),(R Z5394 u124 124),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),(R (R Z5976 u68 68) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3591,(R (R Z6765 u68 68) u82 82),Z3591,Z3591⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4928,(R Z7432 u85 85),(R (R Z905 u17 17) u50 50)⟩,⟨Z1832,Z5533,Z1832,Z1832⟩,⟨(R Z2756 u50 50),(R (R Z6182 u74 74) u83 83),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3832,(R Z6884 u74 74),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4190,(R Z7104 u83 83),(R u65 Z238 65)⟩,⟨(R u96 Z1238 96),Z5078,(R (R (R Z7574 u83 83) u85 85) u119 119),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R Z5702 u124 124),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3107,(R Z6415 u83 83),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z447 65),(R Z4466 u127 127),(R (R Z7228 u74 74) u85 85),(R u65 Z447 65)⟩,⟨(R Z1463 u124 124),(R Z5276 u127 127),(R Z7692 u89 89),(R Z1463 u124 124)⟩,⟨(R u48 Z2243 48),Z5828,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3395,Z6648,Z3395,Z3395⟩⟩,⟨⟨Z666,Z4785,(R Z7342 u85 85),Z666⟩,⟨(R u96 Z1647 96),Z5427,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2514 113),Z6032,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3656,(R (R (R Z6794 u68 68) u82 82) u85 85),Z3656,Z3656⟩⟩,⟨⟨Z1008,Z4945,(R Z7484 u119 119),Z1008⟩,⟨(R Z1892 u33 33),(R Z5558 u127 127),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R Z2810 u51 51),(R (R Z6220 u74 74) u119 119),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3873,(R Z6934 u85 85),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z293,Z4262,Z7135,Z293⟩,⟨Z1316,Z5143,(R Z7603 u83 83),Z1316⟩,⟨Z2128,(R Z5731 u127 127),Z2128,Z2128⟩,⟨(R (R Z3154 u126 126) u127 127),(R Z6472 u85 85),(R (R Z3154 u126 126) u127 127),(R (R Z3154 u126 126) u127 127)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4526,(R (R Z7253 u74 74) u119 119),(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5329,(R Z7724 u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨Z3460,Z6712,Z3460,Z3460⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4854,Z7375,(R (R Z723 u74 74) u110 110)⟩,⟨Z1712,(R Z5472 u127 127),Z1712,Z1712⟩,⟨(R (R Z2649 u50 50) u51 51),Z6076,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3708,(R (R Z6811 u68 68) u83 83),Z3708,Z3708⟩⟩,⟨⟨Z1095,(R Z4977 u126 126),(R (R Z7504 u82 82) u85 85),Z1095⟩,⟨Z1923,Z5577,Z1923,Z1923⟩,⟨(R u113 Z2921 113),(R Z6280 u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3982,(R (R Z6960 u83 83) u89 89),Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R Z7054 u82 82),(R u65 Z32 65)⟩,⟨Z1159,Z5014,(R Z7528 u82 82),Z1159⟩,⟨Z1977,(R Z5647 u124 124),Z1977,Z1977⟩,⟨Z3005,(R (R Z6350 u82 82) u83 83),Z3005,Z3005⟩⟩,⟨⟨Z336,Z4346,(R Z7194 u74 74),Z336⟩,⟨Z1376,(R Z5189 u127 127),(R (R Z7636 u85 85) u89 89),Z1376⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z5765 u124 124),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3233,Z6548,Z3233,Z3233⟩⟩,⟨⟨Z591,Z4634,(R (R Z7309 u82 82) u89 89),Z591⟩,⟨(R u96 Z1557 96),(R Z5371 u126 126),(R Z7813 u119 119),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z5922,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3528,(R (R (R Z6751 u68 68) u74 74) u83 83),Z3528,Z3528⟩⟩,⟨⟨(R Z775 u111 111),Z4909,(R Z7415 u83 83),(R Z775 u111 111)⟩,⟨Z1809,Z5514,Z1809,Z1809⟩,⟨(R u49 Z2699 49),Z6144,(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3813,(R Z6843 u68 68),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u2 Z152 2),Z4130,(R (R Z7084 u82 82) u89 89),(R u2 Z152 2)⟩,⟨(R u32 Z1209 32),(R Z5046 u127 127),(R Z7555 u82 82),(R u32 Z1209 32)⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),Z5681,(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩,⟨Z3054,(R Z6380 u82 82),Z3054,Z3054⟩⟩,⟨⟨Z360,(R Z4414 u126 126),(R (R (R Z7215 u74 74) u83 83) u85 85),Z360⟩,⟨(R u32 Z1420 32),Z5231,(R Z7666 u85 85),(R u32 Z1420 32)⟩,⟨Z2224,(R Z5805 u126 126),Z2224,Z2224⟩,⟨Z3331,Z6604,Z3331,Z3331⟩⟩,⟨⟨Z648,(R Z4718 u127 127),(R (R Z7328 u83 83) u119 119),Z648⟩,⟨(R u96 Z1603 96),(R Z5410 u126 126),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),(R (R Z5987 u68 68) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3614,(R Z6773 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4932,(R Z7438 u89 89),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1843,(R Z5539 u124 124),Z1843,Z1843⟩,⟨(R (R Z2781 u114 114) u126 126),(R (R Z6191 u74 74) u89 89),(R (R Z2781 u114 114) u126 126),(R (R Z2781 u114 114) u126 126)⟩,⟨Z3854,(R Z6902 u74 74),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z261,Z4206,(R Z7112 u85 85),Z261⟩,⟨(R u96 Z1245 96),(R Z5100 u126 126),(R (R Z7583 u83 83) u89 89),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z5707 u126 126) u127 127),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3114,(R Z6428 u83 83),Z3114,Z3114⟩⟩,⟨⟨(R u2 Z473 2),Z4482,(R (R Z7236 u74 74) u85 85),(R u2 Z473 2)⟩,⟨Z1475,(R Z5291 u127 127),(R Z7697 u89 89),Z1475⟩,⟨(R u48 Z2253 48),(R Z5832 u124 124),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3427,Z6664,Z3427,Z3427⟩⟩,⟨⟨Z670,Z4804,(R (R Z7349 u89 89) u119 119),Z670⟩,⟨(R u96 Z1651 96),Z5434,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2518 113),Z6040,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3666,(R (R Z6798 u68 68) u82 82),Z3666,Z3666⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z4950 u126 126),(R (R Z7491 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5562,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2843,(R Z6228 u74 74),Z2843,Z2843⟩,⟨Z3877,(R (R Z6947 u82 82) u85 85),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4278,(R Z7167 u119 119),(R Z298 u66 66)⟩,⟨Z1330,Z5158,(R Z7611 u83 83),Z1330⟩,⟨Z2135,Z5739,Z2135,Z2135⟩,⟨Z3163,(R Z6488 u85 85),Z3163,Z3163⟩⟩,⟨⟨Z545,(R Z4542 u124 124),(R Z7263 u74 74),Z545⟩,⟨(R (R Z1518 u85 85) u89 89),Z5335,Z7736,(R (R Z1518 u85 85) u89 89)⟩,⟨Z2309,(R Z5858 u126 126),Z2309,Z2309⟩,⟨Z3465,(R (R Z6719 u68 68) u85 85),Z3465,Z3465⟩⟩,⟨⟨Z739,(R Z4867 u127 127),Z7386,Z739⟩,⟨(R Z1759 u114 114),Z5477,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2664,Z6096,Z2664,Z2664⟩,⟨Z3758,(R (R Z6816 u68 68) u83 83),Z3758,Z3758⟩⟩,⟨⟨Z1101,Z4985,(R (R Z7510 u82 82) u85 85),Z1101⟩,⟨Z1930,(R Z5581 u124 124),Z1930,Z1930⟩,⟨(R u113 Z2933 113),(R Z6296 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3998,(R (R Z6971 u85 85) u89 89),Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4080,Z7058,(R u2 (R u1 Z38 1) 2)⟩,⟨Z1164,(R Z5018 u124 124),(R Z7534 u82 82),Z1164⟩,⟨Z1989,Z5656,Z1989,Z1989⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6357 u82 82) u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z343,(R Z4366 u127 127),(R (R (R Z7203 u74 74) u82 82) u85 85),Z343⟩,⟨Z1380,Z5196,(R (R Z7641 u85 85) u89 89),Z1380⟩,⟨Z2193,(R Z5778 u127 127),Z2193,Z2193⟩,⟨Z3264,Z6560,Z3264,Z3264⟩⟩,⟨⟨(R Z616 u68 68),(R Z4662 u124 124),(R Z7314 u82 82),(R Z616 u68 68)⟩,⟨(R u32 Z1574 32),Z5376,(R Z7828 u119 119),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),Z5950,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3559,(R (R Z6755 u68 68) u74 74),Z3559,Z3559⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4920 u127 127),(R Z7421 u83 83),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1814,Z5524,Z1814,Z1814⟩,⟨(R u113 Z2724 113),Z6159,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3824,(R Z6853 u68 68),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z159,Z4146,(R (R Z7091 u82 82) u119 119),Z159⟩,⟨(R u32 Z1216 32),(R Z5053 u127 127),(R Z7560 u82 82),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),Z5689,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3061,(R Z6392 u82 82),Z3061,Z3061⟩⟩,⟨⟨Z378,Z4430,(R (R Z7219 u74 74) u83 83),Z378⟩,⟨(R u32 Z1431 32),Z5252,(R Z7677 u85 85),(R u32 Z1431 32)⟩,⟨Z2231,(R Z5811 u124 124),Z2231,Z2231⟩,⟨Z3339,Z6620,Z3339,Z3339⟩⟩,⟨⟨Z653,(R (R Z4726 u124 124) u127 127),(R (R Z7332 u85 85) u89 89),Z653⟩,⟨(R u32 Z1627 32),(R Z5414 u127 127),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2465 48),(R Z6000 u68 68),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3618,(R (R Z6781 u68 68) u85 85),Z3618,Z3618⟩⟩,⟨⟨Z991,Z4937,Z7453,Z991⟩,⟨Z1852,Z5544,Z1852,Z1852⟩,⟨Z2789,(R Z6196 u74 74),Z2789,Z2789⟩,⟨Z3860,(R (R Z6906 u74 74) u89 89),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z276,Z4222,(R Z7119 u89 89),Z276⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5111,(R Z7590 u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2112,Z5720,Z2112,Z2112⟩,⟨Z3121,(R Z6444 u83 83),Z3121,Z3121⟩⟩,⟨⟨Z478,Z4498,(R (R Z7241 u74 74) u89 89),Z478⟩,⟨Z1484,Z5303,(R Z7703 u89 89),Z1484⟩,⟨(R u48 Z2260 48),(R (R Z5837 u126 126) u127 127),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3437,Z6680,Z3437,Z3437⟩⟩,⟨⟨Z692,Z4818,Z7355,Z692⟩,⟨(R u96 Z1655 96),(R Z5451 u124 124),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2604 113),(R Z6048 u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3675,(R (R (R Z6802 u68 68) u82 82) u119 119),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1041 u68 68) u82 82),(R Z4965 u127 127),(R (R Z7495 u82 82) u83 83),(R (R Z1041 u68 68) u82 82)⟩,⟨Z1905,Z5567,Z1905,Z1905⟩,⟨Z2853,(R Z6248 u85 85),Z2853,Z2853⟩,⟨Z3881,(R Z6951 u82 82),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z309,Z4298,(R (R Z7175 u74 74) u83 83),Z309⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5164 u127 127),(R (R Z7619 u83 83) u119 119),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2145,(R Z5744 u124 124),Z2145,Z2145⟩,⟨Z3167,(R Z6504 u89 89),Z3167,Z3167⟩⟩,⟨⟨Z557,Z4556,(R Z7281 u74 74),Z557⟩,⟨(R u32 Z1522 32),(R Z5339 u127 127),(R Z7755 u119 119),(R u32 Z1522 32)⟩,⟨Z2314,(R (R Z5862 u126 126) u127 127),Z2314,Z2314⟩,⟨Z3500,(R Z6726 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z745,(R Z4888 u127 127),Z7397,Z745⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨(R Z2677 u114 114),Z6111,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3762,(R (R Z6823 u68 68) u85 85),Z3762,Z3762⟩⟩,⟨⟨Z1114,Z4995,(R (R Z7514 u82 82) u89 89),Z1114⟩,⟨Z1937,(R (R Z5585 u124 124) u127 127),Z1937,Z1937⟩,⟨Z2958,Z6312,Z2958,Z2958⟩,⟨Z4014,(R Z6981 u85 85),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4094,(R Z7069 u83 83),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R Z5028 u127 127),(R Z7539 u82 82),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z1994,(R Z5660 u124 124),Z1994,Z1994⟩,⟨Z3041,(R Z6362 u82 82),Z3041,Z3041⟩⟩,⟨⟨Z347,Z4382,(R (R Z7207 u74 74) u82 82),Z347⟩,⟨(R Z1409 u89 89),Z5208,(R (R Z7648 u85 85) u119 119),(R Z1409 u89 89)⟩,⟨Z2204,(R (R Z5787 u124 124) u127 127),Z2204,Z2204⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6572,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z622,(R Z4682 u124 124),(R (R Z7320 u83 83) u85 85),Z622⟩,⟨(R u32 Z1578 32),(R Z5381 u127 127),(R Z7849 u119 119),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R (R Z5962 u68 68) u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3564,(R (R (R Z6760 u68 68) u74 74) u119 119),Z3564,Z3564⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4924,(R Z7426 u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1821,Z5528,Z1821,Z1821⟩,⟨Z2749,(R Z6172 u74 74),Z2749,Z2749⟩,⟨Z3828,(R Z6871 u68 68),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4166,(R Z7098 u83 83),(R u65 Z225 65)⟩,⟨(R u96 Z1229 96),Z5058,(R Z7565 u82 82),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),(R Z5696 u126 126),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3075,(R (R Z6402 u83 83) u85 85),Z3075,Z3075⟩⟩,⟨⟨(R Z403 u104 104),Z4446,(R (R Z7224 u74 74) u83 83),(R Z403 u104 104)⟩,⟨(R u96 Z1445 96),(R Z5257 u127 127),(R Z7687 u85 85),(R u96 Z1445 96)⟩,⟨(R Z2238 u111 111),(R (R Z5816 u126 126) u127 127),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3388,Z6636,Z3388,Z3388⟩⟩,⟨⟨Z658,(R Z4767 u127 127),(R Z7336 u85 85),Z658⟩,⟨(R u96 Z1643 96),Z5420,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6016 u68 68) u119 119),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3644,(R Z6787 u68 68),Z3644,Z3644⟩⟩,⟨⟨Z996,Z4941,Z7466,Z996⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5550 u127 127),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2797,(R Z6205 u74 74),Z2797,Z2797⟩,⟨Z3866,(R Z6915 u74 74),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z283,(R Z4250 u127 127),(R (R Z7124 u89 89) u119 119),Z283⟩,⟨Z1311,(R Z5126 u127 127),(R Z7595 u83 83),Z1311⟩,⟨Z2119,(R Z5724 u127 127),Z2119,Z2119⟩,⟨Z3150,(R Z6456 u85 85),Z3150,Z3150⟩⟩,⟨⟨Z519,(R Z4512 u127 127),(R (R Z7245 u74 74) u89 89),Z519⟩,⟨Z1490,(R (R Z5310 u124 124) u126 126),(R Z7716 u89 89),Z1490⟩,⟨(R u112 Z2275 112),(R Z5849 u127 127),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3452,(R Z6696 u119 119),Z3452,Z3452⟩⟩,⟨⟨Z697,Z4843,Z7364,Z697⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5459,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,Z6062,Z2645,Z2645⟩,⟨Z3701,(R (R (R Z6807 u68 68) u83 83) u89 89),Z3701,Z3701⟩⟩,⟨⟨(R Z1064 u17 17),Z4969,(R (R Z7499 u82 82) u83 83),(R Z1064 u17 17)⟩,⟨Z1912,(R Z5571 u127 127),Z1912,Z1912⟩,⟨Z2866,Z6268,Z2866,Z2866⟩,⟨Z3885,(R (R Z6955 u82 82) u119 119),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4314,(R Z7179 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨Z1360,(R Z5177 u127 127),(R (R Z7627 u83 83) u119 119),Z1360⟩,⟨Z2162,(R Z5748 u126 126),Z2162,Z2162⟩,⟨Z3181,(R (R Z6520 u89 89) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z563,(R Z4578 u124 124),(R Z7293 u82 82),Z563⟩,⟨(R u32 Z1532 32),Z5357,Z7769,(R u32 Z1532 32)⟩,⟨Z2339,(R (R Z5866 u124 124) u126 126),Z2339,Z2339⟩,⟨Z3506,(R (R Z6735 u68 68) u83 83),Z3506,Z3506⟩⟩,⟨⟨Z761,(R Z4898 u124 124),(R Z7401 u82 82),Z761⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5499,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2682 49),(R Z6116 u82 82),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3767,(R (R Z6830 u68 68) u89 89),Z3767,Z3767⟩⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R Z4999 u124 124),(R (R (R Z7518 u82 82) u89 89) u119 119),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1956,(R Z5605 u124 124),Z1956,Z1956⟩,⟨(R (R Z2967 u50 50) u57 57),Z6328,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨(R Z4046 u127 127),Z6999,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R (R Z7041 u74 74) u85 85),(R u65 Z28 65)⟩,⟨Z1149,Z5006,(R Z7524 u82 82),Z1149⟩,⟨(R (R Z1972 u104 104) u110 110),Z5628,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R Z2997 u114 114) u126 126),Z6344,(R (R Z2997 u114 114) u126 126),(R (R Z2997 u114 114) u126 126)⟩⟩,⟨⟨Z333,Z4334,(R (R Z7188 u74 74) u82 82),Z333⟩,⟨Z1371,(R Z5186 u127 127),(R Z7632 u83 83),Z1371⟩,⟨(R Z2183 u110 110),Z5757,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3224,Z6540,Z3224,Z3224⟩⟩,⟨⟨Z574,(R Z4610 u124 124),Z7306,Z574⟩,⟨(R u96 Z1547 96),Z5368,Z7796,(R u96 Z1547 96)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z5871 u126 126) u127 127),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3522,(R (R Z6748 u68 68) u74 74),Z3522,Z3522⟩⟩,⟨⟨(R Z772 u111 111),Z4904,(R Z7410 u82 82),(R Z772 u111 111)⟩,⟨Z1799,(R (R Z5506 u124 124) u126 126),Z1799,Z1799⟩,⟨(R u49 Z2693 49),Z6132,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3793,(R (R Z6837 u68 68) u89 89),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4114 u126 126),Z7081,(R u65 Z127 65)⟩,⟨Z1201,(R Z5041 u127 127),(R Z7550 u82 82),Z1201⟩,⟨Z2016,(R Z5671 u127 127),Z2016,Z2016⟩,⟨(R Z3049 u124 124),(R Z6368 u82 82),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z353,Z4402,(R (R Z7212 u74 74) u82 82),Z353⟩,⟨(R u32 Z1414 32),Z5223,(R Z7660 u85 85),(R u32 Z1414 32)⟩,⟨Z2218,(R Z5795 u127 127),Z2218,Z2218⟩,⟨Z3324,Z6592,Z3324,Z3324⟩⟩,⟨⟨Z645,(R Z4710 u124 124),(R Z7325 u83 83),Z645⟩,⟨(R u96 Z1599 96),(R Z5402 u127 127),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),(R (R Z5977 u68 68) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3595,(R (R Z6766 u68 68) u83 83),Z3595,Z3595⟩⟩,⟨⟨Z941,Z4929,(R Z7433 u85 85),Z941⟩,⟨Z1834,Z5534,Z1834,Z1834⟩,⟨(R Z2757 u50 50),(R (R Z6184 u74 74) u83 83),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3842,(R Z6887 u82 82),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4194,(R (R Z7107 u85 85) u89 89),(R Z244 u85 85)⟩,⟨(R u96 Z1241 96),(R Z5087 u127 127),(R (R Z7578 u83 83) u89 89),(R u96 Z1241 96)⟩,⟨Z2083,(R Z5704 u127 127),Z2083,Z2083⟩,⟨Z3108,(R Z6416 u83 83),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z450 65),Z4470,(R (R Z7231 u74 74) u85 85),(R u65 Z450 65)⟩,⟨Z1466,Z5281,(R (R Z7693 u89 89) u119 119),Z1466⟩,⟨(R u48 Z2247 48),(R Z5829 u124 124),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3397,Z6652,Z3397,Z3397⟩⟩,⟨⟨Z667,Z4793,(R Z7344 u89 89),Z667⟩,⟨(R u96 Z1648 96),(R Z5429 u126 126),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2515 113),(R Z6034 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3660,(R (R (R Z6795 u68 68) u82 82) u89 89),Z3660,Z3660⟩⟩,⟨⟨Z1009,Z4946,(R Z7485 u119 119),Z1009⟩,⟨(R (R Z1893 u5 5) u33 33),Z5559,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R Z2813 u51 51),(R Z6221 u74 74),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z3874,(R Z6935 u89 89),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4266,(R Z7148 u119 119),(R Z294 u66 66)⟩,⟨Z1317,(R Z5146 u126 126),(R Z7604 u83 83),Z1317⟩,⟨Z2131,Z5734,Z2131,Z2131⟩,⟨(R (R Z3155 u126 126) u127 127),(R Z6476 u85 85),(R (R Z3155 u126 126) u127 127),(R (R Z3155 u126 126) u127 127)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4530,(R Z7254 u74 74),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5330,(R Z7730 u89 89),(R Z1515 u89 89)⟩,⟨Z2300,(R Z5855 u126 126),Z2300,Z2300⟩,⟨Z3462,(R (R Z6714 u68 68) u74 74),Z3462,Z3462⟩⟩,⟨⟨Z724,(R Z4858 u127 127),Z7376,Z724⟩,⟨Z1723,Z5473,Z1723,Z1723⟩,⟨(R (R Z2650 u50 50) u51 51),Z6084,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3710,(R (R Z6812 u68 68) u83 83),Z3710,Z3710⟩⟩,⟨⟨Z1096,Z4979,(R (R Z7505 u82 82) u85 85),Z1096⟩,⟨Z1924,(R Z5578 u124 124),Z1924,Z1924⟩,⟨(R u113 Z2924 113),Z6284,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3986,(R Z6961 u83 83),Z3986,Z3986⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4070,(R Z7055 u83 83),(R (R u65 Z34 65) u66 66)⟩,⟨Z1160,Z5015,(R Z7529 u82 82),Z1160⟩,⟨Z1978,(R Z5649 u127 127),Z1978,Z1978⟩,⟨Z3006,(R (R Z6351 u82 82) u83 83),Z3006,Z3006⟩⟩,⟨⟨Z340,Z4354,(R Z7200 u74 74),Z340⟩,⟨Z1377,(R (R Z5191 u124 124) u127 127),(R (R Z7637 u85 85) u89 89),Z1377⟩,⟨Z2189,(R Z5767 u127 127),Z2189,Z2189⟩,⟨Z3234,Z6552,Z3234,Z3234⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R Z4642 u126 126),(R Z7310 u82 82),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1559 96),(R Z5372 u127 127),(R Z7814 u119 119),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),Z5930,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3533,(R (R (R Z6752 u68 68) u74 74) u85 85),Z3533,Z3533⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4911,(R Z7416 u83 83),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1811,(R Z5518 u124 124),Z1811,Z1811⟩,⟨(R u49 Z2700 49),Z6148,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3820,(R (R Z6844 u68 68) u119 119),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u2 Z153 2),Z4134,(R Z7085 u82 82),(R u2 Z153 2)⟩,⟨(R u32 Z1210 32),(R Z5050 u127 127),(R Z7556 u82 82),(R u32 Z1210 32)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),Z5683,(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩,⟨Z3055,(R Z6384 u82 82),Z3055,Z3055⟩⟩,⟨⟨Z366,(R Z4418 u127 127),(R (R (R Z7216 u74 74) u83 83) u89 89),Z366⟩,⟨(R u32 Z1425 32),Z5235,(R Z7670 u85 85),(R u32 Z1425 32)⟩,⟨Z2225,Z5807,Z2225,Z2225⟩,⟨Z3333,Z6608,Z3333,Z3333⟩⟩,⟨⟨Z650,(R Z4720 u127 127),(R Z7329 u83 83),Z650⟩,⟨(R u96 Z1604 96),(R Z5411 u127 127),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R (R Z5988 u68 68) u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3615,(R Z6777 u68 68),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z4934 u124 124),(R Z7441 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1844,(R Z5540 u126 126),Z1844,Z1844⟩,⟨(R (R Z2782 u114 114) u126 126),(R (R Z6192 u74 74) u89 89),(R (R Z2782 u114 114) u126 126),(R (R Z2782 u114 114) u126 126)⟩,⟨Z3855,(R (R Z6903 u74 74) u82 82),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z262,Z4210,(R (R Z7114 u85 85) u119 119),Z262⟩,⟨(R u96 Z1247 96),(R Z5101 u127 127),(R (R (R Z7584 u83 83) u89 89) u119 119),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5713,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3115,(R Z6432 u83 83),Z3115,Z3115⟩⟩,⟨⟨(R u2 Z474 2),Z4486,(R (R Z7238 u74 74) u89 89),(R u2 Z474 2)⟩,⟨Z1477,(R Z5297 u127 127),(R Z7699 u89 89),Z1477⟩,⟨(R u48 Z2254 48),(R Z5833 u126 126),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3432,Z6668,Z3432,Z3432⟩⟩,⟨⟨Z671,(R Z4812 u127 127),(R Z7350 u89 89),Z671⟩,⟨(R u96 Z1652 96),Z5436,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2519 113),Z6044,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3668,(R (R Z6799 u68 68) u82 82),Z3668,Z3668⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),(R Z4951 u127 127),(R (R Z7492 u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨Z1899,(R Z5563 u124 124),Z1899,Z1899⟩,⟨Z2844,(R Z6232 u74 74),Z2844,Z2844⟩,⟨Z3878,(R (R Z6948 u82 82) u89 89),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4282,(R Z7168 u119 119),(R Z299 u66 66)⟩,⟨Z1333,Z5160,(R Z7615 u83 83),Z1333⟩,⟨Z2136,(R Z5741 u126 126),Z2136,Z2136⟩,⟨Z3164,(R Z6492 u85 85),Z3164,Z3164⟩⟩,⟨⟨Z548,(R Z4546 u126 126),(R (R Z7268 u74 74) u119 119),Z548⟩,⟨Z1519,Z5336,(R Z7737 u119 119),Z1519⟩,⟨Z2310,(R Z5859 u127 127),Z2310,Z2310⟩,⟨Z3467,(R (R Z6720 u68 68) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z741,Z4871,(R Z7393 u119 119),Z741⟩,⟨(R (R Z1761 u66 66) u114 114),(R Z5478 u124 124),(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨Z2673,Z6100,Z2673,Z2673⟩,⟨Z3759,(R (R Z6817 u68 68) u83 83),Z3759,Z3759⟩⟩,⟨⟨Z1102,Z4992,(R (R Z7511 u82 82) u85 85),Z1102⟩,⟨Z1931,(R Z5582 u126 126),Z1931,Z1931⟩,⟨(R u113 Z2936 113),(R Z6300 u83 83),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4002,(R Z6972 u85 85),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z4082,(R Z7064 u119 119),(R u2 (R u1 Z39 1) 2)⟩,⟨Z1167,(R Z5019 u126 126),(R (R Z7535 u82 82) u119 119),Z1167⟩,⟨Z1990,Z5657,Z1990,Z1990⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6359 u82 82) u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z344,Z4370,(R (R (R Z7204 u74 74) u82 82) u89 89),Z344⟩,⟨Z1385,Z5197,(R Z7643 u85 85),Z1385⟩,⟨Z2200,(R Z5784 u126 126),Z2200,Z2200⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6561,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z4666 u126 126),(R (R Z7316 u82 82) u119 119),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1575 32),Z5378,Z7832,(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R Z5955 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3560,(R (R Z6756 u68 68) u74 74),Z3560,Z3560⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4921,(R Z7422 u83 83),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1815,Z5525,Z1815,Z1815⟩,⟨(R (R Z2731 u85 85) u119 119),Z6160,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3825,(R Z6854 u68 68),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z160,Z4150,(R Z7094 u82 82),Z160⟩,⟨(R u32 Z1218 32),(R (R Z5054 u124 124) u126 126),(R (R Z7561 u82 82) u119 119),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),(R Z5692 u127 127),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3066,(R Z6396 u82 82),Z3066,Z3066⟩⟩,⟨⟨Z379,Z4434,(R (R Z7220 u74 74) u83 83),Z379⟩,⟨(R u32 Z1432 32),Z5254,(R (R Z7683 u85 85) u119 119),(R u32 Z1432 32)⟩,⟨Z2235,(R Z5813 u127 127),Z2235,Z2235⟩,⟨Z3341,Z6624,Z3341,Z3341⟩⟩,⟨⟨Z654,(R (R Z4730 u126 126) u127 127),(R Z7333 u85 85),Z654⟩,⟨(R u32 Z1629 32),(R (R Z5415 u124 124) u126 126),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R Z6004 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3619,(R (R Z6782 u68 68) u89 89),Z3619,Z3619⟩⟩,⟨⟨Z992,Z4938,Z7454,Z992⟩,⟨(R Z1865 u104 104),Z5547,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2790,(R Z6200 u74 74),Z2790,Z2790⟩,⟨Z3861,(R Z6907 u74 74),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z277,Z4226,(R Z7120 u89 89),Z277⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z5114 u127 127),(R Z7591 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2113,Z5721,Z2113,Z2113⟩,⟨Z3125,(R Z6448 u83 83),Z3125,Z3125⟩⟩,⟨⟨(R u2 Z479 2),(R Z4502 u124 124),(R (R Z7242 u74 74) u89 89),(R u2 Z479 2)⟩,⟨Z1485,(R Z5306 u127 127),(R Z7704 u89 89),Z1485⟩,⟨(R u48 Z2261 48),(R Z5842 u127 127),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3439,Z6684,Z3439,Z3439⟩⟩,⟨⟨Z693,Z4822,Z7357,Z693⟩,⟨(R u96 Z1656 96),(R Z5453 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2615 113),(R Z6052 u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3677,(R (R Z6803 u68 68) u82 82),Z3677,Z3677⟩⟩,⟨⟨Z1044,Z4966,(R (R Z7496 u82 82) u83 83),Z1044⟩,⟨Z1906,Z5568,Z1906,Z1906⟩,⟨Z2856,(R Z6252 u89 89),Z2856,Z2856⟩,⟨Z3882,(R Z6952 u82 82),Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z310,(R Z4302 u124 124),(R (R Z7176 u74 74) u85 85),Z310⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5168,(R Z7621 u83 83),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2146,(R Z5745 u126 126),Z2146,Z2146⟩,⟨Z3175,(R Z6508 u89 89),Z3175,Z3175⟩⟩,⟨⟨Z559,Z4562,(R Z7284 u74 74),Z559⟩,⟨(R u32 Z1523 32),Z5352,(R Z7759 u119 119),(R u32 Z1523 32)⟩,⟨Z2315,(R Z5863 u124 124),Z2315,Z2315⟩,⟨Z3501,(R (R Z6727 u68 68) u119 119),Z3501,Z3501⟩⟩,⟨⟨Z747,(R Z4895 u124 124),(R (R Z7398 u82 82) u83 83),Z747⟩,⟨Z1770,(R Z5487 u127 127),Z1770,Z1770⟩,⟨(R (R Z2678 u114 114) u124 124),Z6112,(R (R Z2678 u114 114) u124 124),(R (R Z2678 u114 114) u124 124)⟩,⟨Z3763,(R (R (R Z6825 u68 68) u85 85) u119 119),Z3763,Z3763⟩⟩,⟨⟨Z1121,Z4996,(R (R Z7515 u82 82) u89 89),Z1121⟩,⟨Z1943,(R (R Z5586 u126 126) u127 127),Z1943,Z1943⟩,⟨Z2959,Z6316,Z2959,Z2959⟩,⟨Z4018,(R Z6989 u89 89),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z4098,(R Z7070 u85 85),(R u2 (R u1 Z43 1) 2)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5030,(R (R Z7542 u82 82) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1996,(R Z5661 u126 126),Z1996,Z1996⟩,⟨Z3045,(R Z6363 u82 82),Z3045,Z3045⟩⟩,⟨⟨Z348,Z4386,(R (R Z7208 u74 74) u82 82),Z348⟩,⟨(R (R Z1410 u83 83) u89 89),Z5211,(R Z7649 u85 85),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2205,(R (R Z5788 u126 126) u127 127),Z2205,Z2205⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6576,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z628,(R Z4686 u126 126),(R (R Z7321 u83 83) u89 89),Z628⟩,⟨(R u32 Z1579 32),(R Z5389 u127 127),(R Z7850 u119 119),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),(R (R Z5964 u68 68) u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3566,(R (R Z6761 u68 68) u74 74),Z3566,Z3566⟩⟩,⟨⟨Z894,Z4925,(R Z7427 u85 85),Z894⟩,⟨Z1822,(R Z5529 u124 124),Z1822,Z1822⟩,⟨Z2750,(R Z6176 u74 74),Z2750,Z2750⟩,⟨Z3829,(R Z6872 u68 68),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4178 u124 124),(R Z7099 u83 83),(R u65 Z227 65)⟩,⟨(R u96 Z1232 96),Z5061,(R Z7566 u82 82),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R Z5697 u127 127),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3077,(R (R Z6404 u83 83) u85 85),Z3077,Z3077⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z4454,(R (R Z7225 u74 74) u83 83),(R (R Z404 u68 68) u104 104)⟩,⟨(R u96 Z1450 96),Z5263,(R Z7688 u89 89),(R u96 Z1450 96)⟩,⟨(R Z2240 u111 111),Z5824,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3392,(R Z6640 u119 119),Z3392,Z3392⟩⟩,⟨⟨Z660,Z4772,(R (R Z7339 u85 85) u119 119),Z660⟩,⟨(R u96 Z1644 96),Z5422,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2511 113),(R Z6020 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3649,(R (R Z6789 u68 68) u119 119),Z3649,Z3649⟩⟩,⟨⟨Z997,Z4942,Z7467,Z997⟩,⟨(R (R Z1870 u68 68) u104 104),Z5551,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2803,(R Z6208 u74 74),Z2803,Z2803⟩,⟨Z3868,(R Z6918 u82 82),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z287,Z4254,(R Z7125 u89 89),Z287⟩,⟨Z1312,Z5132,(R Z7597 u83 83),Z1312⟩,⟨Z2121,Z5727,Z2121,Z2121⟩,⟨Z3151,(R Z6460 u85 85),Z3151,Z3151⟩⟩,⟨⟨Z522,Z4514,(R (R Z7246 u74 74) u89 89),Z522⟩,⟨Z1502,(R (R Z5312 u126 126) u127 127),(R (R Z7719 u89 89) u119 119),Z1502⟩,⟨(R u112 Z2279 112),(R (R Z5850 u124 124) u126 126),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3454,(R Z6700 u119 119),Z3454,Z3454⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R Z4846 u124 124),Z7368,(R (R Z719 u74 74) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5462 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2646,Z6064,Z2646,Z2646⟩,⟨Z3703,(R (R Z6808 u68 68) u83 83),Z3703,Z3703⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4971,(R (R Z7500 u82 82) u83 83),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1919,Z5573,Z1919,Z1919⟩,⟨(R (R Z2890 u104 104) u119 119),Z6270,(R (R Z2890 u104 104) u119 119),(R (R Z2890 u104 104) u119 119)⟩,⟨Z3886,(R Z6956 u82 82),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z329,Z4318,(R Z7181 u74 74),Z329⟩,⟨Z1362,Z5179,(R (R Z7628 u83 83) u119 119),Z1362⟩,⟨Z2164,(R Z5749 u127 127),Z2164,Z2164⟩,⟨Z3182,(R Z6524 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z564,(R Z4582 u126 126),(R Z7294 u83 83),Z564⟩,⟨(R u32 Z1533 32),Z5359,Z7775,(R u32 Z1533 32)⟩,⟨Z2340,(R (R Z5867 u124 124) u127 127),Z2340,Z2340⟩,⟨Z3515,(R (R Z6736 u68 68) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z762,(R Z4900 u127 127),(R Z7402 u82 82),Z762⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z5501 u126 126),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2686 49),(R Z6120 u83 83),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3769,(R (R Z6831 u68 68) u89 89),Z3769,Z3769⟩⟩,⟨⟨(R Z1145 u85 85),(R Z5000 u126 126),(R (R Z7519 u82 82) u89 89),(R Z1145 u85 85)⟩,⟨Z1957,(R Z5607 u127 127),Z1957,Z1957⟩,⟨(R (R Z2971 u50 50) u57 57),Z6332,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z4050,Z7000,Z4050,Z4050⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34168 ok34168)
