import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s34209 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3342711) (lf 8707773021182350671910) (lf 548875)) (node (lf 8560118005452542083208) (lf 702645109585575960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15906513101) (lf 9298140900131284402234) (lf 15906513101) (lf 15906513101)) (node (lf 69827109511223) (lf 9076536749378697986056) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 112711552966797) (lf 954846689523949592) (lf 127557442535506) (lf 112711552966797)) (node (lf 12550840467) (lf 7896026204447548293148) (lf 12550840467) (lf 12550840467)) (node (lf 1098999269854716114) (lf 141296371138568) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727329366109) (lf 7748524300655548481548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 118207768879251) (lf 927836086473351212) (lf 118207768879251) (lf 118207768879251)) (node (lf 1531963) (lf 8043699237328807100446) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 115459526115348) (lf 14832853205) (lf 14832853205)) (node (lf 3408145) (lf 129751902421006) (lf 3408145) (lf 3408145))) (node (node (lf 270353) (lf 1135039055815114787) (lf 270353) (lf 270353)) (node (lf 1548449) (lf 9372026947921477763116) (lf 1548449) (lf 1548449)) (node (lf 7315742795) (lf 13557309514) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 7748380190965030502422) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 135251071254566) (lf 10134610055)) (node (lf 15906250925) (lf 7895963151853741735960) (lf 15906250925) (lf 15906250925)) (node (lf 936862535504150670) (lf 1135026961187029064) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140204310323415) (lf 9002920909869565952008) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 96216999387271) (lf 918820090991370268) (lf 137454792163436) (lf 96216999387271)) (node (lf 12416622757) (lf 8043708243428550230044) (lf 12416622757) (lf 12416622757)) (node (lf 972895731106496662) (lf 1125988426656464904) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089087) (lf 115458116829196) (lf 2089087) (lf 2089087))) (node (node (lf 84628054252200188107194376) (lf 1135002771931029550) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 7600842277067709333544) (lf 4094074909) (lf 4094074909)) (node (lf 6376054815) (lf 1157552657650221078) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 909817289648668692) (lf 3424537) (lf 3424537))) (node (node (lf 98967590600869) (lf 6198808649475800924176) (lf 98967590600869) (lf 98967590600869)) (node (lf 1736836) (lf 9150512897748741242926) (lf 1736836) (lf 1736836)) (node (lf 138554573168812) (lf 17248878696) (lf 138554573168812) (lf 138554573168812)) (node (lf 3342667) (lf 9076707893861119770646) (lf 3342667) (lf 3342667)))) (node (node (node (lf 92918464454791) (lf 756683906732064784) (lf 8707908146763358076998) (lf 92918464454791)) (node (lf 1360121175547961382) (lf 8043744270026546003992) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 16174948557) (lf 9372062995410194464846) (lf 16174948557) (lf 16174948557)) (node (lf 136905775456473) (lf 9076897037348888281096) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 82209907429036952849072140) (lf 774706000279396382) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639127) (lf 8855193846986918133790) (lf 12416639127) (lf 12416639127)) (node (lf 16711885015) (lf 1062938032141598732) (lf 16711885015) (lf 16711885015)) (node (lf 2105597) (lf 9529622542) (lf 2105597) (lf 2105597))) (node (node (lf 10404369013426501156874) (lf 981886979388424227) (lf 10404369013426501156874) (lf 10404369013426501156874)) (node (lf 4228341791) (lf 9371783751342576058408) (lf 4228341791) (lf 4228341791)) (node (lf 2105561) (lf 1125990077601628196) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 1098987168514752532) (lf 3260709) (lf 3260709))) (node (node (lf 127005875298439) (lf 9150296708473952649232) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535120453641) (lf 8043618185729653817398) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577896691) (lf 1157562559563251828) (lf 16577896691) (lf 16577896691)) (node (lf 3408225) (lf 9076545771971115532324) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1155085) (lf 1080943082922860560) (lf 115462277578826) (lf 1155085)) (node (lf 3288670225) (lf 8855148809891132719132) (lf 3288670225) (lf 3288670225)) (node (lf 981902380739747986) (lf 9372063002007264231514) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 69827243630651) (lf 7453160222693544607756) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 46732801187861) (lf 1134993975838007326) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639465) (lf 8043600158137004769310) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139083) (lf 747675612126429198) (lf 138003542139083) (lf 138003542139083)) (node (lf 3449251) (lf 7453376396575170412558) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 1144027563506122787) (lf 4228112407) (lf 4228112407)) (node (lf 17114325167) (lf 9150666016837537234984) (lf 17114325167) (lf 17114325167)) (node (lf 1108013067185733798) (lf 945864784204152902) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3359023) (lf 1126027458379579412) (lf 3359023) (lf 3359023))) (node (node (lf 97318121824421) (lf 8043618164838932889616) (lf 97318121824421) (lf 97318121824421)) (node (lf 13826097355) (lf 9150566945342316298294) (lf 13826097355) (lf 13826097355)) (node (lf 1675407239156768820) (lf 8707502788712033533960) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3285391) (lf 115459727441956) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 9224281855247157641254) (lf 1204359)) (node (lf 12483674284) (lf 6420178589958019465240) (lf 12483674284) (lf 12483674284)) (node (lf 15906480269) (lf 9372026955618059157562) (lf 15906480269) (lf 15906480269)) (node (lf 1684412239320891446) (lf 9076545756577952743432) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 918828892453732493) (lf 1134990677302861848) (lf 129756465823826) (lf 918828892453732493)) (node (lf 16308986039) (lf 7527109337371195686940) (lf 16308986039) (lf 16308986039)) (node (lf 65426781003799) (lf 1157516372826439688) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792889672121417788) (lf 9002902897670079692812) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118209782210711) (lf 1080958476085649452) (lf 118209782210711) (lf 118209782210711)) (node (lf 16845873339) (lf 9371873817837565493278) (lf 16845873339) (lf 16845873339)) (node (lf 14832804045) (lf 2105364) (lf 14832804045) (lf 14832804045)) (node (lf 3522833) (lf 135249460641806) (lf 3522833) (lf 3522833))) (node (node (lf 1319057) (lf 1144050653250650147) (lf 1319057) (lf 1319057)) (node (lf 2105529) (lf 7600878309163263246382) (lf 2105529) (lf 2105529)) (node (lf 68726792478765) (lf 1157562556744679498) (lf 68726792478765) (lf 68726792478765)) (node (lf 3547567) (lf 7453376400973216923670) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 7748542346939895201862) (lf 13355901063)) (node (lf 12684992653) (lf 6715425574329711493144) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 1144050653250650184) (lf 1712209) (lf 1712209)) (node (lf 9372063017957968363734) (lf 8707809033486695284744) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 113811198697607) (lf 963856087936163868) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443154597) (lf 9371909845535072895004) (lf 16443154597) (lf 16443154597)) (node (lf 1777753) (lf 141296639574028) (lf 1777753) (lf 1777753)) (node (lf 14093889002893308837950) (lf 129751768203276) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 7969822190145161576584) (lf 1080962874132160564) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107741) (lf 8855247895680004816936) (lf 8389107741) (lf 8389107741)) (node (lf 778333) (lf 1157560354231730198) (lf 778333) (lf 778333)) (node (lf 3195163) (lf 891803990382395412) (lf 3195163) (lf 3195163))) (node (node (lf 1368103) (lf 7600761199080276983824) (lf 1368103) (lf 1368103)) (node (lf 1468216364308684866) (lf 9150548926545760272430) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1974385) (lf 1157562558757945448) (lf 1974385) (lf 1974385)) (node (lf 3490127) (lf 9002956946363166375958) (lf 3490127) (lf 3490127)))) (node (node (node (lf 6198790635083801870468) (lf 810727102260609040) (lf 129755660517446) (lf 6198790635083801870468)) (node (lf 12819226791) (lf 9372080980121890029592) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 9372026969911710318676) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360920) (lf 7453124193896525578252) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 114908697059465) (lf 837756396002107422) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819292311) (lf 783713201413275678) (lf 12819292311) (lf 12819292311)) (node (lf 16711884953) (lf 1157559254048997388) (lf 16711884953) (lf 16711884953)) (node (lf 3187075) (lf 82472901722126) (lf 3187075) (lf 3187075))) (node (node (lf 4093878293) (lf 131948912115779) (lf 4093878293) (lf 4093878293)) (node (lf 8523341879) (lf 7896134297435675148328) (lf 8523341879) (lf 8523341879)) (node (lf 1153042465383121056) (lf 945847192018108454) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3211559) (lf 1044946171204288532) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981128999046) (lf 6862945479326081286160) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12101532535098593321030) (lf 1144014369366540342) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16846348531) (lf 7453115184498247565320) (lf 16846348531) (lf 16846348531)) (node (lf 3514795) (lf 8560181053094384680996) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42334217707533) (lf 1134986279256612880) (lf 127556905664586) (lf 42334217707533)) (node (lf 11879702697) (lf 6862945485923151052828) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 9372081028500401651824) (lf 1744981) (lf 1744981)) (node (lf 140204713140467) (lf 6125057699778824273932) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1243039680132513813) (lf 783718698635870248) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 8120639529) (lf 837756396941819934) (lf 8120639529) (lf 8120639529)) (node (lf 137453719216338) (lf 1157552657113350158) (lf 137453719216338) (lf 137453719216338)) (node (lf 3178761) (lf 9076689875064563744782) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 1135023662652096579) (lf 6375858207) (lf 6375858207)) (node (lf 499761) (lf 9372062974519473537064) (lf 499761) (lf 499761)) (node (lf 62129453998121) (lf 1062958374515998790) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506479) (lf 16778215444) (lf 3506479) (lf 3506479))) (node (node (lf 128104984289447) (lf 981863889644355600) (lf 128104984289447) (lf 128104984289447)) (node (lf 51132458688525) (lf 9372080996614564446262) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104933028053) (lf 747672307484491784) (lf 139104933028053) (lf 139104933028053)) (node (lf 3457393) (lf 129753378816036) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1122437) (lf 3187075) (lf 9076743931454231822374) (lf 1122437)) (node (lf 1523886) (lf 7600770210677578252312) (lf 1523886) (lf 1523886)) (node (lf 44535523106831) (lf 1117005965339246664) (lf 44535523106831) (lf 44535523106831)) (node (lf 136905775538359) (lf 108860778528776) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 43431850270731) (lf 756690503801831452) (lf 9076897078030818508882) (lf 43431850270731)) (node (lf 133053122248850) (lf 8043618171436002656284) (lf 133053122248850) (lf 133053122248850)) (node (lf 119311441748119) (lf 909801900177178632) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245757) (lf 8560199054298754662412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7896026205551489900690) (lf 810743594935025710) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 16845889723) (lf 8855419026968287068190) (lf 16845889723) (lf 16845889723)) (node (lf 14832738461) (lf 137449758998548) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 738672804676943892) (lf 3293461) (lf 3293461))) (node (node (lf 10773132750418941878306) (lf 6420151563962208682000) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 9445588753034933305504) (lf 927837185985019950) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68726792233005) (lf 14094180434) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293511) (lf 108861718052886) (lf 3293511) (lf 3293511)))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 9002920943954426413126) (lf 22541666230281)) (node (lf 130304007577765) (lf 8855256894083166552088) (lf 130304007577765) (lf 130304007577765)) (node (lf 7583965261) (lf 8043744299713359953998) (lf 7583965261) (lf 7583965261)) (node (lf 9372058511608756486326) (lf 127552476479496) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 927837190414786694) (lf 1116978477548199964) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 65424767508519) (lf 9371927859933582409756) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401625) (lf 1157515273583230988) (lf 5973401625) (lf 5973401625)) (node (lf 140754603163838) (lf 137448349712396) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 6107160605) (lf 1135006070465912884) (lf 6107160605) (lf 6107160605)) (node (lf 16980091067) (lf 8855256902879259574312) (lf 16980091067) (lf 16980091067)) (node (lf 729121) (lf 747687706754334756) (lf 729121) (lf 729121)) (node (lf 3391773) (lf 11140382740) (lf 3391773) (lf 3391773))) (node (node (lf 1324087980348203042) (lf 6641539514444890226704) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 118211393151111) (lf 9372026949020989390894) (lf 118211393151111) (lf 118211393151111)) (node (lf 111225898279994892218925104) (lf 1126029660020228204) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3277139) (lf 134150485868566) (lf 3277139) (lf 3277139)))) (node (node (node (lf 756688309946753158) (lf 79169669586960) (lf 134153707094086) (lf 756688309946753158)) (node (lf 1450033) (lf 6641539521041959993372) (lf 1450033) (lf 1450033)) (node (lf 1522266157846519874) (lf 9150666042126304673878) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445854496202495295672) (lf 9076437672385918910476) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7674638256168252850312) (lf 927828389891694622) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577388695) (lf 9371729702649489375262) (lf 16577388695) (lf 16577388695)) (node (lf 8255168603) (lf 88520215658510) (lf 8255168603) (lf 8255168603)) (node (lf 3252619) (lf 8707601871202370748430) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736230924) (lf 981896874993221699) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325111) (lf 8043744278822639026216) (lf 12819325111) (lf 12819325111)) (node (lf 1990887) (lf 11141390374) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 1107996566926999572) (lf 3326247) (lf 3326247))) (node (node (lf 57727112241189) (lf 774698305577123856) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979639883) (lf 9150512902146787754038) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056435) (lf 9002641686692668473352) (lf 2056435) (lf 2056435)) (node (lf 3228003) (lf 7748542328248197529636) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9887797121270329483274) (lf 711652306357305368) (lf 129755928952906) (lf 9887797121270329483274)) (node (lf 11879686289) (lf 774704902646890524) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230484) (lf 2105377) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1144052860663513274) (lf 7453232280287582666764) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 47832447000599) (lf 1080956277062393896) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639129) (lf 8043618172535514284062) (lf 12416639129) (lf 12416639129)) (node (lf 6241869901) (lf 1125988427059118094) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 9002920913168100835342) (lf 3178765) (lf 3178765))) (node (node (lf 87971601760398) (lf 1135024762163740707) (lf 87971601760398) (lf 87971601760398)) (node (lf 96718788214909369626001440) (lf 9297969755648862617644) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 136904835915945) (lf 1107994370789785670) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424567) (lf 7748371183765775745046) (lf 3424567) (lf 3424567))) (node (node (lf 97318121808009) (lf 9150512881256066826256) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249124504285802504204) (lf 1135009369000837178) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1135043461982863572) (lf 1107960283042840584) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3178869) (lf 9224471005331995918372) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 9597689991) (lf 3375485) (lf 9224416963235979001894) (lf 9597689991)) (node (lf 11068532865974057410596) (lf 6420223625954293252120) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 114912858300559) (lf 1135024762163740744) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905775440055) (lf 7748542312855034740744) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 43433863667727) (lf 819740897712562204) (lf 134155988795496) (lf 43433863667727)) (node (lf 64324987297813) (lf 9371783744745506291740) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 10805641224) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 9076707888363561631756) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1253401) (lf 963865983540641827) (lf 1253401) (lf 1253401)) (node (lf 4094124077) (lf 9372026940224896368670) (lf 4094124077) (lf 4094124077)) (node (lf 8523604059) (lf 747686058896179222) (lf 8523604059) (lf 8523604059)) (node (lf 3293463) (lf 945838390622994452) (lf 3293463) (lf 3293463))) (node (node (lf 99517413531813) (lf 7895891089861657165840) (lf 99517413531813) (lf 99517413531813)) (node (lf 14295867525) (lf 7822347324439237607470) (lf 14295867525) (lf 14295867525)) (node (lf 139104396091565) (lf 1126015366369067090) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490121) (lf 8560199059796312801302) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1188972293469110281) (lf 702640711203520528) (lf 8707809067571555745862) (lf 1188972293469110281)) (node (lf 1433647) (lf 927825091357114392) (lf 1433647) (lf 1433647)) (node (lf 7583965201) (lf 9371909873022863589454) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955257345633878072) (lf 9076861008551869251592) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9346855575561) (lf 1144000075715076124) (lf 9346855575561) (lf 9346855575561)) (node (lf 11437260579666835849238) (lf 6862945487022662680606) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 8120901705) (lf 945844441829752844) (lf 8120901705) (lf 8120901705)) (node (lf 1056893) (lf 738668406630416398) (lf 1056893) (lf 1056893))) (node (node (lf 6107160587) (lf 1135007169977434147) (lf 6107160587) (lf 6107160587)) (node (lf 12684992669) (lf 8043618178033072422952) (lf 12684992669) (lf 12684992669)) (node (lf 1810641) (lf 1157552658589745188) (lf 1810641) (lf 1810641)) (node (lf 3490079) (lf 945864778902454292) (lf 3490079) (lf 3490079))) (node (node (lf 127005875314855) (lf 7600770206279531741200) (lf 127005875314855) (lf 127005875314855)) (node (lf 117661570228358) (lf 8043618184630142189620) (lf 117661570228358) (lf 117661570228358)) (node (lf 1153054011597586608) (lf 16778215457) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3539285) (lf 7748380198661611896868) (lf 3539285) (lf 3539285)))) (node (node (node (lf 5033271307) (lf 963849490866135056) (lf 9224471024023693590598) (lf 5033271307)) (node (lf 7583703087) (lf 7526983236581629083676) (lf 7583703087) (lf 7583703087)) (node (lf 133605361361107) (lf 9150666044325327929434) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827377979451) (lf 1098955282677137420) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1728659) (lf 981871586225446942) (lf 1728659) (lf 1728659)) (node (lf 3825655861) (lf 8043591150937750011934) (lf 3825655861) (lf 3825655861)) (node (lf 8255135819) (lf 738668406630522894) (lf 8255135819) (lf 8255135819)) (node (lf 3318163) (lf 7453232281387094294542) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224588) (lf 1135019264605519939) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292335) (lf 8855419032465845207080) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 1157562554328760358) (lf 15638257831) (lf 15638257831)) (node (lf 3522857) (lf 1098993765584617492) (lf 3522857) (lf 3522857))) (node (node (lf 57727112224777) (lf 9371729694952907980816) (lf 57727112224777) (lf 57727112224777)) (node (lf 99740291233316286277107722) (lf 8855401025763917086774) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727597867061) (lf 7305550239107557474312) (lf 68727597867061) (lf 68727597867061)) (node (lf 3211625) (lf 9002920925262728740900) (lf 3211625) (lf 3211625)))) (node (node (node (lf 112711552868493) (lf 783709902542848024) (lf 137452510462026) (lf 112711552868493)) (node (lf 16174686353) (lf 8043564128240474112028) (lf 16174686353) (lf 16174686353)) (node (lf 134705007206611) (lf 1157502079175065608) (lf 134705007206611) (lf 134705007206611)) (node (lf 2072701) (lf 91268860657676) (lf 2072701) (lf 2072701))) (node (node (lf 1252047979033067543) (lf 819749694678155308) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622837) (lf 9371783745845017919518) (lf 16711622837) (lf 16711622837)) (node (lf 6241820701) (lf 91270269943828) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 115458251046926) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1117012562409111619) (lf 1318945) (lf 1318945)) (node (lf 1564833) (lf 8043699245025388494892) (lf 1564833) (lf 1564833)) (node (lf 131957033582760) (lf 945866983227408458) (lf 131957033582760) (lf 131957033582760)) (node (lf 3506491) (lf 9002749780780306956310) (lf 3506491) (lf 3506491))) (node (node (lf 128104447385737) (lf 9372080975723843518480) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480331) (lf 8043735281518988918842) (lf 15906480331) (lf 15906480331)) (node (lf 1135041812513849524) (lf 6125057697579801018376) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 3211639) (lf 9076689888258703278118) (lf 3211639) (lf 3211639)))))) (node (node (node (node (node (lf 141841429446666) (lf 3375481) (lf 111061815083046) (lf 141841429446666)) (node (lf 8560118009301034123400) (lf 7895909108658213191704) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14027432077) (lf 9371927876426256826426) (lf 14027432077) (lf 14027432077)) (node (lf 66528440148023) (lf 7748380183268449107976) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 774704907479523460) (lf 981868287690563608) (lf 9003056058540317540434) (lf 774704907479523460)) (node (lf 16308986037) (lf 8043600157037493141532) (lf 16308986037) (lf 16308986037)) (node (lf 1761367) (lf 725162012505718792) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 8560181039900245147660) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 118208171548823) (lf 954857684640227372) (lf 118208171548823) (lf 118208171548823)) (node (lf 8254906427) (lf 7896134291938117009438) (lf 8254906427) (lf 8254906427)) (node (lf 14832853197) (lf 141302814277652) (lf 14832853197) (lf 14832853197)) (node (lf 3440913) (lf 9076861011850404134926) (lf 3440913) (lf 3440913))) (node (node (lf 1319071) (lf 1135039055815114819) (lf 1319071) (lf 1319071)) (node (lf 2105533) (lf 9298276000423524368428) (lf 2105533) (lf 2105533)) (node (lf 8255266891) (lf 17248632906) (lf 8255266891) (lf 8255266891)) (node (lf 3473729) (lf 8707610882799672016918) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 137450094542886) (lf 11208351879)) (node (lf 12684992677) (lf 8043537104443686584344) (lf 12684992677) (lf 12684992677)) (node (lf 114363102478478) (lf 1144034160575987784) (lf 114363102478478) (lf 114363102478478)) (node (lf 140204310323383) (lf 9076707886164538376200) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 113809185431687) (lf 927827290380328988) (lf 9224480052113669275756) (lf 113809185431687)) (node (lf 16443187381) (lf 8043735265026314502172) (lf 16443187381) (lf 16443187381)) (node (lf 1108004270019068054) (lf 725157614727577612) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14093889002893577470014) (lf 9224317869750525509644) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 828750302635278472) (lf 918833285130903604) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8389107765) (lf 8855220874082240544808) (lf 8389107765) (lf 8389107765)) (node (lf 8523604047) (lf 10805755926) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 11006148628) (lf 3473689) (lf 3473689))) (node (node (lf 94569275629700) (lf 6420169578360718196752) (lf 94569275629700) (lf 94569275629700)) (node (lf 14228750468) (lf 9298086850338686091310) (lf 14228750468) (lf 14228750468)) (node (lf 131957301805228) (lf 1157559260223012968) (lf 131957301805228) (lf 131957301805228)) (node (lf 3457357) (lf 9224281846451064619030) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92918464454789) (lf 774698305241579536) (lf 127556637229126) (lf 92918464454789)) (node (lf 1360121175547961358) (lf 8855401009271242670104) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 14027432081) (lf 9372081009808703979598) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456441) (lf 9224479997138087886856) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 82209907429036952849072136) (lf 783713199668355102) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577405111) (lf 9150341752166807830558) (lf 16577405111) (lf 16577405111)) (node (lf 14564384921) (lf 10805673996) (lf 14564384921) (lf 14564384921)) (node (lf 2105593) (lf 1107963581577723918) (lf 2105593) (lf 2105593))) (node (node (lf 1270064576834273290) (lf 1135009369000722467) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 8523341883) (lf 927833887450136616) (lf 8523341883) (lf 8523341883)) (node (lf 1777825) (lf 1157562554194542628) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 1107994367903711252) (lf 3309861) (lf 3309861))) (node (node (lf 819750800968704134) (lf 9297870661063897497616) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 48933166964745) (lf 963870381587365942) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846332147) (lf 1126035157578367094) (lf 16846332147) (lf 16846332147)) (node (lf 3440993) (lf 9224119724561060380708) (lf 3440993) (lf 3440993)))) (node (node (node (lf 15944059559947) (lf 1116971880478433296) (lf 9002956974950468698186) (lf 15944059559947)) (node (lf 7583703081) (lf 9150296715071022415900) (lf 7583703081) (lf 7583703081)) (node (lf 1089988771796639890) (lf 9372081016405773746266) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 69827243499579) (lf 8559964867118130970636) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1243022086335823893) (lf 1144001175226703902) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 3825639449) (lf 8855256897381701435422) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 891801246435426318) (lf 138003407855819) (lf 138003407855819)) (node (lf 3482023) (lf 7748524301755060109326) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 981901273039798307) (lf 6375596055) (lf 6375596055)) (node (lf 17114325151) (lf 9298239969427482083368) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 1044943976006484038) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 15838576660) (lf 3408175) (lf 3408175))) (node (node (lf 101716168335525) (lf 918813493921644560) (lf 101716168335525) (lf 101716168335525)) (node (lf 14631403723) (lf 9150666024534118629430) (lf 14631403723) (lf 14631403723)) (node (lf 1675405039931916340) (lf 78074452492296) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3375473) (lf 9076743930354720194596) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 9798992004) (lf 3473785) (lf 8707809049979369701414) (lf 9798992004)) (node (lf 12483674284) (lf 6641539518842936737816) (lf 12483674284) (lf 12483674284)) (node (lf 8707854109071898132620) (lf 9298276008120105762874) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1684415537855774774) (lf 9224119709167897591816) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 918828892453707908) (lf 1134990677303123992) (lf 134154512400466) (lf 918828892453707908)) (node (lf 16308953235) (lf 7600896313666168111132) (lf 16308953235) (lf 16308953235)) (node (lf 65426780905495) (lf 891801246032773128) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792886373586534460) (lf 9076689873965052117004) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 118209782145159) (lf 1116987273641484332) (lf 118209782145159) (lf 118209782145159)) (node (lf 16845873339) (lf 7896161313535881281566) (lf 16845873339) (lf 16845873339)) (node (lf 16980353237) (lf 141303619682324) (lf 16980353237) (lf 16980353237)) (node (lf 3178773) (lf 137448483930126) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 1144050653250650179) (lf 303139) (lf 303139)) (node (lf 1450145) (lf 7896026214343152943150) (lf 1450145) (lf 1450145)) (node (lf 68727060930637) (lf 1044950573076250706) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162439) (lf 7748524306153106620438) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 3408255) (lf 8560199086184591867974) (lf 13356032135)) (node (lf 15906349229) (lf 7896017195049270280216) (lf 15906349229) (lf 15906349229)) (node (lf 5436465225) (lf 1144052852273938504) (lf 5436465225) (lf 5436465225)) (node (lf 9372063017957968363702) (lf 115457848393736) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 113811198828687) (lf 981870486713819164) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702591025317) (lf 8855419025868775440412) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 725162012774154252) (lf 5973401685) (lf 5973401685)) (node (lf 140204578889919) (lf 9003074034455920082956) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 972878685320454280) (lf 1116991671687872547) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107381) (lf 819747495990444072) (lf 12685107381) (lf 12685107381)) (node (lf 761945) (lf 1125988427595989014) (lf 761945) (lf 761945)) (node (lf 3244315) (lf 909818389160312852) (lf 3244315) (lf 3244315))) (node (node (lf 30239724216359) (lf 8043483056850111528976) (lf 30239724216359) (lf 30239724216359)) (node (lf 1468220762355195970) (lf 9150566940944269787182) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 13577380161132188991536) (lf 17248911468) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3162451) (lf 9224317875248083648534) (lf 3162451) (lf 3162451)))) (node (node (node (lf 684626317392527492) (lf 819734300642795536) (lf 9003074066341757288518) (lf 684626317392527492)) (node (lf 11745419407) (lf 6198817663272125448220) (lf 11745419407) (lf 11745419407)) (node (lf 12470404365078758056002) (lf 9372081013107238862932) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9445854497302812360888) (lf 7748272099076415275020) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6493974569610265067656) (lf 837756396606275614) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16577454263) (lf 8855220868584682405918) (lf 16577454263) (lf 16577454263)) (node (lf 1117012018962530456) (lf 1107974028415385612) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3195139) (lf 9076473702282449567758) (lf 3195139) (lf 3195139))) (node (node (lf 6241361941) (lf 136347495497795) (lf 6241361941) (lf 6241361941)) (node (lf 4228243487) (lf 8043708250025619996712) (lf 4228243487) (lf 4228243487)) (node (lf 876611) (lf 1044926383820439590) (lf 876611) (lf 876611)) (node (lf 3227943) (lf 1062960569982205972) (lf 3227943) (lf 3227943))) (node (node (lf 1035927981531652230) (lf 756683907067609104) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99135754527527676485877768) (lf 7896125297933001785398) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577880275) (lf 7748263089678137262088) (lf 16577880275) (lf 16577880275)) (node (lf 3539297) (lf 8707755005684329529380) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42334217805837) (lf 1143993478645309456) (lf 9003056054142271029322) (lf 42334217805837)) (node (lf 11879702673) (lf 756690504137375772) (lf 11879702673) (lf 11879702673)) (node (lf 64327403610195) (lf 9372081032898448162936) (lf 64327403610195) (lf 64327403610195)) (node (lf 139105067032763) (lf 7305649320498383061004) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1237015) (lf 92363809120296) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 7527109338470707314718) (lf 8120639513) (lf 8120639513)) (node (lf 137453719216330) (lf 1062938032275816462) (lf 137453719216330) (lf 137453719216330)) (node (lf 3211529) (lf 7748542316153569624078) (lf 3211529) (lf 3211529))) (node (node (lf 52231030431767) (lf 1144030862041055267) (lf 52231030431767) (lf 52231030431767)) (node (lf 466993) (lf 9372080988917983051816) (lf 466993) (lf 466993)) (node (lf 66527500509225) (lf 13288874054) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391797) (lf 1126034055449444372) (lf 3391797) (lf 3391797))) (node (node (lf 101716168335497) (lf 7896134284241535614992) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710733) (lf 981886979388538938) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028021) (lf 891787497707831304) (lf 139104933028021) (lf 139104933028021)) (node (lf 3482023) (lf 134151425392676) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 11074117765) (lf 3219847) (lf 9224317884044176670758) (lf 11074117765)) (node (lf 1417261) (lf 7895918115857467949080) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 981902372551442504) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204444672231) (lf 9002902895471056437256) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 25840603766799) (lf 774704902311346204) (lf 9224471030620763357266) (lf 25840603766799)) (node (lf 133053390684306) (lf 8855274910680699322396) (lf 133053390684306) (lf 133053390684306)) (node (lf 135804250415303) (lf 945844441561317384) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067049149) (lf 8707773006888699510796) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7896026202252887867526) (lf 95662344003630) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056379) (lf 9150566932148176764958) (lf 2056379) (lf 2056379)) (node (lf 16980353181) (lf 738678859641421846) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 747680004065902612) (lf 3326229) (lf 3326229))) (node (node (lf 1315075283132653602) (lf 6715299469142098378768) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 581699) (lf 963865983540854830) (lf 581699) (lf 581699)) (node (lf 13429734148749316948012) (lf 17248698450) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3342663) (lf 9076689879462610255894) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133852274697) (lf 684626310546522128) (lf 9076707920249398837318) (lf 40133852274697)) (node (lf 103915460010125) (lf 9150404799263056248856) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448785) (lf 8855401038958056620110) (lf 5436448785) (lf 5436448785)) (node (lf 66528440393833) (lf 9003056017858387312648) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 927837191354318991) (lf 1116978477548462108) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65425170161703) (lf 9372026939125384740892) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385289) (lf 747686058225090572) (lf 5973385289) (lf 5973385289)) (node (lf 140754603131070) (lf 9076897039547911536652) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 6107144203) (lf 963870381587218467) (lf 6107144203) (lf 6107144203)) (node (lf 12685058221) (lf 9150404808059149271080) (lf 12685058221) (lf 12685058221)) (node (lf 1056849) (lf 891802896977936420) (lf 1056849) (lf 1056849)) (node (lf 3473693) (lf 1107976775717404692) (lf 3473693) (lf 3473693))) (node (node (lf 100617059377319) (lf 6715326490739862650896) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486173319) (lf 9372080992216517935150) (lf 127007486173319) (lf 127007486173319)) (node (lf 132507057856721) (lf 17248977012) (lf 132507057856721) (lf 132507057856721)) (node (lf 3293523) (lf 135249997512726) (lf 3293523) (lf 3293523)))) (node (node (node (lf 756688309946753156) (lf 918813493921603600) (lf 135253218738246) (lf 756688309946753156)) (node (lf 3288719405) (lf 6715326497336932417564) (lf 3288719405) (lf 3288719405)) (node (lf 120410953392339) (lf 9372026971011221946454) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 747674506507747340) (lf 2056315) (lf 2056315))) (node (node (lf 7674638256168252833928) (lf 954849988058570782) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 6715425577628246376478) (lf 105015642742935) (lf 105015642742935)) (node (lf 67626072694859) (lf 141296773791758) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260675) (lf 90169483231246) (lf 3260675) (lf 3260675))) (node (node (lf 103364831715468) (lf 1080976068271767587) (lf 103364831715468) (lf 103364831715468)) (node (lf 12819325103) (lf 8855401018067335692328) (lf 12819325103) (lf 12819325103)) (node (lf 1982694) (lf 17248337958) (lf 1982694) (lf 1982694)) (node (lf 3375401) (lf 1126010965704917012) (lf 3375401) (lf 3375401))) (node (node (lf 26940786663433) (lf 783705504831881232) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033081278475) (lf 7896161326730020814902) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990867) (lf 9076428662987640897544) (lf 1990867) (lf 1990867)) (node (lf 3260771) (lf 8560199067492894195748) (lf 3260771) (lf 3260771)))) (node (node (node (lf 9887797121271134789642) (lf 711652308504789016) (lf 9076861044835752968266) (lf 9887797121271134789642)) (node (lf 16174686381) (lf 8043555121041219354652) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 134151224172660) (lf 14564368595) (lf 14564368595)) (node (lf 1144052860663316666) (lf 7748380185467472363532) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 47832447049751) (lf 1116985074618228776) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 8855274911780210950174) (lf 16711622839) (lf 16711622839)) (node (lf 8389369947) (lf 88520752545812) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 9076707889463073259534) (lf 3244301) (lf 3244301))) (node (node (lf 104464343359638) (lf 1144031961552699427) (lf 104464343359638) (lf 104464343359638)) (node (lf 1564861) (lf 9371765739143089799212) (lf 1564861) (lf 1564861)) (node (lf 136905372803241) (lf 1157560357452955718) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473719) (lf 8560027923010472411158) (lf 3473719) (lf 3473719))) (node (node (lf 128104984289445) (lf 9371873810140984098832) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027432139) (lf 1144016568389795898) (lf 14027432139) (lf 14027432139)) (node (lf 1135043461982863540) (lf 7305586267904576503816) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3277173) (lf 9224480012531250675748) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 10134560903) (lf 3391869) (lf 129753513033766) (lf 10134560903)) (node (lf 11068532865974057410572) (lf 6715371531134182948888) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 114912858267791) (lf 1144031961552699464) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905775308983) (lf 8560199052099731406856) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9961593105863934074890) (lf 837755296490479644) (lf 135255500439656) (lf 9961593105863934074890)) (node (lf 11363464596172608667668) (lf 918820090991411228) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 135804116164759) (lf 17248092168) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 9224281840953506480140) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13745439023113) (lf 981880382318559267) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094124061) (lf 9372080983420424912926) (lf 4094124061) (lf 4094124061)) (node (lf 6376087583) (lf 891801246972297238) (lf 6376087583) (lf 6376087583)) (node (lf 3326231) (lf 10066509844) (lf 3326231) (lf 3326231))) (node (node (lf 95119098552453) (lf 8043465042451602014224) (lf 95119098552453) (lf 95119098552453)) (node (lf 1736908) (lf 7896134300734210031662) (lf 1736908) (lf 1736908)) (node (lf 132507057627309) (lf 1157562557281550418) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539273) (lf 8707773012386257649686) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1188989886728896521) (lf 711647908310794256) (lf 115462009143366) (lf 1188989886728896521)) (node (lf 26941189316623) (lf 963853888912949272) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448525) (lf 9150566958536455831630) (lf 14027448525) (lf 14027448525)) (node (lf 136905775554793) (lf 134149546344456) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 26939175854093) (lf 1144000075715338268) (lf 26939175854093) (lf 26939175854093)) (node (lf 11437512784544570728486) (lf 756691603649003550) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973286937) (lf 1157540562351046668) (lf 5973286937) (lf 5973286937)) (node (lf 1056889) (lf 909805195020632078) (lf 1056889) (lf 1056889))) (node (node (lf 6107389983) (lf 1144014369366392867) (lf 6107389983) (lf 6107389983)) (node (lf 16980091053) (lf 8855274917277769089064) (lf 16980091053) (lf 16980091053)) (node (lf 2105565) (lf 11007172644) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 1044943972181000212) (lf 3178789) (lf 3178789))) (node (node (lf 127004935774343) (lf 7895918111459421437968) (lf 127004935774343) (lf 127004935774343)) (node (lf 126457663250566) (lf 8043744285419708792884) (lf 126457663250566) (lf 126457663250566)) (node (lf 1153054011597390000) (lf 16778535034) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3490139) (lf 8560036937906308562980) (lf 3490139) (lf 3490139)))) (node (node (node (lf 122891) (lf 981863889644052496) (lf 9224480031222948347974) (lf 122891)) (node (lf 3288703017) (lf 7822131141761518780444) (lf 3288703017) (lf 3288703017)) (node (lf 120410819158163) (lf 9298239996915272777818) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727732002875) (lf 6051207673089068548108) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 29139004497941) (lf 1116979577059827742) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655849) (lf 6863008537417445982238) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357961290) (lf 738678859104550926) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326211) (lf 7748380186566983991310) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853224588) (lf 963883575726948387) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819292319) (lf 9150566937645734903848) (lf 12819292319) (lf 12819292319)) (node (lf 16577781959) (lf 909835981346619425) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 1108000964973576212) (lf 3391789) (lf 3391789))) (node (node (lf 89462576903014139050622984) (lf 7896026197850478526480) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 99740291233317385788735498) (lf 9150548930943806783542) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528305913909) (lf 7453124191697502322696) (lf 66528305913909) (lf 66528305913909)) (node (lf 3178861) (lf 9076707901557701165092) (lf 3178861) (lf 3178861)))) (node (node (node (lf 95118293049477) (lf 810731500307120152) (lf 9076897073632771997770) (lf 95118293049477)) (node (lf 12550856885) (lf 6862999529118679597084) (lf 12550856885) (lf 12550856885)) (node (lf 16443416787) (lf 725157614459142152) (lf 16443416787) (lf 16443416787)) (node (lf 68727732084845) (lf 9076545758776975998988) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1252047979033116695) (lf 94562832375852) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416524441) (lf 927828389891997726) (lf 12416524441) (lf 12416524441)) (node (lf 8389369933) (lf 141298384551956) (lf 8389369933) (lf 8389369933)) (node (lf 3211535) (lf 8707908115977032499214) (lf 3211535) (lf 3211535))) (node (node (lf 270367) (lf 1135026961187029027) (lf 270367) (lf 270367)) (node (lf 2105535) (lf 9150539918246993887276) (lf 2105535) (lf 2105535)) (node (lf 136355080093864) (lf 1157540566511796298) (lf 136355080093864) (lf 136355080093864)) (node (lf 3350935) (lf 9076536757075279380502) (lf 3350935) (lf 3350935))) (node (node (lf 6789194545579406164104) (lf 5829873772398985314328) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980237) (lf 8043744288718243676218) (lf 13758980237) (lf 13758980237)) (node (lf 1135043461982617780) (lf 7453223270889304653832) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 3252619) (lf 9224263840848648126502) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 1106053) (lf 3408249) (lf 9002920926362240368678) (lf 1106053)) (node (lf 8560118009301034107016) (lf 8043483061248158040088) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15906611405) (lf 9150666026733141884986) (lf 15906611405) (lf 15906611405)) (node (lf 69826975031351) (lf 91268592222216) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918820095555379332) (lf 1080947480969371672) (lf 9076843034835289964626) (lf 918820095555379332)) (node (lf 16308936851) (lf 9371765730346996776988) (lf 16308936851) (lf 16308936851)) (node (lf 65426781003847) (lf 738678858701897736) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658419772) (lf 8707754992490189996044) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 118207768879239) (lf 981879282806915107) (lf 118207768879239) (lf 118207768879239)) (node (lf 1414197357364871227) (lf 8855364983772758523934) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16980353243) (lf 129753177489428) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 9224434964440348983310) (lf 3457297) (lf 3457297))) (node (node (lf 1319069) (lf 1135043453861691427) (lf 1319069) (lf 1319069)) (node (lf 1515697) (lf 9372080991117006307372) (lf 1515697) (lf 1515697)) (node (lf 1941613) (lf 1107996569813041226) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 91269531746326) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3539325) (lf 9224471006431507546150) (lf 13355835527)) (node (lf 11611185293) (lf 783709902878392344) (lf 11611185293) (lf 11611185293)) (node (lf 114363102445710) (lf 1135039055815114824) (lf 114363102445710) (lf 114363102445710)) (node (lf 140204310192311) (lf 9224281838754483224584) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96217938927759) (lf 954848888546943004) (lf 137455329034356) (lf 96217938927759)) (node (lf 12685058213) (lf 8043744272225569259548) (lf 12685058213) (lf 12685058213)) (node (lf 1108004270018969750) (lf 1157503178955145228) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 115457138711704186634616894) (lf 9003056020057410568204) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 972865490711134344) (lf 954862082686738484) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094009373) (lf 9150368779262130241576) (lf 4094009373) (lf 4094009373)) (node (lf 6375989279) (lf 17248206870) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 1107975676205760532) (lf 3490073) (lf 3490073))) (node (node (lf 98967322140804) (lf 6862891436130552741904) (lf 98967322140804) (lf 98967322140804)) (node (lf 1630279) (lf 9371873826633658515502) (lf 1630279) (lf 1630279)) (node (lf 1135039063399170220) (lf 1108013062487457896) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3490125) (lf 8560235088593331830806) (lf 3490125) (lf 3490125)))) (node (node (node (lf 92919001325701) (lf 783705503086960656) (lf 9003056051943247773766) (lf 92919001325701)) (node (lf 11879702695) (lf 9372026936926361485336) (lf 11879702695) (lf 11879702695)) (node (lf 16174948497) (lf 9150548947436481200212) (lf 16174948497) (lf 16174948497)) (node (lf 136905641238745) (lf 6051171644292049518604) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 82209907429036952849055752) (lf 819741997224189982) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 101717107859607) (lf 6862963501421172195358) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885013) (lf 17248124940) (lf 16711885013) (lf 16711885013)) (node (lf 2105585) (lf 6051207674188580175886) (lf 2105585) (lf 2105585))) (node (node (lf 1270064576834289674) (lf 1144016568389681187) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 4228309039) (lf 963862685005971496) (lf 4228309039) (lf 4228309039)) (node (lf 2105553) (lf 891803996489564198) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 1126008766681628692) (lf 3326245) (lf 3326245))) (node (node (lf 1035927981531660455) (lf 9371657637358869921808) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259986953) (lf 1080963973643829302) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443662547) (lf 1157562559697469558) (lf 16443662547) (lf 16443662547)) (node (lf 3473761) (lf 7453376408669798318116) (lf 3473761) (lf 3473761)))) (node (node (node (lf 24740957921293) (lf 1116971880478695440) (lf 9076743951245441122378) (lf 24740957921293)) (node (lf 7583703057) (lf 9297870667660967264284) (lf 7583703057) (lf 7583703057)) (node (lf 1089990970819895442) (lf 9298276037806919712880) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13946297033705294348346) (lf 82472767504396) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1243039678521868309) (lf 1144001175226966046) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639541) (lf 9150404802561591132190) (lf 8120639541) (lf 8120639541)) (node (lf 1126020867820241098) (lf 909815644944941070) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3514795) (lf 8560181040999756775438) (lf 3514795) (lf 3514795))) (node (node (lf 4228112399) (lf 1117009263874179139) (lf 4228112399) (lf 4228112399)) (node (lf 516153) (lf 9372026945722454507560) (lf 516153) (lf 516153)) (node (lf 66528037642313) (lf 1157552660871446598) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440943) (lf 1099008059235991572) (lf 3440943) (lf 3440943))) (node (node (lf 92919941079177) (lf 927820693310603280) (lf 92919941079177) (lf 92919941079177)) (node (lf 14631420107) (lf 9372026953419035902006) (lf 14631420107) (lf 14631420107)) (node (lf 1675407238955171892) (lf 9076437670186895654920) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3408241) (lf 9224317882944665042980) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 9463472261) (lf 3506553) (lf 115459861659686) (lf 9463472261)) (node (lf 1425580) (lf 6862900447727854010392) (lf 1425580) (lf 1425580)) (node (lf 1695823) (lf 9372062984415078187066) (lf 1695823) (lf 1695823)) (node (lf 140204444672243) (lf 7453376393276635529224) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1171471) (lf 711654505380560924) (lf 135254024044626) (lf 1171471)) (node (lf 102266796671122) (lf 7822257242551085383708) (lf 102266796671122) (lf 102266796671122)) (node (lf 119311441748167) (lf 909801896485855240) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245805) (lf 9224263826554996965388) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6715326495144419672198) (lf 1135001672419213347) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564859) (lf 8043744273325080887326) (lf 1564859) (lf 1564859)) (node (lf 14832803997) (lf 135250735710228) (lf 14832803997) (lf 14832803997)) (node (lf 3227925) (lf 9224470993237368012814) (lf 3227925) (lf 3227925))) (node (node (lf 319523) (lf 5756068777307456864272) (lf 319523) (lf 319523)) (node (lf 2105521) (lf 7600896323561772761134) (lf 2105521) (lf 2105521)) (node (lf 68727060930605) (lf 1157552661676752978) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 8560181045397803286550) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 8707773038774536716358) (lf 7305658333200028598407)) (node (lf 15906218125) (lf 819738699897421848) (lf 15906218125) (lf 15906218125)) (node (lf 7583965263) (lf 8855419052257054507084) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957968232630) (lf 9002956938666584981512) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 783713206245908614) (lf 981870486714081308) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1098981675520925860) (lf 9150566931048665137180) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401673) (lf 1157507577001721868) (lf 5973401673) (lf 5973401673)) (node (lf 140754603163894) (lf 9076861010750892507148) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 2080612363) (lf 1116991671687995444) (lf 2080612363) (lf 2080612363)) (node (lf 12685107373) (lf 7896026211044618059816) (lf 12685107373) (lf 12685107373)) (node (lf 761937) (lf 747687700647411745) (lf 761937) (lf 761937)) (node (lf 3277083) (lf 945847186716147732) (lf 3277083) (lf 3277083))) (node (node (lf 1324083581899038754) (lf 6198817656675055681552) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1468220762757849154) (lf 9371927869829187059758) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13577380161132188794928) (lf 1157559260491448428) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3195219) (lf 9076843001849941131286) (lf 3195219) (lf 3195219)))) (node (node (node (lf 756683911430455428) (lf 837748700024881168) (lf 9076861042636729712710) (lf 756683911430455428)) (node (lf 12819226767) (lf 6346391615862070296604) (lf 12819226767) (lf 12819226767)) (node (lf 1522263958689046594) (lf 9298140915524447191126) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445854497302812229816) (lf 8559928838321111941132) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7674566190327676371080) (lf 86866250719262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12282290327) (lf 9150368773764572102686) (lf 12282290327) (lf 12282290327)) (node (lf 1794139) (lf 1125988426924900364) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 6125057700878335901710) (lf 3219847) (lf 3219847))) (node (node (lf 4093878285) (lf 138546787188803) (lf 4093878285) (lf 4093878285)) (node (lf 8523341871) (lf 8855364989270316662824) (lf 8523341871) (lf 8523341871)) (node (lf 876579) (lf 1157552658723962918) (lf 876579) (lf 876579)) (node (lf 3260711) (lf 13556596756) (lf 3260711) (lf 3260711))) (node (node (lf 1384489) (lf 8043537100045640073232) (lf 1384489) (lf 1384489)) (node (lf 12101532535098593320968) (lf 9371864823832450269238) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 2023667) (lf 8707493781512778776584) (lf 2023667) (lf 2023667)) (node (lf 3162467) (lf 108862657576996) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9887652997286160605194) (lf 702645107102547992) (lf 9076843030437243453514) (lf 9887652997286160605194)) (node (lf 16174686383) (lf 8043537106642709839900) (lf 16174686383) (lf 16174686383)) (node (lf 64327135158293) (lf 88520082333708) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204578660539) (lf 7453223273088327909388) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 30238650343447) (lf 918826688061136936) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639157) (lf 7822257243650597011486) (lf 12416639157) (lf 12416639157)) (node (lf 137453652033738) (lf 17248141326) (lf 137453652033738) (lf 137453652033738)) (node (lf 3293449) (lf 8560199055398266290190) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550765582) (lf 981902372551442467) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056825) (lf 7822230229749414133804) (lf 1056825) (lf 1056825)) (node (lf 1621361843598065704) (lf 17248600134) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3359031) (lf 6125057705276382412822) (lf 3359031) (lf 3359031))) (node (node (lf 128105521160359) (lf 8043708236831480463376) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285802504266) (lf 1080966172667084858) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 136905641074869) (lf 909801896485748744) (lf 136905641074869) (lf 136905641074869)) (node (lf 3506545) (lf 135250937036836) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1155205) (lf 3244411) (lf 8707908129171172032550) (lf 1155205)) (node (lf 59926403915789) (lf 8043492068447412797464) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 1080981565829988424) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140204444672215) (lf 9076689871766028861448) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 43432789811215) (lf 783712101566103580) (lf 9003074085033454960744) (lf 43432789811215)) (node (lf 133053390700690) (lf 9150422815860589019164) (lf 133053390700690) (lf 133053390700690)) (node (lf 119311441649815) (lf 1044923633363648520) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664527069) (lf 111060070252556) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7896026205551489900678) (lf 918829986596020270) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548349) (lf 9298140884738121613342) (lf 1548349) (lf 1548349)) (node (lf 6376087639) (lf 738672810918182934) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 891795194289242132) (lf 3211543) (lf 3211543))) (node (node (lf 1315079681179164706) (lf 6862873421732043227152) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 614467) (lf 1080959575597318190) (lf 614467) (lf 614467)) (node (lf 13429788191944845393964) (lf 1108000967859552338) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3424585) (lf 9224263832052555104278) (lf 3424585) (lf 3424585)))) (node (node (node (lf 40134926016521) (lf 684626312694005776) (lf 9224281872839343685702) (lf 40134926016521)) (node (lf 130304812884133) (lf 9371765728147973521432) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965257) (lf 9150548944137946316878) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445950812216) (lf 9224416946743304585224) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 927837191354310790) (lf 1134992876326117404) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 65425170161687) (lf 9372080982320913285148) (lf 65425170161687) (lf 65425170161687)) (node (lf 8120901717) (lf 891801246301208588) (lf 8120901717) (lf 8120901717)) (node (lf 2105473) (lf 9224470992137856385036) (lf 2105473) (lf 2105473))) (node (node (lf 6107389981) (lf 981884780365135907) (lf 6107389981) (lf 6107389981)) (node (lf 12685058205) (lf 9371765736944066543656) (lf 12685058205) (lf 12685058205)) (node (lf 106390194915959185433296928) (lf 909817295487451172) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3490077) (lf 1125991174495322132) (lf 3490077) (lf 3490077))) (node (node (lf 96218610196615) (lf 6862900443329807499280) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023044231) (lf 7896026217641687826484) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057660081) (lf 16510099574) (lf 132507057660081) (lf 132507057660081)) (node (lf 3342675) (lf 137449020801046) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1006739467) (lf 927820693310300176) (lf 137452242026566) (lf 1006739467)) (node (lf 3288719401) (lf 6862900449926877265948) (lf 3288719401) (lf 3288719401)) (node (lf 133605092925651) (lf 9298276023513268551766) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827377979499) (lf 909804095509004300) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1237139) (lf 963857187447529502) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 6862999530218191224862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107586635) (lf 725162012908371982) (lf 6107586635) (lf 6107586635)) (node (lf 3285391) (lf 9002749776382260445198) (lf 3285391) (lf 3285391))) (node (node (lf 120957017759884) (lf 1080976068271767619) (lf 120957017759884) (lf 120957017759884)) (node (lf 12819325087) (lf 9150548923247225389096) (lf 12819325087) (lf 12819325087)) (node (lf 16577798375) (lf 1098969579348983846) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 1044950569250865172) (lf 3424553) (lf 3424553))) (node (node (lf 31338833174537) (lf 9150368766067990708240) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233317385855918146) (lf 9371900852629469298742) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2007157) (lf 9224002615577585745928) (lf 2007157) (lf 2007157)) (node (lf 3309923) (lf 8707773020082839044132) (lf 3309923) (lf 3309923)))) (node (node (node (lf 95117487743109) (lf 756688304778575896) (lf 134153975529546) (lf 95117487743109)) (node (lf 11879653521) (lf 9297933718055750565916) (lf 11879653521) (lf 11879653521)) (node (lf 134704738771155) (lf 137449759055994) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135045111048782010) (lf 8560036924712169029644) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 1252030385236410391) (lf 1134999473396146216) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416622761) (lf 9150422816960100646942) (lf 12416622761) (lf 12416622761)) (node (lf 6241869853) (lf 141297310679060) (lf 6241869853) (lf 6241869853)) (node (lf 3260685) (lf 9224281842053018107918) (lf 3260685) (lf 3260685))) (node (node (lf 104464343359630) (lf 1080983764853276707) (lf 104464343359630) (lf 104464343359630)) (node (lf 1564857) (lf 8043618180232095678508) (lf 1564857) (lf 1564857)) (node (lf 136355549880550) (lf 1126008769299300422) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359035) (lf 8707601875600417259542) (lf 3359035) (lf 3359035))) (node (node (lf 101716168319113) (lf 8043744265628499492880) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323595) (lf 8043699252721969889338) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298276040563618382004) (lf 7453160220494521352200) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3309941) (lf 7748524314949199642662) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 11208302727) (lf 3416479) (lf 9224434977634488516646) (lf 11208302727)) (node (lf 90673421238059478307602444) (lf 6862945483724127797272) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 113813078204559) (lf 1080983764853276744) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204310421719) (lf 8707773004689676255240) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9961593105864873598986) (lf 837755297094647836) (lf 137454523727976) (lf 9961593105864873598986)) (node (lf 11363716799950966136868) (lf 981870486714122268) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804116066455) (lf 1098966828892192776) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513899808129212) (lf 8560235083095773691916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84628054252200188107210772) (lf 1080959575597277230) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107771) (lf 6641611585233067819048) (lf 8389107771) (lf 8389107771)) (node (lf 6376054863) (lf 945844442500841494) (lf 6376054863) (lf 6376054863)) (node (lf 3375385) (lf 1107967979624251412) (lf 3375385) (lf 3375385))) (node (node (lf 99517145063557) (lf 9371630615761105649680) (lf 99517145063557) (lf 99517145063557)) (node (lf 14228750468) (lf 8043708253324154880046) (lf 14228750468) (lf 14228750468)) (node (lf 139104127393965) (lf 1157554862176436328) (lf 139104127393965) (lf 139104127393965)) (node (lf 3244363) (lf 111060741341206) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1188989886728962057) (lf 711647910458277904) (lf 9002956972751445442630) (lf 1188989886728962057)) (node (lf 34637770711055) (lf 7896134288639582126104) (lf 34637770711055) (lf 34637770711055)) (node (lf 16174948559) (lf 9371927887421373104206) (lf 16174948559) (lf 16174948559)) (node (lf 136905775554777) (lf 135249057988616) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 26939175837705) (lf 756691601501478942) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512784544503480342) (lf 7895963155152276619294) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901657) (lf 1044923633632083980) (lf 8120901657) (lf 8120901657)) (node (lf 1056881) (lf 945833992576466958) (lf 1056881) (lf 1056881))) (node (node (lf 1270046982769180682) (lf 954865381221548067) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 16980091037) (lf 9150422822457658785832) (lf 16980091037) (lf 16980091037)) (node (lf 1810593) (lf 11006910500) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 1062958370958917652) (lf 3195173) (lf 3195173))) (node (node (lf 127005875364007) (lf 8043492064049366286352) (lf 127005875364007) (lf 127005875364007)) (node (lf 126458200121478) (lf 9372026952319524274228) (lf 126458200121478) (lf 126458200121478)) (node (lf 1153054011328954544) (lf 17249026170) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3318163) (lf 91270471270436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033287691) (lf 981863889644314640) (lf 8560235117180634153034) (lf 5033287691)) (node (lf 3288702993) (lf 7895918118056491204636) (lf 3288702993) (lf 3288702993)) (node (lf 133605361377491) (lf 9372026973210245202010) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727731871803) (lf 6124994649384040972300) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 46731190542357) (lf 1116979577060089886) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 819741998432305182) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439179) (lf 738668412871671822) (lf 121510733439179) (lf 121510733439179)) (node (lf 3350935) (lf 91268994875406) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 981897974504865827) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 9298140890235679752232) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 909835987185123398) (lf 16577781927) (lf 16577781927)) (node (lf 3457325) (lf 1126015363751493652) (lf 3457325) (lf 3457325))) (node (node (lf 89464347826477860678582308) (lf 9150404794865009737744) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 120410416455883) (lf 9298122883533751631926) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727329169461) (lf 7748272096877392019464) (lf 68727329169461) (lf 68727329169461)) (node (lf 3244397) (lf 9224281854147646013476) (lf 3244397) (lf 3244397)))) (node (node (node (lf 112710479093893) (lf 83567716098072) (lf 9224480033421971603530) (lf 112710479093893)) (node (lf 12282405011) (lf 8043591149838238384156) (lf 12282405011) (lf 12282405011)) (node (lf 16443449557) (lf 1157503178686709768) (lf 16443449557) (lf 16443449557)) (node (lf 68727732084829) (lf 9224119711366920847372) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 87421443301523) (lf 918828887084204067) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622825) (lf 963857187447832606) (lf 16711622825) (lf 16711622825)) (node (lf 6241755165) (lf 108862456250388) (lf 6241755165) (lf 6241755165)) (node (lf 3244303) (lf 127552879132686) (lf 3244303) (lf 3244303))) (node (node (lf 270365) (lf 1144034160575987747) (lf 270365) (lf 270365)) (node (lf 1548473) (lf 9298113870836938735660) (lf 1548473) (lf 1548473)) (node (lf 136355549880488) (lf 1044946175029739594) (lf 136355549880488) (lf 136355549880488)) (node (lf 3375425) (lf 9224110709665224228886) (lf 3375425) (lf 3375425))) (node (node (lf 8560118009301034123428) (lf 6198808653873847435288) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306960629963) (lf 8855419042361449857082) (lf 130306960629963) (lf 130306960629963)) (node (lf 2023543) (lf 7748371176069194350600) (lf 2023543) (lf 2023543)) (node (lf 3277175) (lf 7748542329347709157414) (lf 3277175) (lf 3277175)))))) (node (node (node (node (node (lf 1204357) (lf 3424633) (lf 9076707902657212792870) (lf 1204357)) (node (lf 12550791341) (lf 6198817661073102192664) (lf 12550791341) (lf 12550791341)) (node (lf 14832738445) (lf 9298239979323086733370) (lf 14832738445) (lf 14832738445)) (node (lf 1684415537923154006) (lf 9002758780282980319240) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 918828891648401540) (lf 1116976278525206552) (lf 9224416987425234813010) (lf 918828891648401540)) (node (lf 12550856851) (lf 837755297430192156) (lf 12550856851) (lf 12550856851)) (node (lf 47834326425623) (lf 747686057956655112) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672658288700) (lf 108861046964236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118209782161559) (lf 1080958476085461027) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548475) (lf 9150512888952648220702) (lf 1548475) (lf 1548475)) (node (lf 14832853149) (lf 1318932) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 134149948997646) (lf 3490065) (lf 3490065))) (node (node (lf 1319065) (lf 1135043453861691459) (lf 1319065) (lf 1319065)) (node (lf 1515681) (lf 7600869301964008489006) (lf 1515681) (lf 1515681)) (node (lf 68727060930667) (lf 1126010968322555978) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 9076545764274534137878) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3359103) (lf 9224480013630762303526) (lf 11208417415)) (node (lf 15906218149) (lf 7600842268271616311320) (lf 15906218149) (lf 15906218149)) (node (lf 113813011087502) (lf 1144046255204073544) (lf 113813011087502) (lf 113813011087502)) (node (lf 135805189939383) (lf 8560235080896750436360) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 113811198713999) (lf 963856087935901724) (lf 137455463252086) (lf 113811198713999)) (node (lf 16443220149) (lf 9298122869240100470812) (lf 16443220149) (lf 16443220149)) (node (lf 1108003719927611542) (lf 88520081440780) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14093889002893577273406) (lf 9076842996352382992396) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 972878685320454294) (lf 981883680853491747) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107757) (lf 9297942731852075089960) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 1107974029086474262) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 1125990074983677972) (lf 3522841) (lf 3522841))) (node (node (lf 98967590576260) (lf 702640711539064848) (lf 98967590576260) (lf 98967590576260)) (node (lf 47834058006599) (lf 8855401021365870575662) (lf 47834058006599) (lf 47834058006599)) (node (lf 138554371571884) (lf 1126027460996972648) (lf 138554371571884) (lf 138554371571884)) (node (lf 3457359) (lf 115458787917846) (lf 3457359) (lf 3457359)))) (node (node (node (lf 92919001391241) (lf 783705504496336912) (lf 9224416980828165046342) (lf 92919001391241)) (node (lf 11879702671) (lf 9298275989428408090648) (lf 11879702671) (lf 11879702671)) (node (lf 1080978823360118928) (lf 9150566961834990714964) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905641238713) (lf 7305550241306580729868) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 79724190736521) (lf 819741998096760862) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292327) (lf 8043555122140730982430) (lf 12819292327) (lf 12819292327)) (node (lf 14564368537) (lf 1098966829160628236) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 7453160223793056235534) (lf 3162371) (lf 3162371))) (node (node (lf 1946329101) (lf 119852807815203) (lf 1946329101) (lf 1946329101)) (node (lf 4228309023) (lf 1144006672785145896) (lf 4228309023) (lf 4228309023)) (node (lf 1712289) (lf 909818394999078950) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 945866977925742612) (lf 3162407) (lf 3162407))) (node (node (lf 1035923583082487942) (lf 6420223621556246741008) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729796874249) (lf 1116992771199664182) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007283) (lf 7305541231908302716936) (lf 2007283) (lf 2007283)) (node (lf 3490145) (lf 7748524313849688014884) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42333143965709) (lf 1134986279256350736) (lf 8707908148962381332554) (lf 42333143965709)) (node (lf 11879702701) (lf 9371657643955939688476) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970954113170) (lf 9372063014101892137072) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13946306040904549089338) (lf 9076473701182937939980) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 1243039680132481045) (lf 774711499381112872) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3825541145) (lf 9371765731446508404766) (lf 3825541145) (lf 3825541145)) (node (lf 120960977617098) (lf 945844441963970574) (lf 120960977617098) (lf 120960977617098)) (node (lf 3547567) (lf 108861181181966) (lf 3547567) (lf 3547567))) (node (node (lf 6375596047) (lf 1135023662652096547) (lf 6375596047) (lf 6375596047)) (node (lf 499769) (lf 9298275998224501112872) (lf 499769) (lf 499769)) (node (lf 66528037642281) (lf 1062958370958917665) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 16509747220) (lf 3457327) (lf 3457327))) (node (node (lf 128104447402149) (lf 963849490866438160) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 9372062982216054931510) (lf 1679437) (lf 1679437)) (node (lf 139104664576213) (lf 9224011622776840503304) (lf 139104664576213) (lf 139104664576213)) (node (lf 3441009) (lf 127554355527716) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 11074084997) (lf 3539321) (lf 9002956955159259398182) (lf 11074084997)) (node (lf 1523884) (lf 711652308840333336) (lf 1523884) (lf 1523884)) (node (lf 44535523139655) (lf 1080977167783411784) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905775538391) (lf 8707754990291166740488) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 17043571204107) (lf 711654507528044572) (lf 137453047332946) (lf 17043571204107)) (node (lf 133053390700724) (lf 7896044218846057807900) (lf 133053390700724) (lf 133053390700724)) (node (lf 135804250415315) (lf 909815644542287880) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245789) (lf 7748542315054057996300) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7895918115861830975622) (lf 1135001672419401772) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16845889723) (lf 8855401012569777553438) (lf 16845889723) (lf 16845889723)) (node (lf 16980353229) (lf 141303753916436) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 9224480000436622770190) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 5829855753602429288464) (lf 1351717) (lf 1351717)) (node (lf 2105505) (lf 8043618181331607306286) (lf 2105505) (lf 2105505)) (node (lf 62129722466349) (lf 1157554860700041298) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260743) (lf 8707754997987748134934) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 3506559) (lf 111063962566726) (lf 1122313)) (node (lf 97318390243469) (lf 7896026202248525037592) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465169) (lf 9298140910026889052236) (lf 5436465169) (lf 5436465169)) (node (lf 9372063017957162926262) (lf 9224317867551502254088) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 927828394321764486) (lf 1080949679992627228) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1499191) (lf 9298140883638609985564) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 738678858970333196) (lf 8120901719) (lf 8120901719)) (node (lf 1153061709118619838) (lf 9224434963340837355532) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 3959676957) (lf 1135006070465789987) (lf 3959676957) (lf 3959676957)) (node (lf 12685107357) (lf 8043600163634562908200) (lf 12685107357) (lf 12685107357)) (node (lf 1056857) (lf 747687708901818404) (lf 1056857) (lf 1056857)) (node (lf 3293467) (lf 1044926379994693652) (lf 3293467) (lf 3293467))) (node (node (lf 1324087979945549858) (lf 6420178585559972954128) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 127008023109831) (lf 9150666020136072118318) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577380161131920359472) (lf 1108015261510713452) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3227987) (lf 129752439291926) (lf 3227987) (lf 3227987)))) (node (node (node (lf 756688309476966532) (lf 79169669324816) (lf 9224434995226674561094) (lf 756688309476966532)) (node (lf 855780697969049742) (lf 6420178592157042720796) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1522266157712302146) (lf 9371927891819419615318) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445854497302006923448) (lf 78074720927756) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 7674638256168252850316) (lf 918821190502998046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388711) (lf 9297942726354516951070) (lf 16577388711) (lf 16577388711)) (node (lf 52232909905995) (lf 1157562552583929868) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227907) (lf 7748371179367729233934) (lf 3227907) (lf 3227907))) (node (node (lf 6241361933) (lf 981896874993221667) (lf 6241361933) (lf 6241361933)) (node (lf 8523341855) (lf 9150512894450206359592) (lf 8523341855) (lf 8523341855)) (node (lf 194620672196642) (lf 1062940782329954342) (lf 194620672196642) (lf 194620672196642)) (node (lf 3309863) (lf 1098989367538040852) (lf 3309863) (lf 3309863))) (node (node (lf 22542605918217) (lf 9150341744470226436112) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 7896134305132256542774) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 76974940848136) (lf 16846315731) (lf 16846315731)) (node (lf 3195235) (lf 9224263839749136498724) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9887797112474236461066) (lf 702645109250031640) (lf 9224416983027188301898) (lf 9887797112474236461066)) (node (lf 11879686313) (lf 6862963500321660567580) (lf 11879686313) (lf 11879686313)) (node (lf 102762974726248130400632852) (lf 10805583892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144052860663513306) (lf 90169349013516) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 47830836387863) (lf 981877083783626787) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639145) (lf 7896044219945569435678) (lf 12416639145) (lf 12416639145)) (node (lf 6241869909) (lf 1107974028549603342) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 111060204470286) (lf 3326217) (lf 3326217))) (node (node (lf 855771900802154638) (lf 1117010363385823267) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1056817) (lf 9150395803058917769260) (lf 1056817) (lf 1056817)) (node (lf 132506789404841) (lf 1098987171535028294) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408183) (lf 7453223278585886048278) (lf 3408183) (lf 3408183))) (node (node (lf 128104447402121) (lf 8855364976076177129488) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947084) (lf 1116994970222919738) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664330421) (lf 9126969352) (lf 139104664330421) (lf 139104664330421)) (node (lf 3539313) (lf 137449960325156) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1351813) (lf 3277179) (lf 127554489745446) (lf 1351813)) (node (lf 11068316686594672459788) (lf 8855148807692109463576) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 114912858300615) (lf 1117010363385823304) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204444672183) (lf 9224263824355973709832) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 43433863553039) (lf 810733699330375708) (lf 9224435013918372233320) (lf 43433863553039)) (node (lf 1482805) (lf 9297996768450533867548) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 1157552656710696968) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131228) (lf 9002920912068589207564) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7896026205551422750854) (lf 927837185984806947) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124085) (lf 9371927861033094037534) (lf 4094124085) (lf 4094124085)) (node (lf 6376087631) (lf 1157515274254319638) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 909809593067159572) (lf 3277079) (lf 3277079))) (node (node (lf 1315079681447600162) (lf 684626313029550096) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 680003) (lf 1116988373153153070) (lf 680003) (lf 680003)) (node (lf 139104396091597) (lf 1157560358258262098) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457353) (lf 7748542320551616135190) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134926082057) (lf 702640709056036880) (lf 8560235114981610897478) (lf 40134926082057)) (node (lf 8707709976289488437388) (lf 8043618169236979400728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436416017) (lf 9298122896727891165262) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955258445145505848) (lf 129751499767816) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1187857) (lf 1134992876326379548) (lf 1187857) (lf 1187857)) (node (lf 65424633159703) (lf 6715371534432717832222) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 909815644810723340) (lf 5973385241) (lf 5973385241)) (node (lf 1056895) (lf 9224479999337111142412) (lf 1056895) (lf 1056895))) (node (node (lf 3959676939) (lf 1116992771199516707) (lf 3959676939) (lf 3959676939)) (node (lf 16980091061) (lf 837761894499958824) (lf 16980091061) (lf 16980091061)) (node (lf 1810649) (lf 1044925284308811812) (lf 1810649) (lf 1810649)) (node (lf 3359007) (lf 909835981346619412) (lf 3359007) (lf 3359007))) (node (node (lf 127005338443943) (lf 711647910793822224) (lf 127005338443943) (lf 127005338443943)) (node (lf 126458200178887) (lf 9371765743541136310324) (lf 126458200178887) (lf 126458200178887)) (node (lf 1153054011597586640) (lf 17248993398) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3391829) (lf 7453232293481722200100) (lf 3391829) (lf 3391829)))) (node (node (node (lf 106507) (lf 954842291477438480) (lf 9076897071433748742214) (lf 106507)) (node (lf 3288719377) (lf 711654507863588892) (lf 3288719377) (lf 3288719377)) (node (lf 118211795902611) (lf 9372081014206750490710) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827377979483) (lf 1044912086343385100) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14161207443) (lf 963857187447791646) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 7896017198347805163550) (lf 1515577) (lf 1515577)) (node (lf 8255135827) (lf 1157507577135939598) (lf 8255135827) (lf 8255135827)) (node (lf 3293443) (lf 9224110705267177717774) (lf 3293443) (lf 3293443))) (node (node (lf 120958896832669) (lf 1135019264605519907) (lf 120958896832669) (lf 120958896832669)) (node (lf 17114325179) (lf 9298122875837170237480) (lf 17114325179) (lf 17114325179)) (node (lf 15638257863) (lf 1107976778603741222) (lf 15638257863) (lf 15638257863)) (node (lf 3457321) (lf 14093533204) (lf 3457321) (lf 3457321))) (node (node (lf 57727112241161) (lf 9297942718657935556624) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291179273090748661770) (lf 8043744286519220420662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867093) (lf 5534662808028219293704) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342691) (lf 111061680865316) (lf 3342691) (lf 3342691)))) (node (node (node (lf 95118293082253) (lf 774702703288090648) (lf 135253487173706) (lf 95118293082253)) (node (lf 16174686377) (lf 6862972507520915324956) (lf 16174686377) (lf 16174686377)) (node (lf 14832804051) (lf 725156514947497992) (lf 14832804051) (lf 14832804051)) (node (lf 1144052310303523002) (lf 8707610877302113878028) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 1252047977422454807) (lf 783720897659125804) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416622745) (lf 9297996769550045495326) (lf 12416622745) (lf 12416622745)) (node (lf 8389369941) (lf 90170758299668) (lf 8389369941) (lf 8389369941)) (node (lf 3293453) (lf 8560235084195285319694) (lf 3293453) (lf 3293453))) (node (node (lf 855771900802154638) (lf 1117012562409111587) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1564849) (lf 918828887084433452) (lf 1564849) (lf 1564849)) (node (lf 1117024664621465768) (lf 1157562556476244038) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3391803) (lf 90170020102166) (lf 3391803) (lf 3391803))) (node (node (lf 128105521160357) (lf 9372026932528314974224) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738507) (lf 8043708259921224646714) (lf 14832738507) (lf 14832738507)) (node (lf 1117027414004367540) (lf 9076473698983914684424) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 3342709) (lf 108862791794726) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 13355786375) (lf 3441021) (lf 134151559610406) (lf 13355786375)) (node (lf 11879686309) (lf 756688305114120216) (lf 11879686309) (lf 11879686309)) (node (lf 114363102478534) (lf 1117012562409111624) (lf 114363102478534) (lf 114363102478534)) (node (lf 135805995245751) (lf 111059801817096) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87420906365063) (lf 85766739353628) (lf 135255768875116) (lf 87420906365063)) (node (lf 93091568025198314593222676) (lf 8043699236229295472668) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108004270019068102) (lf 1107974028146950152) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 9445872510601273245884) (lf 8707809035685718540300) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 84628054252200188107210760) (lf 1116988373153112110) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094074925) (lf 783718698971414568) (lf 4094074925) (lf 4094074925)) (node (lf 8523604055) (lf 1157540563022135318) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 747687700647411732) (lf 3408153) (lf 3408153))) (node (node (lf 99517413499013) (lf 5829873768000938803216) (lf 99517413499013) (lf 99517413499013)) (node (lf 1671300) (lf 8855364992568851546158) (lf 1671300) (lf 1671300)) (node (lf 138554573168844) (lf 15570575464) (lf 138554573168844) (lf 138554573168844)) (node (lf 3293515) (lf 9002920917566147346454) (lf 3293515) (lf 3293515)))) (node (node (node (lf 84122371432583) (lf 756683904920084496) (lf 9224317901636362715206) (lf 84122371432583)) (node (lf 11142112670088899641358) (lf 7896161310237346398232) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14027448465) (lf 9150666037728258162766) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554745) (lf 137448081276936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 44531361882121) (lf 756691603313459230) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639143) (lf 8043537107742221467678) (lf 12416639143) (lf 12416639143)) (node (lf 14564384981) (lf 1157552656979132428) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 1044913185855012878) (lf 2105599) (lf 2105599))) (node (node (lf 1270064574955225098) (lf 963872580610506787) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 4228341815) (lf 9297996775047603634216) (lf 4228341815) (lf 4228341815)) (node (lf 1777873) (lf 17248321572) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 13288128532) (lf 3227941) (lf 3227941))) (node (node (lf 127005338427527) (lf 8855148803294062952464) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575865442438) (lf 9372080995515052818484) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9445818463007429755056) (lf 1157560360539963508) (lf 9445818463007429755056) (lf 9445818463007429755056)) (node (lf 3375457) (lf 9002758795676143108132) (lf 3375457) (lf 3375457)))) (node (node (node (lf 614411) (lf 1080943082922598416) (lf 8707809069770579001418) (lf 614411)) (node (lf 7583703085) (lf 8043492070646436053020) (lf 7583703085) (lf 7583703085)) (node (lf 1089990970954121427) (lf 9298276025712291807322) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827243630683) (lf 7305586270103599759372) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 46732801155093) (lf 1134993975837745182) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639543) (lf 7896026205547059920926) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139091) (lf 747686058359308302) (lf 138003542139091) (lf 138003542139091)) (node (lf 3416479) (lf 9224119712466432475150) (lf 3416479) (lf 3416479))) (node (node (lf 2080563215) (lf 1135020364117164099) (lf 2080563215) (lf 2080563215)) (node (lf 12819226783) (lf 9371927866530652176424) (lf 12819226783) (lf 12819226783)) (node (lf 15503777959) (lf 909835985037639750) (lf 15503777959) (lf 15503777959)) (node (lf 3506477) (lf 15570108436) (lf 3506477) (lf 3506477))) (node (node (lf 89464347826477860678565896) (lf 9371765723749927010320) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119860593524939) (lf 8855419040162426601526) (lf 119860593524939) (lf 119860593524939)) (node (lf 1675407239156768852) (lf 8559928836122088685576) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3309933) (lf 8560235096289913225252) (lf 3309933) (lf 3309933)))) (node (node (node (lf 112711552835717) (lf 927825091357073432) (lf 8707908153360427843666) (lf 112711552835717)) (node (lf 16308953269) (lf 6863008536317934354460) (lf 16308953269) (lf 16308953269)) (node (lf 16443482325) (lf 88519813005320) (lf 16443482325) (lf 16443482325)) (node (lf 68727732084797) (lf 7453376395475658784780) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 100615582834835) (lf 918828887084392492) (lf 100615582834835) (lf 100615582834835)) (node (lf 16711622809) (lf 981871586225750046) (lf 16711622809) (lf 16711622809)) (node (lf 8389369885) (lf 111061479538708) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 9224416950041839468558) (lf 3375377) (lf 3375377))) (node (node (lf 270361) (lf 1117024657037197379) (lf 270361) (lf 270361)) (node (lf 1548465) (lf 9298140892434703007788) (lf 1548465) (lf 1548465)) (node (lf 8255283307) (lf 1157552661139882058) (lf 8255283307) (lf 8255283307)) (node (lf 3408193) (lf 7453232285785140805654) (lf 3408193) (lf 3408193))) (node (node (lf 8560081976655523119240) (lf 6862891440528599253016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130305886871693) (lf 9150566947541339553850) (lf 130305886871693) (lf 130305886871693)) (node (lf 69827109511255) (lf 90169080578056) (lf 69827109511255) (lf 69827109511255)) (node (lf 3309943) (lf 8560199068592405823526) (lf 3309943) (lf 3309943)))))))
set_option maxRecDepth 524288 in
private def p34209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f9c5e4856509721b045f486b5234646942c589df00f22f328d6c541071e0e24093918f23570354005518b8d7e1b145f286c117d21b243618be7179215946ce858b179a16345b985d5097215041c783892316018403c808113be2a148d282eb146a04ac09391a981aa44828c5c6bf0d8a2f943618be717921594681853b071e0e0c65f815b028e2a125eac6bf0d8a2f943618be71792159436486c117d22f542eb83a1002a2cf48c58b73235216346ce51a98d8a1b0c36085f10aa215d28d3c0290015464e36186c12325469636086bf17d213fc3628be5087209940c086c317ce1ad41c78639100e1b8438187c3018214d40b3808d22f62b9a0b5c0eb0d821afc5f486b5071e0dec27f83290a6a0dc40b5817315cd466e030807913be060421c80c48d931afc3618be7234a1b226bdc4d91af5463613284390b61456e191868a8d93463436286c10b3e168435f853b071e0e0c364919b22b62a128cdd19b0b0a1afc3618be70d8a2f943608be90d6a13fc194868b2346206c1b586df0fca16c421a8bc88d931afc3618be70d822fa42a0853b0baa175c36451a3865213fc31c868b100a467640e881aa31b1b14360859f0b42466c2c286bf0d862f9c5f28be90d6a14ec1c78383233a2cd417482632346469c31c8805100e1b7c370881b0fce16c429684390d16277c19480792319469e35f86c317ce469625c8bc8a3471b0435f86c317ce2fa41c483830baa17645db90f7055946862a2838f071a01e4069519d8d821b0c8ce919f8b8a43928cec6bf0d8a1b042d08389070646748cc8bb6a33b1afc3618be70d822fa42ec8db2a3371afc3628be50d862f9c2b28bc8a333066415651978dce1c9a8cac6c30d820e341c485530be6157c0cc81fca327171c2f8519190221f328c7c541071e0e24093801b0255462e66486bf231e462c542518f8a760e3c1c1815aa31b056c542518b828e342a8c4c39500ba0f5a86ec5c721b91ec622886d380061ec43f086d28dd3204437451198ea244641d551878532065a8c2c6c50d82167a8c1c5730ca14606137819922d145fe137819903f529d68bf831d063229d28bfca6f064e2a5a8bec4af0d760b7c1a2860306e218dc8b08780a2f70dec0ba51798a6a1a948aa87bea2ef0cd48bac18502ad45961ac81b322c945b68b684e69413025c04a8a088b7f1b142df51738a02140c1d1517187ba1082508ca110126289a8b7c77f06e145b623084630b9e13aa8b5d16b012e0254564516b95f6024c5c8516983f608148b3c5590395455e8ab83708c5f0664102462d8c5a1544317516585aa173414951638dce1f2a8b0c6e1100d457e40e875aa29f0cfc8a7515d830a14448adc08102b11f1e40e87b68dcb1b943e385348f4b1f243d251598eba1fac41051578efa455641488268e531ca438ac8130e29454e7f284d51fb9453e18b82d906e2453c14d5151903a1daa8a7c76b103a1dfa6a1c7fb0e550c3e18782c70ba20a52658ccb1195e0e426a0cd411a860e428a6c187228215041c8514b8b92154a8a4c5590aa5451e199826f0721048e0c3812282df060c0b74cfb99f233ec1c851458a1e1a7a8a1c183030e281a8a0c187025144fe0c1835502dd44f636a87ae8e971d2c3fd86fca27708e489c477590521dd289cc313042144de2ab8fe6a26b1adc35451338d7a16bc898c3710fd21fac3c1512f8f5e20563fd8814a25b0894041512b8b9a154a3edc8110fb544a687981aca24f1f3c2a751258e9a1c5e3f08716a24714ec06c84e8a243006c888511f89ae1f4a59ec38d0706005c00a8236967715141c7838d00f2033a59bc6c50d862cf459b856516751e463de87908e8f43843a3511d8d9e1caa628c6c50d86314236ec6dd0ea1446e3a883ad22331b743c95117872e1e7288ac15f028a027439486fb90261bea889c6d300054446008800a97c71b1436185690ad62f8a3e9c3970fa531462b4856b18a1443e06b800a8fa712143cec3ad08a21d163c688130f591b563fd879c8d8f1b1c00146c989022f522fac6dd0e89113e0e883970d861b042a787cd0fa61b2436a873b0f620654227829708d217d2886d0ed221717442a950ed8d821afc2a890eca2131b1436090f0a20f00541fd83a2a20b0e5c227510380ae432287bc6c50d8243da866c003219a065a385c8110e15440602b8147028543fe00d800a8f671ef43d950fba1f6153a87ec54f089e43ee3e990f98fc21ec287bc2270b4143d61278210a1e7153c3a488130f9d43c61fc859ea1df1b0435f85cf21db0c4c33850eb83a206ba874c0150015439e0a380e8a1cb11ec2f850e38fa6153a870c8110e751bc640886f0a16b42d43ce46cf8ff61b3a86fc5551b6d31063018c40a1bb1b0c36082a90be5436e85e83da8f3f1ef43cf50d9804a002a368c3d90f3a1b4486bc6cf000542f685e879ca1ab1b0c35f84970c51434e06c82948d9b1b343a446d98a9e1f5436bc6d90dae000a868c0d5219f008400550cd8e76204436350cb80be08541f590c9828e01ca863c019001543161d690c38f1a1b3636686cb8d96000a860c8130f1942fe6c184d51b2542f636890bb8fa2153a85cc6c30d822e1c5d085d9174542de31482d1094142d63fd87d0a167204c3a450b1831a06c2857c6c30d821afc31690ad84f617ca855c55d0c55112e1cb844aa15310d413185690b5d) (ReplayFast.packedGroup 6 0x12bc17480fd16c912be35f86c50dc22ef40828c530d7e1b1435a88050d86319c2578541071e0e241c1812b235a003c68582ad0baa18e207ec38f07121504095918f0d7e1b0c3628c67095e1f043608c6909fe05f435a8045184e10dc29a8521163203f400541058d7e1b143bf86c118d20ca40be86c318ce1ad40818101020e041458c808105be0d1c1b886bf0d8a027c3618c670a820e3c1c4812b237227dc5f2c04717ca15f48efcd032397051c65f51b98d8a1afc1308b65008a002a370c6bf0d8a1b0c63386e10972309a5f2c047168d1b8635f86c30d8a319c17286c118d2176435a88050c6a18e438f86e1148a15041c783890256049c6858be5020203fc62990b58c060202685c045168d2f968c7800a8dc30b940be84bd01b6047204fc6c10d7e1b1463486c318ce01848e58a4502fe12f417586e1177a027c85a8be4900f05fc27f80db2379027e36286bf239629146858b1901de314c0758015100e027c2a091d72366128a370c6bf0d8a005404f91cb148a201c8eb800b01aa036413e86e1237202028ecd1b30901475e36186bf0aba0b3c8e6c5cd0c551d5e3f58756a3731afc36186c518ce150469484a32371467e36186c1233d466e1b8811f0f021c8640487209a17027c8748cd7871e0dec06a817297cb2acc27f80db237a2f9408e4bb18f020dc2403c09f002a46ac35f86c523962914692809f002a002c3608c690d86319c29d838f07061b845de85d9100e475c6854807a396349435f86c5148a027c00a800b0dc21b0c36085f30d8a1afc2a0838906f617042e282d509464732370c6c50d7e0e3c1bd827d010205cc0768b18813f1b8440380211a4a1afc36286e123962914403809f1632009400c802323a2158c01086c318ce0bac25e817f00c21b0463486b50a760e3c1c191cf01da17f40408637100a1b7c3988157156613fc09791bd1812036c13d8bbc900f1afc36186c518ce15141c7838d06f6034400d804102ee2d1c2be8b1923363482370c6bf0d8a0e341bd89f723be00bc00c801b003e0074613843723b2158c370824f17611b8635f86c506f60e3c0bb8b190d86319c8e58a4505d612f40bf80610d6a095c04980c519ae1c0c8e786e10bfa201c31b51d98d7e1b144fb91d923be309c21b801d005e0e341c481fd031e1afc36291cb148a05fc03086c118d208945c0832704ba085c062875b103a1c028efc6bf0d8a27dc8e58a45184e00cc64d51d781b6475a8eec09719d9476e0da824ea3b3472c8da91cb000a014a8ebc157156547560bf8121018a474e39088090e0547461c68389040646d28e7c6c50d7e15041c4837b094a0b548e6cc5301e202028e5d18f239203548e5800a8edb20a43b651cb8a820e3c1c4800d025547261c783890a82049a8e3c80d0e4b1f2439251bb8ad246ea8e2c4ff0a69470e011800aa383041c8a051bd865205428adc5d922b52d1e36286bf168e15948de4b478d8a1afc5a38c26a37f0e341c4862e8f7f1cdc3df47c38a6a1c1639088090f851b8e37187048e6f20a439b47f990261fe28dec56b16c92d1e2b38b46a37700d464b51b98c06314a8dbc6c30d821afc635860318ad46d636286c30afa1afc6338a4516ca309c2b58037192d46ce06c800aa363010c2be46e78dce1c228d7c5c70aa5466e0af8ce8a3171b7c3b5829ca16b0e3c29d838302ad36b636186c50af936763e6854e97cf01642a790b507ad2f96398881d0e3d1fa637187e897ab0e241c18bcd8baa0ab25e4c38d0706002c0cf8bb7801a08da5b9c639166b0f3440587978fd61e5a542c5c70be5277e2a882908fcf1e5440487e68fcb005c3acc01104091b261c6838903fa080c00790c681031b1436186c10d7e1ad45f48be517ce2f2421a84b90aca02045b9825f0b1a16c43f386e10f2a0f3436480610d7e2f5451a8bc90a8a0e3c1c6802f0066034c4ef46c98d7e1b145f28bc9086a1b0c5f385650d822fa40408b730b1a1ad412f85b10fca1b7c3ad918b0d9236b42ec8bb7064e0e241c1821d02d7063c15640818d7e462c3628be50d862f9c5e485650d921b045f48389070646c42ec8bb701022f342c58d9d055a1b1436181990af9020635f86c317ce2f5451a82eb02fe2f2425c86c517ca10d48d78759010201e454289df04ca466c38187050dc21b8c39087830f8a05ac08f4759a35e1afc3618be70d822fa48d885d9176e2f5451a82eb0d8a2f945e48565097210d4364838d070608dc0c78199079a2cd43cd826303be1b9c3ac51b18d7e1b0c5f38bd5146a0bac8c586c517ca2f242b284b9086a1b243608be90d6a36b431c858b10162f343718797079a46be35f8bd5146a2f2401780332342277a5ead18b0d9246bc5ea85410a760e3c1c48481024e463c59e910ea35f462c35f86c517ca1b0c5f38bc90aca1b243608be90a820e3c1c4838316e616346ce8dad0bb22edc156812b234b00440fc81a2a3171afc3628be50d862f9c5e48565086a1b045f486b50a7617548c585750aa217cc8d28b7304be163419385b10fca1b7c40d868b09fe45dc54251a5a3161b0c36086c50aea15442f985590afa175436486bf071a0e241c1917f033200bc11b800d234a46b451a51a580c21afc3628be50d862f9c5e48565097210d435a82eb0c72201c37091a502fe1c0c542807713be099406251a580c21afc3628be50d86)) (q (ReplayFast.packedGroup 6 0x56c5248ab5179a03748ec8c4a96372ecc35f86c10a8a0e341c7804101a227e42a083890256292400b8b1b179b32a464080b919a52ef61fd808497671b0435f80610a8a0e341c7804101a227e43618c6b013e15041c4812b14922e066158b73897a10e413281810aca00cc06283cd16cb1c245a0c7890f35010636086bf0d8631ac04f8041166b15946154b1b950a1b0435f838f0a760e241c1815b055a2ad406d8bbe9533340c1568299177d010601786c10d7e1b0c635809f0d6a30ac21a84b9008229241e687990f921fb42d790a904ca2dac02389f88083010407586c10d7e1b0c6358c2b0972027c21a802f02fe0bac08f87270f121e6c1e640418d821afc615802f071e0dec0bb8b1b239229240208b351a41010635f86c123922924615802f0d8a1b0c2be81f916821b0435f86c318d60bac542809f0d6a0e241c182ad177e010454c4b418d7e1b048e48a4906f60e3c0bb8b1b185600bc59a8d1680831b0435f837b071e05dc58d8299166a33d201fc6c10d7e1b0c635809f071e15141bd8c2b0aca2d04017801f003605dc58d804119d2348459a8a49007e27e404a842518852cd636086bf0d8631ac25c809f0aca10d435a854105d603bc62b84a50bfa2cd431b40418d821afc1bd8b41003a007c2a2838d008227e42128b6496831b0435f8c2b071e15142a0838d07120dec06889f9168200ac014812902ee292458d803318fa024c1278bb29683027c36086bf0d8631ac61585650a8a2d046748d6516e635fc210841318852d0635f86c10a8a0e341c780d113f21b14361837b0afa10948ed8b4096e71afc3608545071a0e3c06889f9013e1b0c6358c2b0aca00146748c9701720e7c1fd8cbe96cb093c5a0c6c10d7e310c8ee8bb28e0f1f2438340418d8a1b0c1c78545071a0344020857c9633099421c80c095670e3c2a2838d01a600640674a858d822acc35f8a85235a2922542ca850d861b0435f8c2b005e1754635809f0d6a0bac54c4ab380222a12558c557235d2a163618389150a1b141c6857d0aea156486e81fa950b0e3c29d838302ae1afc3608a85177e2ad40be85d50d8631ac04f86b5233e30ac21a85650972340c558802f15320f341b582e905d61e545b58a491012011c38189f9028e0312558c09f0d821afc3618c6b0aca36341c785450a8214ec1c683890256325c524803700662dac4fc8205237e034c0ce808b07f635fc27384d518c52a6621a856509722dca542c6c30d820a5c542475b8c5a1d6a533c5c1148b15542a949f7a37630aa3bfc4ff237a1dfc345481b8932043a402c011073d1d6e36086bf236e1d6c62b47b782fe0bac25e811d238e18e23bfc8230e6b1f2439a476b8d8a1b0c2ab85768eb703c469440bd817a2ac454c813b14cd02f605e8af90262300a398c55f049d1b7e20e83e4896b1b0435f8672895f159c174829fa26216c207ec09f0d861afc6068567168102f609a812f162d027e36286bf0a760e3c1c1809f017a056c55940bd81fa03ac36286bf071e0dec0b98b19017a04c462e40bd853e02f4257800a853f1afc362837b01fa03ac1c78173163204bc14f8c08817b1afc362837b01fa03ac1c78173163204bc6048161096a312400880bc896b1afc362837b01d60e3c0b98b190a8214ec1c48127148a03bc6298453020b0c4c27440bd8d7e1b0c3628c67071e0e2407e80eb0a82049c52282eb0a8a0e3404f80d313ee1b04634832902fa1ad425a81050dbe32a4640877f017a0dc214fc0eb0d8a1afc2a0838f07120a1c0408127053d12be35f86c506f603f4075838f02e62c6407e815f013e12bc652814719a512be07586c50d7e0e341c4838306f600640128023229a29148e880ef01da473c62980810aaa187c2a9429f81da291207ec6c10d7e1b14634832909fe1b0c63386b507120e0c07e86df10360a7c257858522b61a2c5e68bbc895f027c36286bf0e6232b43ad9121095e309a3adc09f01aa32b2398c7310d7e1b1404f8383071a0a7c11b8b810a8a0e3c032821513ee345c8d480d28e631afc362829f01fa1b7c40d86c118d20ca427f86c318ce1ad48ad868b17aa2ef2370c4e907c50a7e370800f07421b8400786bf0d8a0a7c3ad8731177a036c8d68a448eb7027c36286bf0d86319c5a3857d23951cc6370818f01fa1b7c3ad86bf0d8a06640f281f917021cc486e85410a76120406c86c88e631b0435f86c518d20ca404f8545071e0e3406789f700ca097410b429f8dc215141c6838f013e1afc36286c118d213fc0be80fd0dbe1cc48de86c318ce0ca43b5818f053e2ef43db89f7019e1b8400c800f0016035467a47b78d8a1afc05b80650f6e2e0214fc5d905ca0a7a3dbc00f033201348c780528dc31b8435f86c5071e0e242a0812b148a036c5de8545071a027c06989f7184e46d4257819900ca2e02370c6bf0d8a309c35f86c50a8a0e341c7809f01a627dc2a08389025632040198a44896b1afc36287b70d8231a427f86c318ce175c25a8471020b1b1435f8541071e0e2406e8104895f1afc3628545071a0e3c04f80d313ee15041c48c79006604160958a4481fb1afc362817d013e1b0c6338545071e0e3438f80fd148a12f4175811f005e034c4fb8033184d03f62a0838f0712049c04f86bf0d861b146338545071e0e3407e89f717ca034a07ec6bf0d861b14633810518a6) (q (ReplayFast.packedGroup 6 0x17cc54c40a99b26121c69240a19ada0e241bd80a101aa0b5466b91230a8202a424f85510d861b046de8b6902b20f942068b5b1b2e28fc26b85f305022fba0acc0a10012335c2a2841f015e03540548b691b7a448c2a0849f02b242fc5f741598152028406a86cf0ac2001c36286c3071a0e241038281034e05640638c288d9f028406a8cd7224600240548545041a02d4056841f07c601e46b681598a82127c0ac40a19ada02a46de80a1178a36da0abc2ad05210286559853b0d8a1b041c78383172e081c2d086cf21d20014050815701051b3e2a2853b08161b3a5cbc5510d8a1b0c360838907060dec107829505260b54010800b167a067c2cf8399172d2ace6b680a90a7613a41068dbd15660f942068bcb96b636da5e2c53b09d20f942068b5a9717204439d819296b7447c6c94ab38ac2150424f8551071e15141c4837b083e36dc5ad802100320b540b98b69052202cc8bf8ab300ee46845c58d5316f30adc6924b5b8d8a1b0c1c78545071a002c8748bc501612d665ac8c1f0ad22d6a054c5510a7603646138467182a13ac6b6856116f2008405483e107f605625bcd0e916f205661c4837b05aa14ec1c1838f02b2354c6db8d251796342466282b7028e2a025e7c38f0a820e245e74c158aa2036461384670ac23114106800b182a461459e4c458aa2036410685610d8a1b0c1c4837b0042006416a829122fe15f2613c541094a158406c802116f3311400546cf8a7613ac36286c11b56360c5bc8c270d9d311636286c3071a0e248908017185307ec2be4c1d8732119260ac53b09d60f7410686c50d860f8405891b123412fbe36086bf18922fea5acc6c50d86307462c856b16b12c8e36286c316452f7636186c9166e2f8c2b4856717dd2f3e6d6804502552f2e6db848b1a492e2e04086c50d861b0435a8bdd179e2e2c5ed8bd915be2a045e58b2d085a0d3412c817b0652162c2574b69982a2da25e9c60118692c2e2a0853b09021b0c6d08d6d1b2634246d98c1508da18cc6224a3f8a8214ec240838f0712049c24f8d731b2e343c6948dbf08da121c5858bd301da28fa60ac4850916347a5a9c6c516a52ebe0058551071a0e2414881c3033a2eba602c2cd022d2fb6011800b0aa20e3c1c6838906f602d40588173059a0a440e1819d008645a25f1cb470d8a1b0c5b18659166e30142b58bec96c71b1436186c116c52da66cb84871a512d4e5a98c5118292d1e36186bf013e2d1c5b4856918512ebe0089168972f17c41564b958ace15a45cb4b23975e2c8c2b58b94978f156c2a886c30d7e1504316829501aa03642504bc5a362034a599c3932189196e32d8661007d2cc687d845096571b143618b2b17c62f142b38bc696571b143618b31166615945954c4da1e606ba5a7c00f02512d365a68b4f0aca2d0a5b4c6c30d7e2d1c5b44c4b871e15041c481d103ae34fc64d8019001e049c0274b918d8a1b0c5d08b9f0aca2e425abc6c116ae314460c4b558aca2d52624cc4d0cb2313a621c7d70a9d3096007800a96c731945b1856b184930be00c9110985b198c32e803e985700541cf4c27998a0fac6d54b7f96ea19645bf4b7989b236f237ec18d22511b3e6178c2d0b1a2de204ed16b13c9014e0af809d00061b3c37e405180a600140284b4182fa037417381208e4f04841e58b410e4d3036019825d00ca47522f3c5e70aa5302619c815a98071af413185690b612fa613880ce97cb111413c80d097ab0cf434e4bcd887645c20bbc6bd0b5d040e0c3810302ed2efe12c85ac8bdf17bc285869a97671b0417c85eb0c99056e0c2815a970b17345c0c0d908cd2dae1948688966b17245224b1b870a0dd43984ab5804202b23dfc5350f7e05b2542c17d064a01940a84a4982fa1ae48e249f98006447409e470585d612f429a870502391dae26181268253006c8d5403f807e2a1436086bf071e15142a0853b071a0e241c18011002a005c0ad80d3055a04ac55a89f9177e292406d8c81006630aa01fcb1b00160e2401f802100461dac36286c306f604a416a85550ae91d6e88c81ae82531afc360838f071200fc0108541003204a4524876b00821b0c5f4875b0d861afc2a084a1094a174c2aa862a8ed71b0435f86c318d6027c59a8b6b0ed62dce00b83a096d700fc36086bf16d62dcc3b58d03002e002c00c8021231e325c690811b14912dce54285410a7603642404b6b8d821afc3618c6b166a027a58dca850a8214ec06c8a9989020e823cdc24b04211c2600b800a80831b143618708807f00fc36086bf0d8631ac04f8c2b0aca01043b5ca851b4634e436086bf07120e0c54c40418d86010436287098aae15d20efc2e903bd00fe01f8a850d821afc1c785450a8214ec1c6870913f2034400791d907411c2636086bf070614ec1c7876b001e1c240ad8ab5013e02dc01f86c318d630ac026856503f2477a384c02f013e10e4132818100820e9436086bf0d8631ac03080c50e121e243cd8c2b0aca12e41e549f78ba6156c86a476b8d821afc3b5806118561afc360838f071215040958a490d8631ac5b9809e8ed71afc360838f071215040958a490082027c29d838302b62f3455a80db177e2c6c0328b8503322dac3b589f696371b0435f86c318d62e0404f4041807e2a1436086bf071e15142a0853b071a0e241c1804101a227e45d98b1b0256) (ReplayFast.packedGroup 6 0x45ec05480d921da154429d84670d9e0f84275444f8142023436183b315662d1c00585ff089e1eec0eb81d11936003c69f49cf8bfa15823fec7e10ff9065e0c58196902f1f8440b48278f7606ac572809313b91eee5618093139d136e8848b3c889f0e3c2a2838d00ea033a080c6c30d7e2e942ff8ba08153113c1c480a90aae157c1c68203003e02a4080855b1b6e364c2448d25104e0284046855f06f60e3412782110906155c2a886c30d820e3c06a87bb22f60f9408b90ad09b5209e050808d0152157c1bd838d049e08342ab838f0a8a0e241d9844f03fa080c112819b019e46b4025444f815204042ad85570d8636dc6c98da1168e17fc87687bb1b7a135c5ac41018202103422747bba1da1eea227c0a91b26157c6a9853b21da36f427483e509ae360c2c1844e8203028404680a90abe0dec1c6824f041a156c2ab8551071e15142a08389104e07f4101919521ee003c112801f0016033c59384a30202012a593c6c30d8236dc6d08db31b5618cc62a867b161744346de48278152156c2ab854115662c2c251855f0aae354c6d0882716452c2e36286c3169230cc61a85671b412ace2ab83af16151b3e050808d041a1b3c59d8ab313d72c0c04989ea905b20b46db4b0b8f9e3682559c097013226ea054d0ed015215742a280a1011a109429d84e907ca1b2429d84e90a82127c36186bf16162acc3c68c3b187a17fc6db4b0b961636f2592cda1163b1b0c58e4b238d8a1b0c5a64ab39aee2acc6e24b21871a0e240fe8203001e43fa413c1d703a2326c5a78d3e8e931514050808d084a1b0435f83e50d922e945d18b9d2172195c6e046cf8d8a1b0c5d38ba91b4215945c940a9814202341bd838d0e92093c2a284250aaa150429d90ed09d20f9436480a90c4e128441386cf164102a605087490a8a0234212853b21da13a41f286c30d7e18b459182d1015235b2364c6c91ad92c8629d84e90d8a1b0c5cf8ba1173a2c843c685671b511b3e29d84e91aa6151404684251ada368485f8d830d9e104c0d58b4a96471b0c35f862d05a20e3c046917b217e34940af8b0c963b2c8c5ca8b250aca2c7a3a4c7491b6d2c2e29d84e916d1209e1c6838903fa2d3c10147cf8d861f3c41349db93b6024c56f4749814202341c6837b049e1d22559c4851b3528fe2a2808d084a36f46b68d83105a104c5b4482d9ada12146c947cf8d862d4c6288b548e9314ec89c84e9014202342a284251b7a35b41f28b5b0d93104c6c1465b87260ea2050cced0d920364050855f071e15141c6838306f6092c011820d0016196c20f874907ba46143e782cd02e602b400b8075046d209e5a98c170ace2d123e7c55107120a440e18bc923011d262a280a10abe092c32d841f0d920364011800b0aa211941cc83e28e77065c2a791910e751b2667680a10aba154436186c10496008c10886c9175e09ec2f98db7175e0b342ae855f0a82127c2ac8b0a8d930844050855d0abe150424f85590aa21b0c36082870502335c06a85f3161628fa32dc02317da335c05a40a1a21a028432d87490f76156c2a8853b07120dec6768025001613ac20e83e10d920b5424c88268d93028467680250f9e1b22413c39908c51f3e1c7854107121264089912102551eee29d84e88e93196c3a480a10aa2119c24c86c98142156c1c4837b05aa155c6768d531b6e368469286c9056e2caa3a4c0a10e920f9420e8cec8f1b135c6bd4749814236f46a98d831b26160c269844f831a364c2ab8da10ab6154426d90dd089e34fa367c6c50d862f845ef8567165d19f636186bf013e31842b38b5e8cb7028467691230dbe036406a91230ab6196c33e46a98d8a1b0404f8c5b0cb22ff233ec541094636f46db90bf1a4a364c2448bee8cb7156c06c91230aae154436186c1050217cc26dc5410a7612043618db7217e36846848d931b6611b43198c46814343b46b680a11b79090e26d86a50f761f2441741b1802e068a0acc2070b4102866768393014215540ac80d90d92154436286c1071e0dec6a98da1031a06c4241862709362f1c1488173052e312c1218239040e06b42d087511b561dec2bf8c4284870e4c106821304860eb42068ab284871e2c3c6881110261cec3e781910a9e34fc2bf90f71b5506c667680a10aaa1b246d08b471aa606341c986c50d861b0435f862d055e1d2428f8243047206c43a8877b0fae196c10385a10d9d196e5ee865b0a9d090e35f86c30c5a15546d085fd0aa21b04108827b215e36cc1218b23172a2c9c58e85d91649090e5a386c50d861ad41a686a9104e20b441487eb10321d9c121825904aa2d8c5948b610cf619f48ad4749968e06341c98b570caa153c3e788130f1a1d241d58c51035d2e5e88486cf9b5615fc2a741599ada14ec27480a102b236f42a086cf0906189c250802100162e5c60986d38726354c6c990bf1b060634228805f0da5304e010838f0a820e241f280ab178b4484095810c972f08345cb83e507c601fc2068d53198a063402b8b32972f0e3c2a2838d083e02c403a801101a51b3e2aa86c90d861afc31682d10d9d2d461c9911b21611b3e05486cf1b422d5c5a38c510cae2d425b4c6c10d7e30dc61c865718612ace10680b50166001400c91a1073d1b3e36086bf1836304c32b8c1882b314ec05085510d861b0435f8541000e0354250862d04fa)))) (q (q (ReplayFast.packedGroup 6 0x1fac3b3475d8fd61d723cac8090f291dc640487708eef20743bb47d58fc21fca396c7e10e591c3e3f0870e8f971fec3ee46f38ff61bca3e2c8130fb11bae40986ea8f8320443f8454f8faa153a29ac7cb0a691e163e285348f071f0429a43718f0a0dc236dc78306e1000e36d800284871ae428c865709e6090a226c397089911461cb84508187060406141af831a06ba0d6c18d03590eb61c983ac82db05ec0b649c1886a300a03dc07b181117be36085ee937f1b045ea49b383122fa24d8c01517791dae0c3876a935f060458c482d8d7a4632414c18b230d209e17a917e8faf004c89647d18d824512069c18901a503360c480cc8197062406540d183120342067c189019d05560c2815482a706140a94173830605ca2dec6c50b7916ee36285ba8b731b142dc45b78d8a16da095c187025504960c38124824f061c093469f8d821a7a328c6c30ca11ace35f86b28c9f1b0c327464d8d861932325c6c30c951926361864882e3060c0b84175830605d2358c6bf0d611abe35f86ae8d5b1afc356469d8d821a7234dc6c10d351a6636086988d2f1b0434b47cf83122f923e6c50722ed1ede19c915c8f030dc43c0875590121d523c3c3710a6a458c3c3479d8a9e2e2c3e6477d8efa0dc23c4c3710f121e1a3b0c0c7010d1d660c690ea8da70e4c24286d28ea308e410841bf872606fa0ddc8290ec102060dd910d01010e3e860873c810302046b641bf831a1d6a040c0810a8a06fc212853b0e7614ec2728541093e36dc51f8cec837f06fc29d838f0e7713a41f2438f881a2f2c6de41bf808a151420f81bf0b5e1cac1c7837b0e751d26109820e8e770b340b9472b8496008c05a46d389a61e72040c0450d861afc2a080808d9f009c60246c9845a083a2d7c24b0046072a26dc0450aa5113e12580230aa60a240e543a987f608da172c569166d06fe41686d2837701140cec5d30aa5040686183a88153062c39d40a189160eb2040c5cd216e18aa022c551071206fc05480d9008a06ec00581b9052206741c685590eb1011605480d9037e0e341c480450aae07f4101801f184901162a280a1011a10941bd838d049e0e3c1c190ed041a45ec02280810d920f8459d915d0202437c050808d06f60e341278081008a43b405480d9037e2c843e84101814202341bd838d049e354c0c681bf039a06b43a8877b0fae1b0435f85fd0ac2158c080809513b2211c4eb8dbd0caa153a080c6c302021b1436086bf0d6a26bc5688acb159e2b24527843904ca148c25c8a490b5e1fa43e24101959a02544ea4081808a0284046837b071a093c1068545084a020486f80a1011a0dec1c6824f037e0e240fe90dd033242e45c88da28103011487680a1011a0dec1c6824f0bfa04042b18560808b0e3c050808d06f60e34127821122f608342a28425037e1b1436186c10d7e0e241c180450d92354c04b809907c208f411d8c711ada2cec8ae84111386267c4df89c513820ca404090df03fa43740cc8db30bb226c2040c5fd0c0215844d9856304f644cc17289b0808b0e3c050808d06f60e34127917b041a151421281bf0d8a1b0c1c480451b6e15540fe8225019e02046d0844f012627942b289ee889f2c142b28afa808b0e3c050808d06f60e34127917b041a43b42a284250152036436186bf0a760e242fe844f09d60f8459d804505aa020436785ff13d6042c26d46cf9612024c4f94081960e024c4f84045814202341bd838d049e08342a2842521da14ec2fe844f09d60f8459d838f22f602a406c81bf0aa215041c4829122fe0204252801b02520114086408181021b0c35f89db17a630e2227c561014202341bd838d049e083405480d9037e15442a0838908ce1294227810b0016066c00881fa889f0e3c050808d06f60e34127917b041a02a406c81bf0aa20e24148917f003604a45e7810c80a7016c02940818d861afc2278c410101113e2ff860517a104062a280a1011a10943618ba10152154436086b507120dec2fe88270d9e040416a844f173603ac13d81070be61d2485c8b87144e114c3db80df1731113e36086bf174a2e8c5c681010cb235645a88d76837f113c2ae8db7089e15646d0844f015203642af80a1011a15741c7854107122d1c8bd872b037a06fc59586050f9e2f14252472b871e0284046844f0abe1514212872b0d9245ec1f086c5041a2c7459d8097013226fc4db85691359277600e9110889f0284046838d06f6093c22749cf8c661822395c6c516461cac2b58567181d1cae36286c3187e15a4608444f889e1cac2ad8db68e571cac22790df16491f46054919f01421b24884838f011a45ec3608dbd1a4a36cc6d5815f0cf62b3a395cd53089e437c0548211014243bc0c683010a76273c2b08d6d1b7a0b44313839300b634945c2815f099a13ac0a2872b0ff61f445cb49cf871e0284046917b01521b1436186bf0ac23684316849b1a4a057c59581ab15862b042b28aba889f113c4e785571649136e26d800a939f1b14361857d139d209e5c486cf8d861afc5d286011741113e36186c50afa354c1c780a1011a45ec05480d9139e17f4106838906f6368422786cf05aa1eee014849907711b3e10680a901b20e3c050808d22f6368422790ed0aa21b0c29d87bb08ce1b3c27583e11676209c2ff90b48f7702a424c8b7916551b3e1c780a1011a) (ReplayFast.packedGroup 6 0x2f9e02d911497c72bbc56d80f114192be632b8af896c70fec1f04b5d9b6e27dc6c94b4780560ef23f2c0450d861afc8e647db844a004c0d142b38566154a3cec5fd0d4912d600e800f03ca013a22cc00f17cd0b968cf8db285631f6c2ca40fd871a0e243f2403f8d8a1b0401f910908b22eb407e8d7f221a36242d0820716ba2d1c5b18be30cb20b920acc01f0fb903f65f98081008a00fc25a83bd17e244242068bad0d8a1b0429d90f716ba46142a985a107ce1024103815905621e7469c80fd08ba13923cec0810a8a2fc48848423007e12d436286c10b42084c5d6824b014e2d743ee8bf31836062c1ca879c85630e341c4838306f63504667818b05612fce2c18dbd02b343bc0ac4b6783a206b25b1c6c30d822d8c2b4856516cd2fc601f8045096a0eea5f3c1e503452eb6020808097570a640ca4b5da1ee0204884803f008a15141c6838903fa092c0da8b5c96a310345a84b5d88460eea59fc1d103261d1c0d6445988b22c2a58cc3950da11aa6157867d852e0a420acd1090a76139c0ac40fd8d5203f4616867c8d531b1436186c10d5230b432b8c071816159c59f46a98d821aa458c856716ba196459c4b198d861b0462f865917fd2b8e2a080d901aa128a22cc081007e1b1436084590b42081c57144598ca6442401f80450d8a1b0429d85530b42081c58c84e508b211741d0800507792b8e61686c10d7e2b8a58cc6c10d7e2fac611865918412b8e5f9865717e128c658c83e48c0f18cc30344b5871a0dec012802b049d056601f86c50d82056425a4a1180b61b5a3f5c01f077900fe01f84da8d6b08b4106467f800e067c149461fa33a1e0a2d5c4d308a10ace30f8c2885630e545f341ab946203bc571407180aa01c204fc055142100fe01f91091b0500fe63880810b0a011436186bf0d6a14ec1e78395183e0abc6088d530b9a17442e38db71b7a36cc15885830ba613946c984d3056606ac04f803f175a318412c867f0c661e243f785aa83570ac43008349031a1b1436186c10d6a2eac62f8c590356096433f87890fde1fac2d58435184d30a62a085d30945307e61486c50d821684109808121ee01046d08d531a7e307c61ac19318671cf4618d0b3035d30a6040804518220a241084c27a24e1f142b646cd8d9a06ba60fc04503a207640e68d53183e326a612c3ff07c1307e00e81c69837306c64b81d11911306e0e781d91a993066179864e982f14042754c15802e0e7a609c26d0b75304601581ca981f0d7c0ba4c0d897e0eda604c47d180b00541d04c0384d6034a5f7c4c302552fb6343919d22dd2fa6244844c97cb051c03986f321ad2f8615b81ae97bf05cc05a4bdd8666099c1c84bd58cee19c42828b9a8f3332ec65c83908ef31e643bc45e18c6617825e9c1a3039a06b25e8c01704ee0e7c22085be979f131c0934bcb84e616ea5e4c7fd0e992ef62ac8bbc978f0abc0d74b4b89122d2a5e2c48507552efe21e83ba977b079c0e346a7a2ae1a9a5d7c2f504052ea61548290974f0aac0d24ba5888626ca5d1c02b004a3b6a5d0c671173f0d743594b9d8cee19bc198869e97370cdc34f4b9985e619325cbc0d905250f5e20983d6972b08e48584b9389060eaa5c8c47b07412e360eb81ae971713342418b6097130bf43264797879a1e5c3c24b6996d211925c3c4df0a912e1633a869f06e61aca3edc7db1b392de623d8b6b88c62da600383a296c3173c2334b5f8ab207b416281c896b711042dd4b59887a16ea5abd13d22092d563c883aa96a711b42264b4f874611a48824b4d80562cba5a5c2b701f52d262ab83ba9683073c0c94b3b80220e8259bc43b073d2cbe2ab83bc96530adc8584b278ffa182a3d3c7a70f092c961f38b2388d20e8a590c01507420e7c25f85090a912c76260864c963313342284b0588d20e82304c6090c0e1adc1a48afb93e61a9a568c3c507552b3e31985e293d727ac2a74acd823603e438b911295970aac0f181a4959319a42a94ac38a260cf40ad4407880e0e8a038c0b900e12b062098b32956707640c94a4f890610341df4a4987b644f44e14a3f8f661d0a513c33b0d3d284605c90d70de601c2504c5d101aa0b3414a49f38dca20ba4f8c017074527be1cb800293d71ecc22649db802e069a1ebc3d707ce0e7a4ecc5c30aa5275e00f804a93ab174406a829493871354228481d88260eb2409c7e90f09182e30584510d42133433b472789761c9a257c263095d204621b8c0c8e0b05fc382477f82fa1dfa404c6b923451fee17791648fe7282450847f1896e2d023f5c6bd177d1f86008804e8fbb004402647d98d722daa3e4c6bb22b51ef636191828f530bd48a346398d7618e231bc6bb0c6d05460be81508d4b1adc35246a78d6e1a9a351c6b70d4518d635d86348d0b1ae434241938316064a1d5c393075506560c581948323062c0c840c583020312060c181018116ae35e85aa8b631af42d8412182fe048208ec17f0239047e0bf811e8d0f1ae4343468b8d721a2a341c6b90d051a2635c868887af0e541eb43d9872a0f621eac39507a90f6e1ca83da8b5b1af42d647998f921ea23bdc7c90f311ce63e4873880071dec001471b8ef61c6a389c77b0e251be63bd86f88ddf1dec377472f8f7a1cba38cc7bd0e311c463de87108def1ef437b46ed8f7a1bb23d3c7eb0f4d1e8e3f587a28ecf)) (q (ReplayFast.packedGroup 6 0x83c10681a3034e33541958cec99d30cac6744cf3841e0834676c35319d309a407e4cd78a22056a66ac1a705ea068a362c6c5159d334e00781f50349333e11280130fb60bd40d34c39805630e265fc00f03ca32fa486c67b121933263198936921b243445a806510cd3316284837a997f068c19981a4997712740894cad83ce15640d18005039132a601583be9313088c10749818662083a4abc1a712a70cac10749078876108a47ec90712a623f42c68956920f241c2c7858b1219241e4838591130125be260865087530fe41d44933926e18042ff8932926f24dc4b786051311329617d810c993700740f581c29823157c6084a4989a6292264bc1b9041a3204629827101f932262ac89d8928b138c5b048b9917204bc4a24c8184220cb41064c7d8672083a63cc18b031a00c417387818f02076a638c44504f231ae06786b50b7531a6185820e98cf237c32c88e298cb08b4364808918c70cbc8ba4c5f8abe00ac62f4c6185de316262fc1c705de08441a88c5b98b6084262ec2490421316e1068c5984de0cb407e4c5783ce15642bd4713a20a1c4c3da4c53838631461a882109893087c106486d8046311a384c189030a061c0c5818d0e12001c00480d5189233e46978d190fae32cc0a3886d0236012c6434c498312061c0c58c5118a631240258c8498a7344c6268c8298a3312c0c48185031631446898cf319aa1f5c6298caa98a3312c0c181870316312467b8c5119b531360c48187003a313262accb316ca32aa627c14719f11c26627818503121f5c62a8708989306140c487d7030e312c6248c4d801e313262ac189030606140c3818d18aa33e4659814710da20dc4468c571a32046c0af8c870032337a62bc005004204a466f80b9190d31560c481850046009c00e8c4919aa33cc6558c8318a7051c05c8836989306140c38c49194631ec6688147023621b2624c183030a057c4468c4918ee051c63f4c498306061c0af88711892046c6534c4f8306061c0c5818d1a5e33dc6278023004e007466d8d13190a31460af811b10e1313e005818b19ee06346978387030606141c0838b06f2061c0028c4b19b62d94689815f111a21c40a3811b196200346424b658306061c5b24c4d83ca0122625c1890306311a624c1890306057c05c883a988f092c0564c45890e445a620c183030e430485983ad035e03c40798a06947b06240c18187147a266404a8a12987f174c23146bf87261afa61ec5a10b460cdc287869a987710f413685bc9873157c1dd4c378a72434c2734c2d8b4230a622085bc8a9b15342a586ca984303ec1d6871b0f252fb625f837a97bb001c00290c10dd642cc1d5803d035e120c08c82af02252eb62e88292970f0d540b94b5d8b0613641ed4b3d872a436a595c2a9051d2c8619c91749617034c571c26b04192b1e5cc86110c32154a562c4c10c9d14c6295852f0a6219641a18bec956f035c24d85cb08c52a66108820d065a09c411b4a7187f20f82526c33b0b3a1a72501c4c905fe04aa4e8ca0300ce01ac4e84a0394e201a44d349f784f2034a3d4c5c7054e0a3a08ac4c9024d0446088800902291e3627183e28e7710246154549841a0d4c10745418a061424232453b8116021413880d0807f00fc5ee44db807e2c821c8c03f170d0e3601f87a886f700fc2a440fd807e0e42040c5bd0b6e09b4022c2210419010601f820d038e072c11082ef072100fe88684db071a0dec01f8041049e083429d85d30f1a15042e38a988083136c2e980fd010214ec20e873a807f0204015803f13ee002c0208b3d041d0106040802b09b627dc0058045051201040e449f7a3ae2b8c040802b008a0ef24c2cc2716291f960988a968f63015436b478d807e2cf23adc5e5220a1b163d987f48d8728fc88246c1802a102a159c527069e45e207ac71701e903f61598b0a8083010407e45df94ba03b45014545953e2c040978bf489cb2934563813515890f5622984e68707031c02542b3975a0aca172c18d18990ace01f8dab07060b94159438983ae06b21c1c67b01020acc6d084491b06160c32983950d861b0429d8b5d0c66261487187d50bbe11a406c85d318410ace01f8dab056600541c142b38a76194c272878d1b26360c2c186c10566062c4bd8d3f0cf643746d942b381020acc6c18395008a438c85d87b121f21b54234845109060efc20683d507ce0e8a1c1c53b0ca613946c1803f0a8a102c3c683831b5600fc2a2853b0816360c2c186c50d820e241f5875b0f6225ec2c589748f630e5487e475b88d2464c664846d19510e262c1894f1632016466243838b060e5401f838d07120e0c1bd8d8f0f3201641f583d9129e42f2159c081056600ac6a942b3808a1b14361857505651afe0c6848b056e1d6a159c2b3010118a655b8b2d01de286a159c025031a360c1ca86bf13ee18a424182b319d23634886805d1b52134c3d842b3835200a435f8629071a0e2400f8203008a1f941598b2a8fcb0abc3f246bf805201142a086bf033a128a35fc025008a151421183b68c53011436186bf0b9a18a2613cc01025e2aba611c49908cd308627584648df71bec04d4b65859a04323b0c00d0ec10f2e5b283ca983f00ac0e44c1b860213343324c0b84720832603c15d047202d25f9c027038d1ca60af805b028a1ca407d4b3189122cc25f8c01d0015) (q (ReplayFast.packedGroup 6 0x297c29386b9031226ac0bc86a31556099421c87890f0e203c34086388d47151c1c585ba8c6f1ae40c28189135605e42a385fd0d46158c31b880f0f1209741328a7317962aaa351c177030a151c1c585bf1b4e2aac2b28a9c89ef0c7435c86790306061452f8341031226ac25581770a860e1c0bc85470716463c33980bd232216fc3278651155617f42ea82650d4620ac418919d0f121a1c17184f714fa464e2f68aa2a32305dc6d88185031226ac0c18a5f23222aac2c68a73232632848cac0331539464e8c98bb783120e041c5818700a2012c0fc8bb6a327006400d8cf102be34aa8c8c185031226ac0c3918d14da01440188ca0a31f19e42a1838706f2463c357864d0b8619d28c7c6790306061452f84ab02ee061c30686170c2a2a0c08880ed0cea34aa0bbc3790ca61ac40bb51358312060c4da826515e52fee0c1818515ea04c454a47e5830606143f249ff830606140c389ff026228325bfc9af028e047250acaad025e2c4a4f9c12f09fe2c52255c183030a061c50a812f140905de29e83810ca61a740c48183030a151c05e9187230a27840bb825d04ca2dfc5e58bfc82ef0614548853d0702194c34e8c0109fe0ca40c18af10a4e0d3c0c38a370312278435b817902ee2fac21b84bb0f0d05de0c18af10a4e0d3c0c38a370312278435b8543070e05e417382dd05d60b8c59c8bc117fe2ee48c68bfd087205dc32791630bfa186c5fc913517f612ac4f941778ac605dc5f587ed09761b928c6c547071615cc2df5187830606143318659130946160c181850cae1f963f28af6a30706240c28381071608dc00a8084a3030bb416a517fa28e1e4c32d517d9afe0dea8bdc361049e15743594f1184ce08da283c50722e936b66d68f109643141c5905179860e083a8bbcd43027d45c617b84c70255459612581c6821304240b9516385f217b4328515d84e2034a8adc05b0005455e23e847f06f545361fc83e2a28f06340015145831620a414c854f0b12179289ec1250986131c22f51338b82154a898c5c90ced44be1f1843b07c944b62e1868d0ce944a6281840aa24710f42de511d8552171c2fc511b849a091c07e4407802a101a88cc5f105f217e288ac29305da0a52630c351034e31840d2510d8876173c2a085cf16c22fb4232510988e60e8287ec70f0e8143ee00690c6a1ef44148978664a1e7170c34690ef9a3e19c2876c2c321d70a8c1474d1986e60c444b08d18a1bf0e5c87e50dd8aae15e286dc21503251d1e0cb87472161435615481a497b30144587c04b001e07f2521c183030e2f6458780ed148543161279138a17f120c08750bd821a0444014849ea173008405750b780ae016c65150b58aae0eda693c485090e349a856c555225532c665890ac943f287c0778aba9b17324c1e28d8aa15f06240c38011009142b602b8cc2a15306240c18025083a02ba658ccb11d7306240c289b09963017c6c0481b8306061c06b881a995718ec2f942b18cf60ac262ac7211761311e194868694d7150c2ae855f0949265e2e382908d9b024c66d408f8022005463b837907160e1c1c080171962023c0e681cf1d7232ca047c011002a31dc653808f02360014003818703060054655810d055e004400b8709070e0e2c5b28c5514d607ec47586cc811f004400a8c77002e001438483870312060c1c5818710fa265c50f8a0f03f600f437586cb011e311c6514eb9802a0de41c583870702005c65881a9000e00142a18eb903b232f42ac857b03920b3c8d78b989d73329c0c38a1f02363152535c387030606141c0838b06f2005c00a8cb103f631dc65981cf14d604b455d4dc58ba20c243384dc185e2072269cc43f1a7136fe17a82ed0391255e0fa80fd0446255a1eac50107a936f626b84509b6f141c0ad4db3803e0eea6d6c15f1d7136ae4dd80ed133136a6132843902ed368e17584bd023e474c0614da181260d2c0b64d9b85de09a40d982029b2f0bac31a4d938036045a6c6c0d90ba6363414a8d8f86aa05d26c6c35b02e9362626b91049b070fec6154d7f897e0ef26bdc285034d08d628384e8846708d411880fc845f08bc11980fc9aef0d7431286b28bdf0cdc2f74d73883a0f826b6cd0b182a14245b94bbf977e16f261dcc3b1871359613380fc9ab315748a54d5389821922374c6e900750b4e01382d30395245e243844c9187144c8ba4867887a16da431c1e5001e00742ac8bbd034a116442fc1c906b20bb401f44b5801e12d417b81a490ab0894107484f8d321a7c28286b30ced212e1b18174907f141434e4833817220cc4278037107d211642288d1118620ea422c84b108a026442a484b8126230c48b483790be21144258837109e219c431885904b205f4194856522f9353634e85f8995b09141038cac9a83083c1088223043e340e12480fc995b079c106820f195a068412482ed1a05152611285489a7f25843584549841a083c2a48cce9303143c4c04d3984d6029c0674d298cb2198c4bd4d258cda1aba4b0c36106ae0842435c96111c602544354d21898a2dca628c35918a124e64b886031271347e1b086b29a3319cc68bc6770b861a7a689c01719d9260652689810d39343e13685be9a172fb45b94d09844e169a461c097012a230a674c549049d333e00982250fb6333c67481a69a070cac07e4cf78c3e1a1a67ac00519db) (ReplayFast.packedGroup 6 0xc7434388230dca12dc25884bd14b6297453185ed09ee294405e82e30a6113e61c0853d13b21a720dbc14f02d204ec0c28183026a0de428a851914ba13e405e41698312060c2a3838b02d226d40db84390b762bca0dbc1b70b0f05dc1c0853d1a2e05aa0dbc14f13fe06dc5fd84bd05d618dc0c1818502d2295409984f5119605dc38481790702151c29e838b06f21c14372880d104616ec3598af30bfa18d42ea869f0fca1f642c386d88e4b465c3738a9c8e0b053c0c181690a2a2bbc1bc84f98d66188430e8552836f18dc0c18169029e061427c8705036e145428c8aef09ee02f231bc18302d206141c085470a7a0e2c35e86b70d722bcc05e8af70b7e18dc34f4705830605a40a789ff09762ba227cc183031226d4238c43715d106de0a78183030a05a452a84f5031226d44ff81790dca1e0c29a88230f8e1b9c8cb81b715e6463455c8ae904c20b9c55641b7829e060c0c2816914aa13d40c489b513fe05dc2a18387070214f42d48265036e175434f86510c9a1f942aa87d90b1a13942388ad505c62ab45744471830606244da8387070211c403080c500620ab40cc8ab888e30e041c58237033215e20dbc183030a29541c0853d188e2bdc34f85e908e22bb20b4c1690a7a0e0468b816902ee05ae3398dba82d306140a781310a8e0e2c0b485bb152505a60a78131030a05a453b8189134a146c4ff83810a7a0de435986b1036e17f42e48bfb097a13e42798a970d3e17540b58d970c42188c4018a8f14fe1cdc0798da082d305a40a7851b026227fc0c283810a7a0e2c1bc86b30d6217f42e481b717f612f427c84f3152e1a7c2ea816b1b2e18848bd862310062a3c0468a7f0e6e03cc0b644f9829e27fc25e82eb0312061409889a508721af428d8179070214f4372880d0c6a175434f8674836f061409889ff0306061c30b84f714fe04440768d2282d706141c0853d09e613bc54b8a8d0bce1a7a0b4c185029e04c40c1834f068e02f48c78a7e829f05ac2a3838b155e061c0b58a37036e2ffc25e82eb18aa0614548818913c2060c578838702f20e0429e838b04ca10e41598c270d3a1a7c2e1814f023a0c841928149029a2ee45ba91d5005e00c459c8199104e4524102414f830e28dc0c489e103062bc40c2834f02ca05841a58347017a368c5c78bc10c6e00bc0188d9b167104760b4843904ca1e1c1b8814b029e1c1c39289af02be04720b4c26502d10ace13284bd05d60ca4159816982d2059c0b183710e0e1c945bf42b3865213fc21c8265097a0bac3c3853502ca058437389af028e1c120dbcc5502d6061c51b8185152206244f0818315e205dc2a1838702f20e0429e882b036e0b9c16e82e316722f045dc918d0c2e2ff405e84390a4e13e434f864d184e17f45f584ff09760aca27cc187146e0614548818315e205e42ea85ed0bd62fe461384f9096e33da62ac16b0a8e0e2c35e8aaf8b762ff20dbc16b105e20ac0db8187146e0614548818913c205e41b8880b17d520be0c18af1030a0d3c1a380bd0c2e2f02415c18502d62a440c18af1070214f41908329177236a4613480b8e4a1c1c25d8aac836f06244f0826104ca2ce48c68bfc82d7060c25581b7025e05ac30ac4bb15fd13de1bc86150d65077e30b80bc82d7060c0db812f031226f418d84ab070e05e40c2838109ee2afc018826105ce20bc05e86a316221af421c880b067e2b8430b8b130ace20ac8ea80c501b61c0c56c91610eaa18e40ef85d502d520ae17382610062060c0c2838107160184032814709ca048411b8723031e1d5c0ef480b85ce0984018837110161c1c415482f89560b9c0c48183025e26f41308031063605e42a3838b0d6e0d0c4058371028e1c1c062843918a913de0c181b7025e06244de84ab02ee05e40c283810a7a13dc557836505ba0bac1718ae116262b648c68b110872185c05e8b990bfa186c586851f0d4a20bc37289f31b5317ac34f4b99830604bc0c489bd0636150c1c38bb30c9e2e644f98b150ac6175434388210fd236a230bc3790c2e1aca557c1b7025e060c0c28aaf067e0d0c57080bd231f463c8c8c37918dd463e1c0853d06f21a7434f86b30c462762637c6b310621ac2557c1b7025e06240c189bd0a8e0e2c557826518ab16ec5884aaf836e04bc0bc84f706361df43ba8aae88e303742384aaf836e0c6c0bb8304955b00cc21b8a9d824220ae0a380c489ef060c35e86bb1622463458941b7895606240c18179030a0e0429e8a5f13560d0427b8aaf0d3e06dc2f585e914fa2a8c18b82e301be12dc637880b14da4634555826517621c848ca8120901700c41308c55024106de29e8381030a13dc557869d0d3e170c2ea818314be0d040c489ab0956151c1c58aad05d612f454e85bf1556099421c918f10560c6418b8a7314fa154c0db8a6d0062159c31c880b05521b8c11b8061018906de1c3838b033207f40db8210905706140c489ab04ca12f417586bb0baa05e41bc8789101e20aa8c7c18509ee2abc29e83811a2f345c34e4da78b8619da54ec53d07021a7434f85c30cee18de1bc8a670d6513de0c1818514be0d04255831d09ee2ab417584bd0c6e19e42e886749063172433a482b9b2e17f435946378d7206140c489ab0306297c0bb81790a8e0e2c1bc8db10c6e1abc05e85271056158c2df8aab04ca1a9a415c183030a))))) (q (q (q (ReplayFast.packedGroup 6 0x224548818314be0d040c38a05031226ac0a7858502f20e2c299852d086610e4217854515562a842cd8597130a29d40a88689104a1e2417382eb14da20ac2b9912282a3060c0c283790ca6047632c80c18d6202f2044c0c1025e0544044811d030606141a180bd067e2b840b2c3790d621acc311914a811306240c180c1025e26f40a781850d7a1ae45558b150b2e1664580808900ce31b20a8c1890306030409789bd029e06141bc825d04ca1394555859918de06240c180c1025e26f41328aab029e061412e84e50b362c040338599130a19cc0b586c9199904760c180c1025e12ac30a8183018204bc255814f0b0a061408e82dd05d60b8c570882b15b2185c05e814d130a27cc8c387d9104620648aa81510a3e2c3430d89e917322aaa0a8c1890306030409789bd02f21b9421c86a5155617f44f4414d8a860e0429e8bb30bd644c434d411d8312060c060812f137a0c6c255817906e2202c060812f03062bfa060c187146e087441584bd0d7605440a6818913c2060c578817901822ff41328439023a05940b087c71b4503060c18af1030a151c1c5837901820d3c05e85bd0d622cd435940c1830e28dc10e882b097a0544060814d031227840a781790a8e0e2c15985630b790db627f868a85671aec2c288090c72300440785990f1209745ba421d82a203040a6818913c2061c51b814f0b0a150c1c38179105e087463986510ac60a7c5fe87bd167201440188c9c843b20bc0a880c1029a06244f08187146e060c578814f0b0a05e40c2912d09ee02f435b8a9d17fa099408e87890a5612dc4128bf90d1617a46004151818205340c489e1030e28dc0c18af1029e16140bc818506da0b7417582e3101a20ac5dc8617017a149c0a885eb0bda26145fc84ff096e0374345877f1046019403386e516ea151421c859b17f905460c38a3705d620ac16e880d0a862b1a060c187146e150c2ea80c105ba0bac4068ac7105503061c0853d0baa0544600869b030e28dc2a18379018203745fc848101b2173c8698b610aa619dc31386b2818306244f080c116ea09740a68187146e05e410e852f0a5612f4542882b0e6a20bc1b8421d831227840608b75030e28dc4088bea82a3054441585d91772061c51b82eb031227840608b7500ca09742ea814d029e16141c38381055a063c10e8beb10161d7a0a8c5d5031227840608b7504ba0acc5fe86b9029a061c51b8543070e05e441787bd16722fac173880b06e103062ea818913c2150c1c3838102a22614060826104ca2ce45fe87bd105617648cc8bb8818305444c284ff031227840c18af1029e16142a382b317fa166c5fa843300ce18dc37187a301820fbc0468095102518de0c489e1029e05444c282b317fa166c5fa8067030e28dc1c383810e66201c31b8bb8856713fc35c814d031227840c38a3703062bc40a785850a860e1c0bc8185056610e44158651105e158c41687ef0fd21e2416e880d0c2e2fac05e84bb0a4e1e120a8c14d031227840c38a37029e16642ce8bfd17ea019c27e8a8d0e66054454b80db17712a5e0a78387070218da546c18913c210e4132814f0b0a29fe3f485ac90270f3c2118bf6829b053c1b38369064a0534190814906522dd45dc8c010b322ff4409818913c210e40c38a37029e16142a180c523aa1c1c25b84bd0fda2fe441585b10ac6458a409c18913c2061c51b87c780662faa30fc68b0866187a14fc26508720a7a3dcc185031226ac548814f04ba0994539859915551e0e2cb91848d0710e4409882c817f060c0c2814f225a296c237813114fe02f428c86b7031226d427a89ff0baa05e42f485eb15da2b5425b80dd05c602fa237ca5b13fe053c89685d50b0a06240c18179030a269452a8a7f0a3602f435b86830bd217ac5468a7b09de12dc17180df017f344426c84d719fe11bc27c87b90f8e329c8cb8783017e0482341c183030a29541a7851b031226944ff8543070e061c3f2918509e61a0c40c882122aa1fa435285fd0c9e158c4168a930ae62a5c5344a5b829e44b42ea85850a860e1c0c48183030a061c09a813b133e27ec53f80bd0cc614641a18a5b14ca0c743428819104245543f486a50bfa193c2b1882d14c215cc557ca971495296e0c18187030a27ec2f485eb14b6294406f8d109557060c0c28aab025e2c424f4c543070e193c2558189030e15cc0288aad193200c401b89e8955b060c0c28a6d025e2afa54eca8f0a860e1c327818913c2061c51b857316722a5e028803119312a3e2a3838b0c7616f253fc3790d5e184c899482b90562ffa4c2c183030a2612535c22704152856873870b0d8d232e0978a7c9057060c0c28a14901b060c0c28bc115b604c453f48038f821792382c183030e0014003810e8d4715742a946878cea19cc2e486b28cbb08e40594637844e0ab231ac227041d161e1bc838b21e915de2e5849708cd14c606c90d30aa6119c1668a6a89f30ffc1f144f786f21ac2158c63b0ae906de31d857682ef15fc158416b82d6197432c8b1682d72be4578416984720094056414f830606140a78169027604d40c389fb06f205ac2c386b30c42188c0888a5d14a603c4691416b82ee0e0429e81b70d3e05ac29e83810d3e46420dbc1b7030a053c0b4813b0312060c09a899f0d46298421c82650d7a061c4fd817702f2175427c8a6509e6) (ReplayFast.packedGroup 6 0x60c0c489b5029e06142a3838b023a44d412e84e50b362bac219816b02a216f208ec0890306061452a84f5031226d405f89ff05d612f435d8179023a02f428c816315d105ae0448183030a02f40b3851914aa13d405f89ff097a1aec0a7858502f20e0429e86e510461f643f283710d35059e1c0853d0ca61a6c8c24163806610dc09bc7250a6904760448183030a295427a8189136a02fc4ff82eb097a1aec0a7858502f2047409b856302a21a0c579415186f215bc359914b0d6104de0c1818514aa06244da8547071604dc2de8af2826f0e1c0bc838b06f210e429a87250d661ac401785c90d46080a08ec18301120de428a8aef0d661ac430e8621159219d2062c547071616f205fc089029e16142a183870312060c0bc8185030e047409884f5026a26d45068af5018a02fc32887bd15d2158c2388af3226a12ec35e882d0fda202c37282dd0a32077c40640bf818a022408e8131030604d457a8547071602fc89a85730b7902fe2ea811d011204d4098818315ea02fc3f2832909ea053c2c2868b10421fa440c9155030a44b427b80bd230a14640628189136a150c1c3813706ca1a942fe864f0ac615cc23885b115e504de2ea811d011204d4098818315ea02fc3f2832909ea053c2c2868b1046060c0c38a0d031226d44058ae8818b022408e8131030604d457a8187141a06244da84f5029e16140c28ab9006203142ea912d09ee02fc05e87e5230a0ca4345881f0e421fc457685ed15aa036c68840c58112047409a8187030604c45068189136a00c41308af5029e150c1c381850c9a19442aa8471026e0314032806709ca2bac2ce85530fca1834308860f0b9205ac5f181111a5504de0c18189136a0e1c2a1865108e2158c0c38a0d00621c0c3ca816715d104760448189030a05442378137023a058c4ff89a505660874171c437150d08760c48185134a29a40188261043a030a159c189030a26945348031030629541c385430ca202340af8093012a29dc54585550312151c1c58379030e01441278425190612745a3421d831206144d28a6900620e1c2a186510ac61c0c3ca8a8702cf12ec1e64163811206240c18185030e04ec4cf8aaf13f504760448151070e150c23786510ac6053c2c2811d02ce06240c289ff134a2a4c0b18a8682cf0e1c2a1808908de19442b1814f0b0a06240c18185030e04ec4cf89fb14c2295c0b1c439105a12ec01987ed0ef60f320a8c183030a2fec09d8a62826f02242a1838708de193208ec0890a860e1c0c2811d152a11bc3de411d8112150c1c38183030a04ec5318a5b0f7902262a18387031206140448a91135604dc130826514da2aac08e882b0f7a15cc547864e823b053c0448137030a2a440c489ab04ca2aac21787b9130a0974539859b153e13ec219826114da095c53c836b06de060c52f8187140a16141c3817906f212f408e811f01d603b4077816315062a9437281b310460b543e48a7d04fe189c2a9411d811204dc3dc8985030a06244d5825d14e6053c54882651556166c54f84fb06d2161438f919d023a1a220a6c15f02ce1f0c08f4137830606140448a5f030e28140c489ab15220874171808d02be024c53c852905660d9c18b8a7d029a20ac25e8137232a047a09bc14f030a022410e82e3011a060c52f81891356024c53c852915220acc18b8a7d029a20ac18c8a730b322aac05e813702ce05441a085850e3a1c8c8aa87e9095616c42b38aac8567060c0c28089043a0b8c0468a5f031226ac0498a790a5202f435b813702ce057c5488341030e28142a1838702f2147c295882b05661df45d891550e421a9408f85fd096e19342f48aa28a5712f4175919a8a530e2c1bc917b15921ac228fc185011206244d58187232a2812255c18507160de43528601150606cc1274137830a02240c18a5f152204dc456870909550b8e0c280891522060c52f8137115a1c2417184ab8ca613dc05e86610db10b8e0c38185011228140c489ab232a0b8a1f7c55f0aa50dc62e8867685c708740a8818501122a440c18a5f068206244d5814f0a860e1c0bc80c30e0e0b8c1f7882b0c9a0acc5d9912d14fa31d418b837087df06140c480891356054406187071522060c52f8341030e28142a1838702f20de435d82eb1b460dc407580ed01de0c5c5418aa514fa0b54251827f0a610b8e0c28189011226ac0a880c30dfe45543838a910306297c1a08187140a17f4171882b1b4603b4077816315062a94352862501790b8e10e818501122a440c18a5f068205e415983ef06e20c5c53e814d0c1a0b8a1f7c18503061adc63a80bd0cd20b8e30985528567061c0c28089140a0b741718a8314fa185c0a6421d82a206140448a910306297c1a0818913560874294811d232202f4159842f01861bfc1f791550f3910be0c38185140a06248ca89aa87df04740c280891522261418e86b90306297c1a08187140a053c2c28543070e05e43808707233a0dc434282eb0baa193441542b38306061410e8089130a13ec2a28a5f031226ac0a78547011a025455083f9084508764c2821d023b194c1bc8183030a2614044811d152108760c2808915220c7435c81510306297c1a08187140a053c2c28543070e05e43448819104620948aa878905ba0bac1718a83105629f430b80bd0a4e1a9437285fd096e464c3264151830a)) (q (ReplayFast.packedGroup 6 0x28c2373c31306e11b9610686e3847206b2368c00d21fd1a9e0e78b41035a1a961098c0a8d17138c3c6910d07c91a265e382908d0b135402f86d08d071e841ec449d893a19b601483bc8adb06542ed856c8cc7198c2f246698b32310a331c7d50e81198611c8b668c7308a4634463789d20222312c7b51b110f5e02e83d68c3f003c4ab461d8312325a30dc39713d5054617781508af315442bc461780ba2b0230ac18118f1184e0bf8726895f1aec257461183ca12d2306c353199d17a62e88c368b63062c36b459b897620420b5c5c502d516661c991468a9b01542a645738492314a2a2d15d161514d662f8c108a6709146244383801a0e0a050c39301410ac62aa82b0836f15540db453180464592100c5d3170107fe100838503fd14be0038d7a8a5b089c67a452b81ae308a294c5c721d9147e06a8b648a37017c5ae45158b8e2caa27fc01f0fc113ee27f87d8823f035408f44f786ae02f2084c35b021113d6262916289e300a440d44e58abe32a2268c5571b6512f61b186ae8957157c5a34471989a218a237c44513ed10e606c8c3e822b0bfc08a443386ae3492217c50f14990fc62e990d2879b009c5af43718ba62e5a03dc50d00f50dbe28989be86d71334241846686d3089c0d081a7000e003c1068d9b05210d9e0e481cb03c607846814365860e0a9414742eb85f6049a171c43f019d0ace19d829f8a161a7210ec3f91009077e19582ac82d711ec2318167800e0e820b2c307223505462a8835904d20b5407e80d5060e0a4c1c6820e829f0354148414d88da437a09bc48b0755047e2e682d1052104762e385f6818b141434d40c184ee15bc89140bf87e60e7a05ec66d0d6102260c1818506f2047405e8c6f0306061408e80bd0112030409d8135018a02fc28a8a5d023e2b2427b411f86f2188435940c58ca613da05fc089018204d409d8183030a02fc08e80bd067e059452940bf8306061405f8089018204d40c3813b13f60bac25e8189133e1aec0a7858502f2047c09b84e50632031427984f114ca29642cb8a61053e159452b40c5904a16140c18179030a14d434480c514c904de0c281890306267c0bc81370a6a10cc21c8a590b36298209bc183030a053208fc0bf0112030409a8183030e061409d89fb05d606244cf86bb029e05e409b84e5023e053627984f114ca167452c411f830a060c04480c1027605e405f86bb026a06244cf818713f60bac09b84e5023a02f425e814f0b0a0e1c1c58379023e299406287850fd2166453082650d0605443c3856314960c5c35886b314a219a40cc85530aba07f209bc31904ba1e2208fc0bf0112030409a8183030e061409d89fb05d612f40c4899f0d76053c2c28179063a1a243c4882304ca09743728a6109ca10cc2cd8a58823b02fc04480c1026a060c0c38185027627ec17584bd0312267c35d814f0b0a05e433185190686047453284f3063a1a2441188250dca1e24219843904ba2964530859b09c9047606083430112146433180bf026a060c0c38185027627ec1758189133e1aec0a78179023a13c452c85970b3a2984272826506321a9a08ec14f0112030409a813b018a0d0c28c8663017e060c0c3818513f612f435d817915f503160c281890306267c219843914b2165c53040c1817e1aec044814f0b0a06240c18179030a27fc25e82eb0182175489680c5026213d44da84f7017a146408f8033086e058c08e86e506d20974411868b09ca16643f2411f8112060c062813115d104760c18189136a05e45799135087204da062c08913fe06240c289a502ce060c0c2814f018244b427b80bd0112295428d8189134a175405f89ff05d612f435d858502f2031408f8a93023a0da412e8a6f0b361664544861f0fc904760c2817913fe06244d2818314aa146c08f8a93069e0534219811d0f062a2208fc26508720532062c185029e022427984f10fca2a242ce820e81830224062813113fe05ac0a78089018a04c40c28189134a0304549843904ca02fc4ff82eb097a16140ef815f023e29fc39141df831206144d2843904ca030c38387ed105a1594543416b831206144d2816780662a1a060c18501120314098851b017e27fc25e86bb029e16140c1817906f205ac0b38a6903be1e1437287a310460b8c53782b31512165c10e80c10fc90b8e0b581850b0a0e1c1c085990fca1f248cc8a7a856706240c289a500d20fc210ec16b0b0a06142cd859714ea1a243f241df81120314098818503120b8c4d24167829e0224098816b031206144d2851b017e27fc17584bd0d76060c0bc837902ce10cc54485970fca077c060c6530cae03020efc131030a06244d2817913fe146c0b5816708662a242cb87e50b3629d401882610b0a04743448161103e1c8408f416b830a13cc27887e50b2e2a220b3c03104c205360a685350dce030a08ec189030a26942c281790a5a10cc544859b0b2e29d43f28789104a1a22062c089029e06240c18185136a295406280bd02d6059c219843915d62bcc2cd859709ca19cc0328409199903160c1811d157206244da80bf0112053c1bc80c5086610e45758af30d661ac42cb8830818b27fc0c18189136a00c4130818514aa13d417584bd0d7616140bc83810a7a0de439288250fde14d426887d90fca1a6c334815115e603142a985550d6505462b3882c823b) (q (ReplayFast.packedGroup 6 0x230c1c28cc5115645d40a98537010600340954cc5869e06040c58065042e457c8b782db025e24d465fc27b1281230e19383250ea725ec46188aa85cf062c0c6803105ce18540ed831f06321d4c49389410eda09ec15c893499570ddc0ba4c6198c20a4a654c005074132962e284648a770d6413680fc8147021421f80a30a75327601484950256043264bc5a30b3e0cec285869a9907171423d846288cf0f8c23284670a1231f625f87ee82030f140804bed8a022fb263cc2ed05e617ca63ac3a1073e12fc6624c7389ae2a5a30fc67b100501f603e8cd68c3b07c430f41c1838218725fec01d17f92b4e2a88ad298df0e4c36b4725872a1c920a8c1bd02a131b61c9917e8c2b098430a46458aae19123dcc01d0f7127be0c689ee8f7b172c3de49d78022275a5bcc5c516f11dee2ab877a98bf155c3f5449d8ab6127228fc0270a3d315600680c7003201320b1c18102c5314e3fa91449417104c5054ae980ae391a4fbc55d13ed2b6e0098ae88fdb00ac56d41ef8ab207bc3f64c4b8e2a1eb42284c4783f2003c0d24c3f883a218a54ac025152930de2e08caa986703547c44c27a1fa439a611c6791817084c2d34bfd997e31340f28459043e2ff2600c24b22712ffe2208bf897fb15cc07e4bfb8af62fe613b85ba97ef12142264bf58a923f0242fc55910bd2fae2e0863b0be1207e2bf881e97c7135c81a4bc98b0640ba5e3c4851b792f06346859e8d4b42cc87086a496572cac36b4bbd831a2ee60c58fbc976b145486a835905de0b52165c2cb0a292cae2448b2a97670d8c3594b2b8e321ecc5954b998d1a17e25cbc11b01f12e3e7e885831fc92e0602f805b1dd52d5e838858321411f0e26a8b570f852dfe2c18f4c96eb001c1138cec96cf13548044b659f6a160c7ce4b618ab6452a5afc0d51f65206640c819296bb03547c04b4781aa3e8259cc6dd0bea1a92595c13916952c5602d815f1616444a322c6450ae92a5e02d815f152e444a2a4cd570a9239ea588c0d51efd229606a8f12846b234c49e813b025e258c11a88a496171c5c07d4b0180ae3a6a57dc5c115f52bfe02b805b1c9d2bee31d85f695f3035478b40e782360a5c0734af78afe41e257ac225034d2bce26c83d895e317dc15985f295df36fc07e485f977a079c0d2885f03452bb66df803e95d70d5c3594ae98a9208944164adb9896092c29a4ad98bf217c456bc2f9158918de29e863694b3063452c4ad5831a4032569c009051614bc111836694fb036453e4ac981b23e9a563c0d91f2d2b0608d80e6957f16048014ab988360dea352c1d10d492abe02b8e94955b015c7244aa3941a2a8c89c4aab941a44e47768aa384262a8611c8b3e953f1d3c0d74a9d82be234a54bc72d02892a5620e83ba9527122430d4a9187ca2a3c1f0413982721142547c3dd18712a3624983bc951703547ce4a89878a046c0eb803c950f03647a347c380be1f0a53dc0d914f52a1623691049507121c1c9854f0f221ecc4f9845107a61b6253fc3930826014a4dac393218626d253ec0d51f4929ee06a8f70937f26fc0584a6182be298253cc1cd0232013a50ac05703160a6450a4a77842a20a253ac15314e70cbc63e4a6f84ea0b8a2dfc2730b7d29a6236891694cb09bc11b4a6389c60f92530c48b01f5297e3a790b094bb073c52dcc330329296602d86d894230e4c5084a5783a21d0c3a786a583261a945b3471f881a1c7a52acb2914a744945a54a518726456a526c2970329048607b80fb05ba0482525c7930f6a1c0251bc2af01f51d162438745136928c67f4857f1fdd15b60ec856c903320642c94a2b86761a723a2c74508a11d7e14c846d145516c62d8875e9457039c87e8baa945317d45d54727890e0e4c3934383818e00240038382941b0c4c1074a0b890e135488b438387060bae175804c809326140244a058afe42224ffc57f209127de16785ae93e7121c1d6471f890e1c7a4f5c13301d127a606c8fe093c318e418991390a52446a4dfc0af06be05ca4dec0d51eed213e4278ba08897135439287b5089526d624383aa8cc3198489c49ab966e10924d2c30d01f92616026812292af14dc25040838106021c288917492a709cc13c808691970c3414a83590421218e1f2883187c2140c274482f85f21942416c1850312020a415c32b07e1203619a8333101a20aa3eac7d50bc920ae1bf8335066603440414825859e0712410c33312a5207e33d86649037065c2ca88198f961cfa409c2ed07e120461ac803e901f1e4c1d5480d8116110c041480b86a203f2404c351101104d6405880d14a204d456c480d8276232a405ca7b177204c456a480986a630423f8c66b0fe1201e19888c28fe30cc434d47efa25e0dea162c027058a32940e447ed803a07223f4cbb515a603bc51447d98fb22b5c0768a2a8fcb3ba43198ee48fc30bc409347d981e603c450547c986be05ba3e3c26b01a11ef606c87bc8f8713541ec47bd859e0a423dcc1ef009d1e8e17e86508f3b0b340a747958316310c2fa81cf16821a9437e478980be16623c2c0d905211e0e18083708eff13841f1477b805212541de475f8e8606523a0c3ff184a109429c843f18c91cd6280850907c51cce0e887208e4f1c943da89c28e4b017c001472386261b22390c2b7035e2f244e7471f899a445a381c7910f661c061d686ff881a) (ReplayFast.packedGroup 6 0x62c46c8cdd031a3b3466c804700860864083870902c201dc07e82d7057e24d4076888305fe0bdc17d8977124e23bc12f8317063e2504103890484bf062c0c686db22de2ec43ab91510ee2077414e86330575085e0c583230bb2462c8b7407791b20c1c4a0812f14e622aa030c047020e1c2412f8061057e03f44108107008e1c2412f8061057e03f410c81b311de0b3c1668043124e0b840b7830712820c540c588d902f60d0403b916f0eee04bc18288ab0ca60cf43578d2912f901de0af8d1480c3011c0218219020e1c240c5893504c623641a38077060e081c07e890505ae1ce43b9876f0eae1d748a882e7124e0c7c10b829b00c2051c39b42e785ae0d1c0c5818d05ee0be417a888312ee23bc07686bb03b60774173802f0ace216c3e7897480ef097c13188d9126a011c02181070e12062c1f882650012035418c80fd00ee07242a8855f0aba0a3c25382f912da25dc07986031ef50c6649a831912fa148429dc821051d14862e685d10d5d0c6618a88d9068e05ec0c686b70632249c16c8bb10ee2057c15c431992820c6446c4265928224d43848295051a15442e685d10d5e25f413280fd06330cd409788aa857b208407e426583160bdc17c8dbf110625dc013801d0c0238047bd811b1e49098e607821884bf011c10c8107049d090606a816e8453208414640bb8a261a6a023c219031606341b9830d06be0d64124836112822364766897d02be04bc7b688ab13aa17ac6948fc280870864083818b031a010c42d826504ba25d4482804704520d7c12488d91d9a02ec04a8e6912ba08b45ac42298086216c13088ef043209744828207008e01dc4a081070e12062c0c6838d01fa0ce411488ab04820a340d98ecd017639a2120c0d502de066e09788d880ef062c1ba837d05f60bd41778883124e0a3406a816f11b236b406d80df1156258c2869174808f0864021885b04c223bc083804706ea078c12740478086216c12e8905044e0984477819904460864103894104ca25d40838709031a03f429d8d4106be0d8414788d918262d644be85d10a72257434e80951a523b7a021c219020e1c240c6824112ea097c131890511de010c11181990336089449380cf019614e4023812903ea0794441817101fa056c46c8359115624d406d80ed1e25010e10c8207020e1c240c58043036609241f8838d124e0a3414780d50b8e05bc46c8dad00ee011c0f5888301fa036c19c88aa80ef032c06880770a7214fc455848101c2258a021c1070316063402180cb03f6209c03b82fb124e22ac44180db1e3d010e0c5818d1d9a086402181291eda057c3e488d88483041c22280cf04821b242dd42418f9e041c22280cf001a04a410c870903160634183830d040e44fc07e890511b2096c477804705de07ac0fa8883126a03b47b642199236086412c825712ea0c6442d42199236090408387090316063410c885b0a422364049823f0eca1d543b882bd060e0c3407e82d70e7224d417782f111de220c01881da8e730b5c0c682b9057603b42fe888305fe25dc3008aeb12f916b61b785130d6a056a15ec91b031a090410c885b0a422364049823f0376060408391390e12250409788ab0b5a17ac4bd86b9063a1df416b82bd01f916b619c820a857b246c120852111b2063410c885b012608fc4a0812f11561d943b881bb030244e41b985ad126a0af44a085eb12f61ae418e877d05be0b74383c977022a220a2f5c36f0a261b240ad45ad9282246c120821910b6148446c80932272062c0c6835d058e25f47668edf14d604bc2f58d288a43363c10842bd926a063407580d505720af414a82df05ba17f42e38977110613243264241869a0d2c4be884b11b1086648d818d0432090218cc107088a31aa10cd13903761f8c083820d04320344067800d0d6a01e403b82290252253c4558c7112ea06ec3f187090d7a10c42d6858b12f61a640b888d9063226940978940863305f416b82a30efa0c8449342198a7210a42218445129e25d42d685850b1628ac4bd410784a20dfc18c810710b609e4138827511de1484482891b031606340bd834b04821d8c10c915f00c21ad410b8a0d064e0c944bd85eb86de22aa10cc9750d7a24140c587630376457c38388ab064a1df410b821905c20ba403585850b1a249c4bb894f12f617ac3e84707920a062c0ad85110a2625ec47e83270431041e18c891b06fe09440c6810711de09bc13b890512ea32ac46c8093069608fc3b48707135e018403280691156335c4a7410786ee041c0b78cc50632246c128818d11b2024c1a5823f0ed21c1c0618437128d041e0e6831912360dfc128818b031a05b439c8ecd043e241465588d919c2041a39cc3191236024c290ccab11b105b601382cd0385041e46180eb03020634049834b047e0b9c3b481bb11061ce43be816d05b6148449a810712d90c661bb8267063225f450686b08e6f054c455431986ee099c135885b04d223bc13689750d7a05d446c834f120a1cdc0758781110603b430a8935063e0c6465f89268f03099c135885b04d223bc13689750d7a0604482837f04a2230c662878105d204544bb4781831606343c04cc5806a251a39bc527069e216c0c0890506fe09440c5818d1186331449382e10efa1b6c39b87570eba05b40ed80b9042d33161bf890504a2216c1a782e71106)))) (q (q (ReplayFast.packedGroup 6 0x8440de828b0aa50a6e0c588df116a259c49780e11b59099612982638bba175c49542598a0213a2129c93d0cb225aa0eec2a1057e099205dc2530176036400382568177094c05d828d06b2083c10f81dd0ff608fa05dc0bb07e2083c0cf8257a2e613a205dc2a10e1202ea129c7090ba2094c5d68295054202ee1ac80ba84a717443848b751312283410f825305420aa45ea836101f9094e00385d10e120a3c1ac80fd05de0692120c46d1539029610880430e12092c120825304ae02944c4911b04b2174412ac255051d09664c486a101aa036400384ed10aa36dc0d282ef05fa0a3c2e68c3f094e24cc10c40a5814a084212bc25304220904125818b031a095c2e8828f1f7a09562e880d5000e0934125870913122dd488d82550586213a12bc0430422048c126824b177a262442a8db70d6222e447142558a522ed2129c2110496094a120c24b0482094e5de870913120a8488d425185820bdc0864241848e0934125824103ba2ef2120c28d04961fec5de823f802e069210cc4a7031606345fa8f871e6640447fc8147090e229a091c21106be048c1238217014a07740b9421781aa05ca0fac50307c10776384898901fa0a840edc2c10519048e108835f048205bc091814f8e120b340138245052a0a342a88dbf0579048e108835f00c3093c133820e808f0d6c14a40438246084402180610246262402387090496093488d82a105e60bbc4bb820f044e06944938941031a001c33f8bad0b8e148434c897d12f634a42ec9024824701840238043029e048a0ddc53301f9053e18683070e120b0c0a7419b82e602b2091c30d060e018402187090246053e88d8c4901f9048e18981231236053c1a6834b03e9053e02382ef11de048c48d825505e2220c0bf82f312ee1aec16b827b124e0c4c1838043011a063411f8217037625ec3be85ad064222aa091c04705de09ec131806180c22ef205dc03f041d0186021824b0422010c1258023008e0b3415f82c713ee1c240c5830701fa3ddc7f68061021202b413a81c10a6101860c5820112da12247f0404780861c240c58935008e018405d9139020e048c4fb8c110b5e04542a88211041a053c1868c59094e1abc17d896d12fa220c30280f11ef5048e0238bbc820f174c3c240bb808e010c052c18b031a092c7de4061808e24d4021818b031a048c1258d2d1a6201844a083f1067e3ee405d82f5014a23ba05dc12300861c24410911a814b062c0c68043049634c414b82f70546220c7df8f1f08da1d6c882831d0f561854385885b01d202940cd406180861c241838313020e059410382d705460bd448288ef00c2096c3b6877d064e0c944bd80bb1155054e18682108247011c021812305ea1c24108830d18b5048e49a891b068a02340c5818d11de095416d823f0eca1d543b881db0572045409182f702a5048e075802f0316063409181539e3e046c44141158046070a023c93500860234384818b031a011c15282a10552446c48d9139068a045411f87650eaa1dc40a988ef05b6076c0ee82b9057600bc2b180eb0bfa048c325888312ee03b412b41f5843223620a9c0430e120a94150911b0332083208ac25504a623bc0cc8904808f24d4021808d0e120b84023830d020e054c44181f50eca045448d911b040e0bec0d041158e12063411f811504a203f20fac153110624d402381070626249c16c818d0ee20aec2fe81f505fe1ce44bb825791b2180410cc4bd12f907d649a8047020e063449382d90ee20ae4075815311060c34170870901fa087c0d081f10245054e49a8047020e0c3449382d905c2010c0468709031a05fc0a9911b01fa246c128821f047e24140d081bb063e09dc3be86bd12e9054e49a8047020e249c16c8043011a062c03087730ede1d9c8a881151236081c48281a1063e0bf414d829d12ee036c2ec88ab100e25ea08ac385031a08fc12a825904ae23bc4ba885b03ee11142de410786260c341a486b112f90186186818d0e720ae446c80eb02e5011e1708927126a010c384818d051e0a3413285cd000e084442a81a5223609340a982fb05fa1484455888312ee25f406d86011e65010e023806100860a94170404380c224d402380430432041c384818d03ea250428a833f062a0a8407e835f06c223644be817b0d6e045444182dd01da0c6415c41158d6e05ec49a8941067e063408a897705be180415d83198eda1df4097831d0ea5045608a84c901aa193418bc5cd05290c56030893503ea250419f80470a2a010c384818b124e0a3c14682d90ba22dd406a88550d32054c4bd88ab0d7205f48a7821701b61c1a0fac0470432041c384830d040e03f415081a103c60bec44181070e120c3407e80470432081c15081a103ea249c482818d0c1a032c42d81531156019406d8e5280ef001c1484061808e0864083870906b20b9c07e82a105de0184131894080c3041c10c83590e12011c17380fd05e625dc35d82c100c223641a0807685cf0c1c4c442e1860e088c1b2852f05190996384828f15a60a3203bc8d902f608641ac80470086041c38480fd05ae0a8417982ef124e25dc10b897b00ee098e10381a080ef23644a08855025e22ac289815a80c30d640b7404784c6062c0c680611d9a011c083870911b201dc76280d5059a009c132810d060e03f416282f704bf15440a7407780c2) (ReplayFast.packedGroup 6 0xbbc083833907c60fcc069828b0e12342c11381f717a20bf41be815b04820dd441b81dd0012085c05682e3067e0d0c05c84d71ce50d0e26b8eda867f135c70142e39cfa382c05c8ede83bb063402180a503760a8411f82ef020e0ce410884cd07c60fcc14587091a1607dc17e82ff052217345758ad509ae409c6649018837706ec0ee428b8086133419f8043099a063419c83f707c5090605282a106fa090434c869b044e0a2c0f181a084830294150837d0b8e090434e828b15960afc03b42418b8e0a84113836903ee095a052c709014a0904183830d01fa087c299828b0d3a1a6c2e382a904ae07cc1b4428b808613340c6850f0a160f8c1714241814a0a2c12042e3864a0ce2120c9890c6a1a62052c2410e120a2c183830d01490a2e10882a90b8e1c2414582e30526262400380fd043e069a171c28b0e120c1c10380fd04d2095a145c30d06b21452120c043099a1c240c68315043e0894111822701fa0c340a9911b181e09241ac836107e20ce41f283e3225e10945ac82e30f6e0d0c0cf81990482154c14a83b301aa261411581310276226a120c043099a06341f8833907ca0bfc14285cd0af2002c32583b1003e2dcc8b88345068e24dc1458633048240621a3c18d0a9220cc70443459dbe135c5d143438e120a3c146855100120fdc68583bc867f11dc19243398672404c26c8ffc8673135c5b343258ba60c8e06c846485ff010c2668709031a409426b84d9201e401412fc5d301b2119a091c73518f9029607e821f19e6095a021c123014a010c189825f053a3052162c43d18250a7628183dd09d5097e052830d060e1c2412f80fd00860c4c0e081230542041c17781a5002e048a12fc25f014a048c299821f00860c4c183818d04d209b41358257018a168414e8db72046406c80f890d1cf10a76009808284bf3124091425d8a0613aa12bc2a9034107b606c8ab709360b4408f81c59b2645c408841c1906213b2091c18d0316048c7de4163861a1c2417a816518b5048e052830d0e12048c5c38175059a092c08a85af0aa208341c6879c8247058c052830d060e1c24091824b10da071415f81c101fa09d429841c582c6048c436872b087e092c0528313061a0c1c0218709022a09d407e820d19360bd48ae810700ea095a0b1c0a509ee010a091c0a506260c34183830100861c240c581c50472081c12280fd057e09440918b1b005607246df81ed020e2efc27684e915222a3c282840d11fa16947688be71ee9048e052830d060e1c240e2824501fa094415f82070626010c14e816309d213ac06c81070546031409183e10886033c068800d17e1094615f80d5004e0b14128825e82c7029418683070e12071412280fd057e0b5c103831300860a7427484eb020e0bdc15180c522ea048c1f083f306f612a417f886b0d6e062c16d88d1118220ec4668871111a148c12e81630296166a091c425179a10f447e85a502450c7e46988c110762334438888d01ba166a17fc18b1da50a7615f85370a721404281842507c213b42e980d908c6041c25282f921550a2e49b85ff0c0624ea0e2c709051614d40e2428b814a0c34183870901aa0b34013810d02da0bec17f41c585160a74052830d060e1c2425084a50ba60b3c3de855d0c56071417c838d19e50a2e05283130086062c29b853f09d610941f0820d1da60a2c422429d8e12062c16f82e1053a0c7c21f84ab0632062c46a891910b2024c769431f8a6a109214ec2e105be062c272829d06333ddc7f6848b1f990c563848d1285ff316467941bb861a0c1c384853301fa0afc18683070e1214cc07e81e3054206ec2a88291000e06920ddc30d060e1c241b3800503760a0c67a81a5040e078c62d41bb8e120c1c1b38009061a0a4415081ba85c31734167855d0c610b7e06a86ce853b062c46a895b12320264769428b80f226ca129c46d046909064b889730cb224fa114c3f123020dc205dc03f141902960c68043042202ec0528bb88247062c7f440a5842209241228709045203f415f82bd07e2010c09180a50176062c1458295051a15442e685d10a420be46df82c504b2090406282bb005636b416e84a704a6141c14e425387e2062c129428b842209241228709045203f415f82bd07e2010c09180a50176062c00480d50516194c12c80c505be36fc3e682f90aba157c35984a7057636b416e829d04a7094c23685d7126e3f8a16fc2bf057a062c14785510a42072415d82fd05f636b416e8265125e222406f896685bb3b540af8f78857b171c875428b81aa0024003821104920914384822901fa0afc1f880430246029405d818b04821744506828f1b7e0e343e682f705f215742af86b3094e2f54364804f019608ac6d6818b11720af444c88b1114e03cc3008f7a84572324471888d117a21c441d83430d6e0c6c30a42298422010c09180a501760a2c1f887a9045608a406a82410ba214ea120c18b1dae3f947f88f7d04b20904793422b8f5208aa145c82105150b6e76982d982be3dda14ec29d11690af60a38e5b028e057c72242bb98ce2322145c21104920b3c359828b1b8a0ae619d917885170dc41088043059e0b341578123014a02ec0c5828b0526171c1158ed71fca3fcc7be815f0912312c07d422b841e08ac0c582b91fd619ec7f442b9841e0ce419d88b511be0a7609789428517)) (q (ReplayFast.packedGroup 6 0x313440e83ab191e0f1462b8d7c8fb328cc51785ff14691f462098cde8f9b0b440864689839a066434447b7939e1ff435d47b1882636023c2c23916a11e0601b803513211df632d80030f251dde36a86ce8ee7006c02547719a8e13546a4476f872e0e546bc476d87260e546ae43a98a461d0a15dc38107160ea2021c04305751dae02187b084ab010c12a40bb808602ea080c04302011da60218b2a8cd3010c334476780862a4a3b2c04316611d8e0218b148ebb010c54147578086456a3aac04321991d4e0218a7e8e73010c508473780862942393c04313691c960218c6e8d0b010c342444b8086112a389c0430e491c360218726829b010c0a64177808605da36cc0430db1185e02186168e13010c86f470780862cf230dc0430c351b6e0218b188daf010c56646cb80861b2a363c0430d8d1b3e02190d68d7f010c88946bd8086310a35dc04321c51a860218d9c8c97010c85d454f8086153a31ac043224d000e021800280a7010c029461580862cca302c04313f1180e0218be48bd706240c190b88b5b010c54b459b862632822a4c1d903ae34ba04fc043013d14ee2a38557084914c60218c72813b06240c1809c8a5f08a4294c55b2255148e02186d6813b45ac04e89d3013226da04ec18903060272290c41f015d13ee26683010111139605680b3004a107a264c029197512f62e68290897309bc10144a78b8e2ea223cc2fb0ed5119e2638124889f1424240433f83c60a8419f81a4837315440dc829087970f6436a870c85170aa408e41f1802e07c41458050808f174c06c8355008d0d9e1a2812686cb0b3c41587bc86bb1574412435b8d321a7c26f850b06490d362e980d9069a1ef427a82a912de10e21a6c64f158a1314231434b839209a40e543498d3220fc131869c868f0bdc08343458986131c2314343898e1f82170c5cd21560b84260882e867f001400389df03910ce613a80d2864f12fc285837a863f0cdc34d43158042044a184c01b0219030e25c80350ad60f2c06142ff86122eb2171c2e317c640a2171c4d509b240fa16ec35105a90b6e112820885af087c0f881a285771ec454f429b8b8e0aa4630428b84e2068a132c33502b5098e23c8ca481cf0bc4073425f83ae0f1435f425b85da202a12ac3970dad094e0028bd2846b11b438990e684370bb4506881122710866896850109cd06362368bab1052439c07485e504b60c9c10d915909f5062e2e3829282c7155c2a940e78986470205dc0d90ba62b3488982af0e1e039c14840778fb21fa2021c709008601dc2e88313043202ec3cd9139223608d40b1818b054209545d6416384321c2405d80772272446c50685d10086133418986750cee0f8c68f850f0b3a14a434f40bb843201dc02184cd0626174433b870902c602ec147835d041e359410840bb80ee44e40b180770086133418985d10cee1c241b080ba82c7058c03b8375070a43120c5c18b031a3edc26a8fb8846b01dc18988130dcd058e10c80770ba2010c26683130cee1c240b18249048a03f415f8295051e00248bd8dbe843301dc2e88043099a0c4c15c867482c744e403b407fa2a6136426b8fd080ef01fc03b8043031604d67f784d91fad01fe09a8043099a0f8c89782410432154403f824b0f363204106823510da05cc16681630f3908d6384807904e2457407e822b857e326a10cc13500fe085e227879a80ff04d402184cd07ca44bc03f80a483770a242a9414fa2fa1092052c4ab084901fe09a8241008613341f180770e12048c03f83250012035410b814f014a0844107879b0f6e10bc57686b1053606ec26084a30b9a0b3c14741bb831617ec0dd8fe51fe2094c79341bb8bf6062c15d826505b9053e2ae855f094d029602184cd026a090403f8009050e0c1c10b80d5000e1c24091912f07c601dc0e585af0392091410380fd05ae0bec0f580d10106335c18f818b05b501fe09a8241008613341f18709014a08642a885cd00fe0a240a785350396009c253414f8086133409a82410432154403f82890b5e05d418385cd0d5e1c241f180a500ee062c12280fd04a2128c26081bb09ae3dc47f1814f1d9d06ee0c58ff31efa3b5c0a7c15f037501fe09a8241008613341f282190b9a1abc2e385510e120f8c0528123225e01dc0c58211041e1e6c122814f0f6e10bc0ba8425094600ac26084c3001601fc0678aed051a1fec115829b05ba098c11a4241861a317210cc709008613341f180a5026a097c12082f905da0bdc14a82190d62058c8558175217a128a120c13504be09043848043099a0f8c05280fd048a14d41088c5b04f605b410c84a084bf09043848043099a0f8c05282910f3a0afc16784a701fa091429a4241860e20841494219898613043848043099a0f8c052813505220a54410830d0d6242ac0b1817503ba129c29a855f0056091457741638496058c08a41dd804e04320ddc8c511b6180447140a58ba6029209ac07700861334384818b031a3f0c26c84d71f6e097c7dc40a5864a150463e4077814a0a8412081350b8e17cc17e82f300ee2e9a09ac315014a06ec14582ff04820a841be837500861334384818d044a056c11f82fd05de041c19c83e307e6342c0ee8207051e0a342a885cd001203541de8d1f0432085c49b81350bb224e20eec0a50542334c1128385008613340c681bb047e) (q (ReplayFast.packedGroup 6 0x60c0c285470716061c2f581fb04061f5c0df80330d9a229c11e90b70f16051c45a860b194608e460a87f3179a14ec21046cd813a06fc019838b0a3e0e1c01785eb03f606240c287d7030e21bc366823d216e1b923c5cca701723342372c187030a060c4fd886f116a1b1c049870b19a20394371c46916e51b360df838b0a3e0e1c01785eb03f606240c287d7030632d402b80b90a46338c3a780210dc602b20dfc38b0a3e0e1c01785eb03f606240c287d70dca20e40df8cb500ae1b1c378806f07ce30520dfc38b0a3e0e1c01785eb03f614f411e86cd070e00bc28f838b0bd606fc0fd46e58716147c1c3802f0bd607ec0c481850fae229c37281bf8c1602241898189030a0e2c28f8387005e07ec3eb823d216e080c04e85470a7610840df88b1074e16643da8dbd19e2104c6c3453b811203542a18183030e42b41f290bd051214ea372c23d0a3e14f4366c60b09d2161e18985868c1706240c287d7047a42dc1c9889b0ba6035434486e48bd706440c485eb108232c4291874f1a7614f40c48183135a06144d0812f13920c4c09889cd09d2061c0d782af0222114c5b945eb813a06240c18185030e00cc4fe8a07025a17ac3eb88a7025a22d411e80931946051c66845eb9a6622d411e86cc832332c404e81cf0716147c1c3802f031e07ec0c485eb006621040c845eb830e21d40c8c523032108f606a8183030e23120dfc53d19ce139c6bc8cb9082602e4458419181aa150c0c181870e861d3c0d781ad055e08e4106821303220a5c08f81072179027606a851f0306061c04e85eb09e200a40878483037e08f485b8ce719be27bc3da88711b7a133467884118626022211ec23d0bd506fe04e808d216e061c0c180d50bd600a4087848309e206fc6808871099a135c04483131a2106fe04e808d216e060c0c380d50bd600a408682af021e120c278851f070e0e041c58379037e1e64659825510e21d3c85884d7047244e466641bf837e06240c280b9028e269a04ec1bf013a035428f8189030a1f5c2088d451a66073c305878b002a002c0108ce300b61ff40c481850fae34cc06a800b105a042c1098107052e26c43b687548ffb02340df8189030a1f5c04e8d330a3e35140e7838b070e00bc0fd8705040202145e6885b10b11e2e28f8d4501aa150c0c181871ac2127c85e810f055e00840d78ce30e9e1e1602d82548c1703540c1818705a207b43e685cd02220a546b0802109060c4c6718d7500b6166a208c0d5005243a20dfc09d082200540df4411882217ae04e8d6a882303540c48183030e13c4014810f090608f485b89d70821166e26b88708963313c6594411992621c426684d70b36022211ec183030e0354014810d021e13c42f583af215206ec405423b81aa469a0dfc0d5001604a40148c8a813b06fc0c18187013a0abc08884830ff906fe0c1818701aa0274157810d004222e42a190bd000a0c2463d851f19be044424183ab0f16438408382970312061445e87d7105a223466d409d8a3e354404e839301aa060c0c381bf09061c14088810f004208ec65886cb216642c40d78239039a073c66d81a504f6084211dc1bf013a22e430587930cb6341c208851d030e060c0c4817906f21ce43a790b1035e08e411d823d0132025c0ea9139100e263c357814b029212c44e286b70f0d182e02d8598837f02740df81cf07561e4c3c28393031206143fe8cdb0fae42dc8a3409d8c1622e41d28811013a035428f8183030e230463d8c87118b008485f87849183035428f8183030e006c08784830ee600346a888bd8f0a42dc407481181aa150c0c18187093e2044649409d81aa060c0c387fd09061c14100810f003631fc28f8c8700b60e941c9809d18ee148c0a3874f18da42c404b8239100d027628f808d031206141c58379010a2f3404e47fd87561cdc3c9478581aa060c0c380210f0a0abc086460b9172182c2428db48c17061c0c180d50a860e9445c8449093e043c01090bd055e147c1d5878f0f2643e43fe86dd117a174418991390c1608e48588d569173060c0f680d511721e4c3e6802111821cdc67348c3839e0652460c183030e0b44088848301aa173414a831311721e3c87c87930f9a008445e488d8426223245ecdbd0e6e33c245cc18305a2061c5c98110916b0e4c44d81ac916306240c18185135226e409889ec914f33f40a38cb48a93229c2a48d4a91572c7c4e38033143114ee29d85528e971d2c6a248a7839e075c69b489b8a461d3a44cc2550e9d22360e7819090e30e5c43848898a46297a3c2c0210312060c55a8785015d220e860863490e32094228486ba202350c367485b8312060c4e5809515751f463e88d4690b306240c389e5147200c45a147738312061c3b9408f811e06240c289d11536278c0328b76901f0e4c407484f8906185a425c3f9073d211623d8b9c8e9732641e28d4a8137026c3a581ac90770c0440f4837839e16c2419c57f0db120c61c381890716061c00d8bd8813b093c04e482b98621b2a412c0030f69204e0c481870095204600d810e901f000c407480b8a7a139c044468380061a0a3e6c183030e1f32403c189030606144d18099133d1fee0c181870ff628b450780f314751fee3fd8bc301de2b723fdc0f101da2bf23bbc487091636521edc77707b502ee63d80bb19a11fa624586148fc7) (ReplayFast.packedGroup 6 0x353a0dfccb1099a12c2047c53d09d6180c2e685530ab6036415d82530472151c1c590ad0b7a32c4266838707020e7c1cd8c1508f61a6c15681bf21e20dc415791830602023c3a590b10e9e12c6397814284a70e2c1bc824f047217342a9855b030a06244d88cb101b20e1c0c18381114e0e4c291874f096242c41578291052a081c129800b015e005c1ee82ad0d1311ec1cd4253870e0e040028253074211ec15642bb8aa6156c04e8547041a1d1c016842500160f8400b82ba8c07061c0c489d7002214f427580d9218e06144d88cb10b9a0e1c1c0854707160de41278425041a29c41f08213046e0f9c0288d6b0726148c3a786891966180c67d47698ede14c402f8ce48e8f06240c180b3015a0f74398c005073d1c160038c1c89cb06240c1854709c902f61bc8295017a18b2372c557013a150c1c3838b0c9a128c2bd8c5f095607ea366c70f01c51ade67188a702791a0e0f68487031206141ee8871154a018c4fa467f8afe153a09ec1ed0d7e1cb409e465d8312061404244fb890e185209ec15f027a13ec290460b99ca136467845eb89a61a0a298c1ed0a6235e42c38d988a6307b42d6853109aa361a2c3c4d90b5914ee24488708a4f42c4697452182be45dc367451f8b0629221edc40d07b513c6243887089cf14f437044c9a20a11a41cd43c3800a20b21e0c14710710c2651980ef17b509f6087838b06f244e4398910a847b089c0d141918b0e043e0c48183021e00641c5819110da0e1c0c38b0f215d07b604e8d228323442c08780190312060c436809d070e0de42a8855510260b540038190837f0e1c1c08156821f043c0df81d38aae442a0dfc189030621b46a88189030621b464c810f004a42a405681bf03a642a4012853d0626022427380d921d107562918a5683a7152411c81d51afa074c65e41d583aa2a8c65741d583aa2a8c69a41d58472074e0d6874f072a016429141bf8a8e0e2c1c382030312061429e87d70296102c60a414b844e06c2087c09d1a46052c2e48a451932043c0df814b072606240c1886d070e0e2c101874b03a6075465886ca83ab06240c190b3188206b4206865c83a70e1c1c582030b9202742a18189030a151c29e8035006e15243eb8b73182a005c11f81a32296089c20581d30942114c310884483a706240c18187131e266424380f31b16264c13e8944837f052c2e48c990312060c4368387070214f41c581bf0406074c3fd8313141a07540f685490cfe089c86a869f0ce2188c89541ed8306061c50f41d58312061c4f38a3b00622d120e9c09d0a8612840bc8627221506fe59a814b821e06240c1886d029606240c1886d070e0de404e82d50ba20c4c14a8cb1001202bc2068614833f17440c8c3130529052e1c38379013a0b540a5817986260fc20a5c09d1a4e1ddc68e410f821e3262096c3970ed1043e04e8d1b0312060c4368d45062644e404482391962043c2718d61072e148c3a781ad1652075c6b88b351ac5043e0448cb10a7a139c3b683f1055e2222085c1890306151c29041058b022d5a04ec09d01aa060c29e8187020a0b440f687cd0b9a13240888309052a324c0108c8b09060c4c63d84e91942135c88b840d0826052a082c10f0216041428f80d522720e2c1bc800b0042093a082c105013a043c085812d0626275415780d5175a0a5c50691390426067c11c8747190904b618980d5175a147c1c3838100361dcc418800f141a44e415690f3176d043e08780110ee5043e1cb8393013a322c2788c928217027406a8183030e042c3828111021e1dcc1578021194231ec0bc812d18fd05e63828773013a061c0c180d5021e008463d80291916327c0c482011022135c88f8485161a02544fa412d813a1dcc02d81050a7a133427585230e9e42c411c821106023ae44358c76821702742a18189030a120c09680050052008400d810b1916127c63d8ca1020e0fc402d8297060231fc0bc8c770fae20b464282130ea905e663d805b10d6185426684d9081a052e1f28c8e825b060c0c380d5021a0abc0964149a1c22eaa097c0570a4504b6082809d0312061c64c877300a200340e68cc3035e015c44d41058a3e354204ec09d0a3e06240c181850a7a061c082812d006a00dc4c6898f026204bc627899b132a0524659412d813a0e2c28f8387005e04b40fd8191020a34bc0c48cf9189e32cc0a5803301b6210465885b0829702740c881890306061429e8187140e04c40978a23143a052618989b109d504b628f8105005e02740c481850fae32cc67c8c4f00ae06440bc8d4507261b1c378870b182a2dcc1f3846900de00cc0724105805e027406a8183030e05242788029021a0abc0a58179032204140198a0710ea04b44154191831206140c389a1006627f20bcc183030e0354014810d09e2147c1c3853d071605e2082c14909e2052c0c1818701aa00a408682af005e147c1c381890a7a0e2c08289ad02f3080c2ab910b09d206ec0444105831214f40968131025e06bc3a78523109a041442e414b813a06240c181850a7a061c01a8037131a263c098812f133604144ca4149813a06240c181850a7a061c0c881bf006a075401b81d3131a263c098812f1336265418984e903da2bac4ce8527069e052469987d7114d052635b809d02f20f0c1e08d07029605243c341bf805e027428f83870312)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x60c4368771070e0b540f68777030e04cc098827d15be284c4dd8033056e327a06dc379014214f403984eb0112023c2a1809d01e612940f683870312060c0c2818714822c3455280ed17ae0b5413d886d1776036c6684073811e06140c489b100e6332c0878d0d028e015c0798d710726080c3678d430a860274252838703060de443682d504020fc426683010285043e0478185031226c40398ccb01e635c40508dc30a860274252853d09d2365427383e509ae1a0a039c185031226c4039810f011e150c04e80f3094a07b40c18185030e229c437888f01de22a2087c0f3030a06244d88073196a015c291810f014235d409088331ad10486050808f0a86027407984a50a7a0fe48a68b7909d1043e3a180f3014201cc6ba83810a7a1a6c6b7867f1ad20fe42d382131a1234cc4148cfc80e707b42458cb10c2a10341c98523030a06244d880a107ca0f8453884cd07ce043c050853d07021a7436786f30a46023c2a1809d01e612940c281211a2236c40a38073154e16242a74121814214f41c0869d0a46048433f8d0482430de404780a10d5e150c04e80f3094a06140a3886b15521964553410f999a19fc66040bb8006292a050c10f030a062405089b10322023c2a1809d01e612940f681830176057c09b8121027a229c447413d811e150c04e80f3094a02840c281891362064405d8137035604860f6815f079e194c0c1818707261cdc245813d0d961ed430a880f0ec6284c38a840d056a298c1f284cd0b5a04840a380dd089a094a090c31b030606244dd8187142600cc25d81ed02421c743ba8304826f06140c480a11362064404780f31ae20e4c10140bb83da06140c480a11362064404780f319c633bc1c9848b000618542068a631496339a050c0f30eda02ec00a865d07ce102408780a119ca33ac02f85810db10286079876d011e1d5c3d080a11b0a35c46d784130b024622050c0f30eda016c36587150eae1e843c985470842023c2a1809d094a02846ae8d690b021a141ec8d61099a0802050c1ed0312060c0c38a61091604dc05082b71b56185c51e87d10066323c00e804a81770274141819101e61db4047838706f2043c10180bb05aa05e2101cccb19de34340a3813c8177043c0c880f30eda0a0c0f683090d9643041c38543011e080c23d864d08d2122c1c58c4d0fc602ea1c5c283040611ec1c3838107850c260c880f30eda043c0d542838322080c23480f30eda023c0f682831ae235846ae848908950a0e04781ed0eee03cc3b686cb0d7e430487c8283089a20740878ce6850711346bc42038406104213ec1ed0eee203a101c0f3011e150c04e84a50a7a06fe0b3916c83571adc079c1ab0aa603cc2a1853d0b8e174c2408b72835706fc0c3818913ae023c04e8543070e151c1c583790abe155c16a82030b7a09f41f884a3035509f60798017070e061c0c489d70abe0e2c2ab8203034a0a042a385bd06f2023c04e82d5037e002c1da81ab861206aa0dfc2af01e606fc2af8c1104fa081c4ed82830aa509f61f8910b0c6d06fe04784e48377174c0b140f3830e06244eb808f013a150c1c3838b06f206fc25181bb05aa07ec258852701e607b20ddc09d0a86023c0df84a3030e06244eb83870716157c0158b4d040a072413e81bb0c6d12c604e85430946061c0c489d7070e0e2c1bc82d503f612c4293c5270aae2cbc372857b000a00242e383a10bda0a42293c549192a32140e88c86896307b40c181870c5103ce25880f301e2450a258c1ed0306061c51080ed15790c262a183870c9e0c245ed8b2d0ace367a184c543070e193c1bc86b303060c245738ae50bfe36d2184c543070e193c0f6818701de0c243ec8a1b0ace36920d5c1ed0306061c25881ab148513960f68d51056e36d2258c1ed0306061c52180f301e2285a0dfc1bf01b2174c0478543070e0e0429e81630c9e12c41568c8308f6154c23285f1075e13ac538883e8963174c047809d070e0de408383ef05a906fe208808f070e0e040df89d907870ab437341bf8a860e1c2e981630c9e02741c083790abe14bc16a866b020e43941564191821e42da047c08f1ab20642047d12b011e18dc2ad81be8577220c4f941bf8a7a13a40c48185037e017c02b8253078626c415d8cb487870c043b484e5021632dc10383c2857707b42438189030a26c41f28ccd081a135c88b4253870e06240c2838107160de46bc89b10f3106fe6b583930d7e43e46c881ed090e36f46dd408f8b9a0e1c0c481850702151c06c808f064a0804234847b0906125c05e912b0aaa189c1488297055a1f5c00b81bf218e109485b8d6b07ca0e4c30a86bf0f621c3c65190e719a106fe00b8189030a1f5c0f683870a8e14f41c581870406068c11e8c1504260f9c20583e5081a06fc1c988a7191633f408d886e837f06fc6668cc702ee33020dfc0570d7e185438788a701d233f205ec55d2255023e2e686a30a7a13ac0c28189136232c406c85cd0a860e1c0c1838b06f2180c85685530406156c15d8239049e094c04783e707ba0fe40578005074211a423d84530ca202f415781bf0426081c1b88297096242c43a786f70e2201cc0748ca6896307b41c3818507020e2c1bc818719f6321c3a5811b140106fe0c2818913620e1c1c0838b06f2083c0d18301037e1d0c3a790b10a4e32cc67d8d5514ee) (ReplayFast.packedGroup 6 0x6223f3d0b30e2a03e401b81ae8bd70e5c2bf83eb00b217aa21ac26b19d10f2621a856913821f9c1e443d587aa0f6a464cac30b4d1f8622287e08927124c0c443d5817e0f52462c443073d21161a9803e8c5f09bc317468d908a28342e1868d0be20be4462427384e616f2462c333044203f4188867104220d8401f48318a0606223b2c3970ec920967c98fa108263b2a270c4e1082e06221dbc55b092e0eda373cb55102113de5b984c7009509ee60a83f307ee09ea27ac0d905a2043c24d84f709e918c63de82cf0aba209227ac1070ba6080421c88310c62155427a421b894a14dc275417982f2086c37348c185460a9c07e48bd8012001c21083bc8d871d6c61181838d8620a20a7ca950306061c8a68a71027a14040a748b980a20bdc5e740db80be036a118c6c904621ad2458c0bf06f60e8a453c4c50741226e00c80c703351f8e15787e2911b042c1cf41c78056157c0e346458aae15d43228641098a189a347c68d0d1e102a080c3930201222610786730a1e289a441c3930db120fe78a883f1e3921b60ba811089e710dc279483f890a3c6229ec83f0a7a381241fc1cf03a238c2335d0991ebe11b484043358cd620fa03ec33500f921ae00b839090bf035c01385d3059a209414844a18a7e12823fbc299159e074451487f690bb016429641ed802a07b242dc41b004a0ee242cc3f3031121368848648908b170c5cc4833898a13d460c829090630fc427b862c905b0e5c35042bb872e0aea415c107104b20241f8481388f63292408c3930a9d061e20b81869017129c60c828a8c5718ac1abc3570d6120261a581cb1b7e182a3fdc32b0056157c404834b0ff5201e232880188ee0622372c6e5159d1d6e23682990eb51ff602b886a810f0fdc1f9855b151a0622042c0851642021a3fdcdbf01f914d62e2866b0a691fce2a885f685630e84158844106f51fbe1de84db87762cdc210432389460ef20c0c47b0b8a0c8a0bfc6f100dd05f62c184da8207008487440a7887e029a068c17f02fa06040bd80d1131a040c4cf47e3852e265a07dc9cf01f61c6c40047e18886168a039c0d900e5144e02a8512867f0afc19f41f5854200fa055cc0f09d213b405581f48f1717443c547d9800a156c24b83bc8faf131c1d0425b8656096a3e8c43b03111f36134838506ee0ad2290c3970d9513460088c5f1676201426884bf0a1214823dfc351034e0694177827c8f732094226436789aa441402f8397104903fe0088b3b01fe2fc21a3c367098e1f841a347b1881220123ccc57f0d76205c40f478b8626149e149852705291b8e4ed82970dc62b023c3c00710951dde2e5846508c613742478188814f029c3e34775802a212a293c2ed0422149c10747738b06136436d477181aa0b24186828c8d5f1abc0d6476f8abe307a3b6c27501951da661c84ab08760c223a5cc0f022d1d1e55a85430169195610a881a8bc3178432a86068e3b281484745e38bc61b963e086a08d731adc7d0849920651ade24b849b1f111abe04b803a8d47080409183248d170a340c8820e8d0b0b346084683872a0fac0bb436386c605ca32ec2ef01f9029629f84c10149196613580ce8caf00a45a4877b082e0dec0c483f707350ae615c86988ca317145b4463780be015c72a462988ee0e6a313c3a10aea437400282fd163a2cba30ec33101f901ce03984a68c1b0cb4292c31101f90db6194836c874f0e9c20a45198a4a1efa085c443021513ce35c84f30a32195c67b460b86560d4c07e46038ab246ba258c0170056157c0e38c1f047e068c1ac84b08bbf11cc0c445898726220c5e24549856e122c07c454788f632a22a1c43f067114f680b81d91f7914d622985f88a6310f40c4452f88120e8a296c3950db1149e1ac803e8a432cdc0c44513828e148205dc4c70175139e1c6800a867b144c19e917483db0e7c20181ec89cb12fc24f44db89a61c1a14dc05b0db101ce039829a896301cc576442180e631d2193c073064d048e0398122882301cc3f7421b80e6086a1edc07317d9096e039825a829f01cc0a743c380e62b4a1c8c07310bd0e360398b74871701cc55c438780e61a2a1c0c07313c10546039815086f701cc8ab416580e60592117c073045d0de6039861c868701cc6a0423380e608ca18dc0730a590c5e039911a861301cc6b642f180e632b215ac07318b50a0e0398cf284fb01cc62c427b80e6342a129c07319e908c6039860c840701cc68941ef80e614d2020c073008100fe039803e83db01cc26d41ab80e60e420c8c07307190626039837a81fb01cc07e418787e60f820c2c073004a0ee45f683e483070fe4398413d87f20e6a09bc41d14e104865a58c07165103fe0f787b901fe0d0a087c2d1062d042e03c915c81e708c413b81a281db033c4d98ae281b7135436d40bb85e204aa050c393017502762099188811f155c1db83dd073d02261ca83da80e707b404e85430a7a023c07984a5014201cc2758201011235c46ae82e31ac2017c29d40898a7a028403984eb011e150c04e80f3094a022410081ed0eee0c043b6853101b601cc079876d0a7a0284275808f0a860274252837901120804180853103da1ddc1c38189030606140c3860b10da0b5407685df150103b603980f30eda14f405084eb011e150c04e84a506f2022410083010a62182c08580190312)) (q (ReplayFast.packedGroup 6 0x12fc19a8c090be21a3c1cd43358262302419a83af13b10cd625f84c10b86019c5b985f107360f9419a8211128e083a1dac9bf01a6300c1bb8bde826304c419c806a86db155c4ec433987ee2162098c131100a170c4ec816307de156c1d783b518560e6c60a839f000e0fb2098c3e109c20f8a065c3e101830f8c20b88ee80cf0ce40338401080a0622033c067073501ee319811b110d019e033839e80d70e541cb906080cf11a41b680c1100a127c19c8585072a00140038015002e2d241dd8c390aa2156c0ff83ed093211dc229847b227a0624324807b00ce04c41e4806b04720984065884110a215ac43240cb8fc209c406580b5170e08421e4c39310722244437889f088a12ec1e488ae80d70e54130844700d6051c7954447828e3c82130c1471e9101ae0e88b3f00d623b2098ce551cda3a447388e990fee3a5a033c33901822d241dd855b0c92062424c8c3903fe02dc22385b5137e05c427e839501863a5403389510262233a03dc07b1191030e1c98891113e22cc447889504c2024c06144fd849e0d641a983f087db07fc1ca83971d1e3f4482e8ffd03a223b4475883311e61594478846f108217540348aa101610db6060839f0e760e6c43e843d0b2e10fc2148539075e16141ca88a110a620e427e83ed0f4a208c1b64885823620d21b6c33906da221424048a181821cec1cd887d08360ebc402849f0baa221622a855280cb2214032806711fd22164508069112517561ca83971d1e386405c8eea86db17542c2836d0bce21a243ec0c1073611a460a873b093e0ce41ca839706f6062419384771d1e3f447a390630532309c6058828893f04f40c383db229903061ca8393072e21f481483f906720f8413d849f0eea3ce453a8e81028e173419c887d093e0e4c1cb8fc7072a40a41fc8553148a157481b8ff503a2224406081ff21e200442d28327074521f643e859c910318a40c4487d87f20e6c229812290f70e4c81745a5880220122cec393072a40ba2cbc07b1586169219cc585072a0e5c1c9853f0952130425f84c307421cec5b9839b00220fe44d78e7f1c1a3cdc8148491091e3e24819811b110221f443d85c50be2165c2ce8ac3110a21dc43783c900ca21d419c883490f7221c1ca8393072e40a481886330bae176c815888b10f6165c19b857d12860ab24d7c397097e0e6c1fc8395091a41824d6cd730a061b7a4d3c029083a0fcc4d383b893532c1430d46c589120a6423686c516a5269e24a8188934b089c4ed452d8b0214b2195c29506560a424d1c83107c90ff61fe83f5031126860eb87208d231be43da41e183c2078c07e444f8b861a442f943798742113c1cf41fd85de366c134835906f207f24cfc11f021e0a8418680fc8f5f1ebc48bcb05122d267606a878a933703641c34999890a20724cac5811d29264e0828af716ad24ae2ee85db148d00fe123824d007e24aa4c8ce711cc2392474c8729856e1ca24c7c37306ee0c3411b820a931b09144c2c30701f925f614b82af020d25ee2c186bc84530a4c14a822905da0dcc156497789ba177c21c438f871e2b424bac307008a03f2482c39512091df602e84130ef90d6e0af8c2085ff03641ad833705fd25ce242897190221ecc6de496f890a11b43dc496d88261b4a4b5c4851495259e2c1909c8cfb0abc33e819492c71d0c3a786a687530ea45a0495d802a100c1ce480990120a424adc4c3106118761a9861c929f008405a407980f22e924a3c33b0b3a3c424a1c2ef05ea041a4a0c2970532047481e475b86ee1d6a49fc62f052124f66c189e9127a001c1d084691f9a24fc7f385551fd924fe2428e6f00ae1ee249ec8d11fcd1f0e24683bc88970e5c22541838b0213540c1475b84ea066a2ecc75b0bb22dec2ee8b828bb3176c2ec8b7c8eb72dc45b785d716d9060e0c1875b0b221f0a49dc46d06cd24e602f8ed8926f160c36c4935975628fc5a949338afe42720eac05f072a0752494c67b09ae1d6a492c2fb1b811a4e5068313051e0afc1678ba101fa1a4c513492387ee1dfa19ec929124a248c43d858b01ba24c419e8896925f219c1dd429b872e0a6a495c60b041d249e02f852c92371354542413385322eac3a187110f6611b454280e90266095236bc39500be1b5a44dc24901f90d5600480c711360d54056491987ce1f0a486c39500be148a482c05d0a4523f62bd8bff0ae922ae3958b870f351e065fd8574806322ac3c089d300622892477c4dd0311238e2f985f9098a3062404c8090529045e0148c9d022d09ae21d84208107099c135808281f303e489290b08c73084431c83168fd70a4c3df84bc89b700ac2af801109b61faa3a3c0210e8d1df61c9877c84330864346453d831e14f2313c05f0ee50d1e2e983468b0f155c31343a78a3a0e9a0c2c41d030910de1ca858685c30b3c17040c3886e030a469c8d313b513de00884f6830711b40c148df80be2bca1a6c33f069918be17a862e8ca311ec32844e78636139a079c01701e504161e7810485af003c16b433586620cd23e8c5030fa11fc628287f0821f035408748db8e86314a334c3930cd1236631d85c10be20cdc57d48d59876071a469c017074617bc2d3411381aa009c16681128f730e5c3dc48d18012001c462c5570fdd0ac6158839e8fcf002400380b5015e231460143aba1821f9c1d548cd8982) (q (ReplayFast.packedGroup 6 0x37406f88b704ca24c223cc06b01ae030c275881288ab0e4c1ca806b0932030c81a80d700fa019c2b4818908aa005c23c90310b8a137e2a0839a88f30e541c9902d039a39fc7e290db0e7e1f2c10a854b0cf616541f3839a88ab0084887426b84d6004427e426b80fa07b4064806b10022cea064c0110032032402541ed80d6130c17d81ed0b0a04aa0f6c2fb098604ac035847909360e541c981ed1cfe137c59d41ed893211e203ec06b00fa123424c85dd100211e40f689d7088620120f6c07d00d6177424c847900ce030c23d84770d2e115413581ed072a1db42ed85fd0ca2195433786210236058c6a985d9110e18cc83e867b20e519be4458033129919560b1850b872a030c71280671c3a19ec7118d530a16386a328c39510d220d4310811b1c4a19ec70e46219f3619ec7d145db872a3bc47108e970bb602e441a45fd872a3d2c7a98e551bda3aec2ebc67b0bad17a62e28ad90a1e141432845dd80fa0e841cd80050bba241c5a445dd80fa2cec1cd8b7303fe241c61c45db9f3e388408d8f4e8bb341bc833867b20d50dbe1ca888b130e21a44a689830066159470d407d8bb22cec2ec8395072607b473f8ee100ce40b4061903500d638343b680b910ae0dbc434867b206217142fc85f11e6e280c41a83a10736037403e883886df215c0618067072a0e4c1b788391e6e038406e8849106a0bd45f745d9872a0e4c0f68e7f1dc2019c81680c3206a09ac035847b08ee40c434b867b09be38343b685d7817221a226fc011072a0e4c033902d018640d4035847b206219ec79b854b0ace0e7c0fc83e71f8a085419ec299103509ae03580c300ce0e541c984970936123c35b9035205a3b8419e847b08ee119c81881890d2e004433d839f04d6110c4af8869012a025c26f88e0867b2cec19e45d5828e22da19ec395072607b403584971cfe3b8435b849b1c1a1db405c833d1e6d137e3e4892088cf0e4c1ca8e0d205a40d4818867b08ee119c34b84df1e6d16d600a8b908b0b15a420188048ad30e1c0c4456787260e54815903300ce40b406190351aa640c433d86330572261a285c633130d13f629f842089c31a5c8188f370cf6137e08d888a870f11dc203433d88f22212176c5390a7e120409d40c3872e0e541c380c320c10986130897f129615a4479426184c223ac2b288f084c315ac2b389488187048c24b85cf0186137c130850f0a162da2130c67515d619ba09dc3a10736001427e413185f22c72061c123091a062424b85cf070e04c40338457018635dc57585e88187019c09885cf0246125c22b84e10ce2058c1858123091a1264241806702620e1c24b845316e6354c0c4895d05da2cec0ef8b87060213341ca815b027600140158025073a07fc4c885d50886030a09dc4530262048c24c848d03122dcc2418067070e125c6a9895d05da077c59d914102b62e1c18084cd072a0cf41d7855f073607fc22189bf13221754061c58509c604ec2da820704c2030a2eacf9f20f63bc43949004867b25741ca83bb125e10fc21d833d20ea16d60ad83950b0a138c09d8207046e09bc31980c31d2a051c7a8433d872a419c8358fd31e920a6419e44fd88760eea176c395070a0df42dc82370b2e161417b82ed05ea1fec27f85b51f3241b427e8fff056e23e22dac3950b6a17547ed8fb71ede26846fd45d58baa085483990010e663e6a2eace611d321ccc73845b59212242c2b388e68b2f0e5483a4585872a176427184fd0c6641cc7ed82151d3113f68338fd3042a3a42271c965125a17744c344e180ce04c417f4387824604c40338923070e173c24b84e308af2e745758b84870f048c4918387030e124c033813102c2090c222c397211a422c319908087ab061c012841d1ae606145b189a716760ed21c3c1231246061c0c4839700ce048c0c38131124605841218493211a120c25f84c3092a059c5b98887072e422c8408fa71fc21ccc806802b00163d5c008811b1c55090e2ab878082c3061c466413b90ae176c2eb8849173621a2091c13b0246173c1c384df02c219bc287878c82c30e1c09185cf09be14dc09d8395072e0e4c79b847708ca001c06b840707463e242528e7f0a1e14442fe81470ce622ec45688b7170e090c0b0888e870f048c2e7813b0262019c5ce812309c61672091c13100ce0e5c1c99039207a0f5400a80171d023ce47e3821514ee0a643a1872f088a048c2668155028e440444b8893060213f2091c393072e019c81c8131207a0e548148123070d0f561ea8445872a0e4c1cb892320510f56033813102760f542e88b9c87ab0f541d04433a1923ce209dc13100ce0e5c1c98445027640e4272903d070f0e4c1cb8b731f8e0e548148001220e0e6c74083e7042a3ce453b87430dee432209dc13b000e115c1d0413b870e111421984bf08a611dc0c484bb02762ecc270413b87260e5479b84451cfe05540a388ad02762bac44e4433870e0e4c1ca85cf1e6e04c48188067205a111423283a109be10cc5b980151f8a39fc0aa82150532051c44b889309fb0ccc1f644e1897e11dc0c4844709770054201839e888f0e4c1ca8f371cfe05540a3888e888b18848a5413182f204c21f6cf11042104c609883c987260e5c81d433587260e5c03390390a96130425f839b0be21fcc5b983e70cf20a5c32a8fc68263170c098853f0982) (ReplayFast.packedGroup 6 0xf94216801f004a03340148397216a16dc26384c5067a0d04222433d872e3e9477b8e271d3a0cf47aa442d88e623ba19bc42f0d3a0cdc4ed44158382098c043831c868311e4750431d99520ee2182cf3d1e8a19ec7a0426f866e1a720e0c08704c607041f9897707c907061fc83fb072e0e4c81c8e8104de0e5c1c9845707f240e41fb83fb010e098c1f383050ca60702182c393072e133474083950002152c81f899d06263e2c0aa8f39028e432445188a9113a1bd437b851d0e5a1f7c09f85950b260d040af831d085a0c143bc841488af021c1f243dd88f6171422f426f842608541018fc6810f098c1ee833904de0e4c1cb80872075114e0af883c867b02e4442408787ba021c1318200810f098c25583390a6e021c329841d0876098c1fd83f905d20cf406683b116e611f434b8432888b2184428856510c910ce1cb90891c56422c75085d71df10cf619e8167098e13fc53789d685d32cbc1218005114d021e20e83dd0876098c1fd8339095609bc04382e916e60cf41d883a10767001459743b1872e0ec4840409b8172073c04d43b183fe033419a433d803e444219ac3971c5640347508ef90172075c42042e984c60f7419c826f072e423c043839900160ecc885408784c60f7419c826f07ee0fe40048167010e0ef423e855108ae0e5c847426f88e6059c230426387e6037606e84bf0a120622070c15f11c103761f380c300ce0e541cb839316e6059c19e80dd04de0e8400280150d822d248948e7f1e6e144428790291f8a40d4816821501c2098c33d903084df037419e816700ce09bc602912900d611942a883bb000a1082137c0dd02ce30141ca8393072e40a4033840b2252150413185cb0acd037619a833d07ca23bc26081670eee256c22e83fb07ee0ec40608b7307ce0344061806702aa03742178ad904dd03761c980dd041a343c1308fc91d06085482040dd87262404473890311f6242c43b889308560ba42b5803701ba184a1d8c3b111de10421d8c0d100ce13042be8c131796083219ac3fb067a2dcc1f380d10186019c1cb83930a960ec41d0800516923ce481f90391f8e3a0410a89a3098215ec4a08551066a206c33d903c87630cf44d184c101a2019c1cb85b709250cf65b980d100ce0e5c1c9833d08660ce426084451f8e0ebc1d88243125e09847ef44458672130422283fb07ce0344033839708a6119c1d783b1125e124e130908088cf0e5c1c9854b1d0240dc10a82610b5216fc40c88fb0ad6242a229c4c101a20e5c1c9857b075e40ea222c0d100ce0e5c1c99039075e0ec4121892f04c241fa219c33d00d503862a588b712d2038440d433d867a140c19243db872a3f747b78dfb1fb23c8408d888b0cf63f5219ec06708661b041d0426f8726152c10985bf04c2411c8208f3b208a3f2433d833c81a30084068826f07b610ce1ee86a287b703441ed839b097e20021edc0d107b609bc21d802101a2114c1f143df931e0ad2137c26f097e03441edc16703d90f261bb8269056909be010826f07e6268a190d055209219ec828426f87c200820a0c58b1211030624683390282123419c80c08283061c47783de81a30084033826f04f6061c5fc80d107c20f94548883107b6191459d81fe81a3019c010826f030e2fe40a083210946191406843218762061c249808702b71cd41cd40d184de00846c181870842004413d81ff03de09a410282f505fa0df41248141018634fc20e8a6f00ce128c29b84a9097e1a740ad839b0bf6111445980d1151e252c4c5898712f2138c432892d064213ca137c02104f600841c98397039a3f1c03390390282255c061800109d20f8c1f383fb1d02436c10a87430dee10ca0a0c02100ce0e5c1c9826f0792125481c846707260e5c7e38ff5039a00041cb839321a200540088e811e72436c10a81470e7a1d0c85986f70e5e06b4864823907ce08443a383e3060205742668140892b09bc0108495083a0ce41f043c984de008403384671b06092c1e4446784f600821e4c20d19022992137c3c90042360c1cb8ea10042019c0618495067200a423384df100a0e5c844876d08f2214c2c7858b108621a413782b3067627c411b44df872e20143b6886108f33be405c8e2a88cf09dc5ac8b490b7107b62e981ec84fb03640f6c1ed0a4d09ae5ac8b5b07c107b64a18307061a09f4141407d848203f2010c067004214dc29f84bf00fa1b041cd407d89fa0086135807d00d6019c0f6853908ee008424b816716e60e6c5fc85410b8a161c3f681fe804301ac0f68021094a172c23b816709bd07b60f68467180907b61ca8021072601ac03e826b08ce11e47c48e0d00ce40b40f681cd0186120c73f8b731f8a436c39e86eb0e2a062427085471e6e046c01c80f7016e05741cd843b015d13861ca8393205a138481a4479804a0e2c5a483bb0abe2dcc0ff4467804209ac0f6807d00d607340618067072a120c23d869701be125c400838b187200945a481ff0f4630545e8844306de1764132859708ab115433d907d0e42402222ad0730e424002132c6211f3d037e1ca839308ce3e22010c07d00d6030c03383950726126406b8021206a40b406f847b08ee40c434b8f370cf643a473f81550ba9037e03e802100d6035c22a853921d20e541c9806700d6126481680c3206a07b423c90310d2e19ec44589691e6e)))) (q (q (ReplayFast.packedGroup 6 0x23c1ac824f04ce083c1448d830289023e032801b072e00dc04785571b06061c0ff80cd11d2211c07081bf017239cc0eb8e9c806f0e5c032801b01a2039c47488791c5600dc489414580ca058c0c383b0811f0514047814102b203740328005002a032c59783b0837f380c71381d11bf9023e00c80d1011d051600c814505de09d44028c1503f505160a2801f1b06061c06641459b06032c1de86591366019c0d88a988197105c1dd406580ca0064065414386620a7a04ac43d14e1019604a801907c20f8c03280670286031421e897680cb01940a1c0190d11019600c83e307c2019421e80ef885a0e6a032c095057200641f184dd07c20e4c0a1820d041e318c0458d3901de3a1479e8065078103be00c80ef028a16342c88954828b00644ac858f1305022e00a808a8287025415c80190726084c60a81bf1f96359c825904f1e7a0a6441487430e7e1cbc40a801907c6133400d80010a9603640f684150602081c1968145028619943338915123a23a4488834f065210c425782ad05f2247a0dfc0190036105410389151242162c48e40c5a1e2453406285a2810b06fc2168085087e0f820dfc47308ee10420b7c333055a0e1411b4155883206220a0c019182903be00c890f028223fa062c33b018901361ca8fff1e923f4c70d8f99039e0132070cedb1bba075c77b40cb808e032a047c805006a30541f1808f03fd00d60028017165e07fa010c5570101006e01a801b00320e6c1c98019182a3f341cb903b012a11a4239847708f63cfc06e80151d0e00845388531192d00861c9905105324124190802081bb00641cf4097800e0e7a04ac0190f19024e00c8804806b006c2ce4033844e234a010c66314ed006e00c8395072e008440290610032025460a853f047200d40108093003600cc2558d7303fe0984262839d002a0ec204ac021012a00d400d8019100a024c1ca8397182a12ac0ff826107360e7c00283bd0772156c8308649082e0dea04ac019100a08e4010801b006703440e380c300ce00d40498261012a280c019409580320e541cb905f1ffa38640eb88f111da162c2c788f511ce0acc1cd40338032305406881c700ce00d404983971b06403471581d711d621d40198a991081024e1cb90808043006402380cb003600d41ca8c15100a0e6c1cf847b0fb219240778021010f12ac0ff404788e60e6a00dc0350032021c00d80c116f2061c2db82730b7a1e1c09e85a706fe251423b869a8037021c11c8047006a00641ca801b10b616dc13985bd04ee09e40798805038e3f5c29e88e711da21040348e95002a254a023c087047200d400c801b012a00a400f802b0f9e30541ca90691c3e400c0eb8eef03fe210404988bf008e05ba00dc395006a41a400c848300ce030c068848d092e12642db81c7003641dc7ce8c15200641d43998fd6812b0e54834801916f241d41de85510abe156c5b5900320ee11a47a687f7182a3f5a043c395072e418400c8d73047200641f08035072e420443391230eea087413b8279038e0cd201ac019072e20142ab839b073e001400a8b49165e35fc03380c301a24374237843d10020c9c1bd806b083a10cc8474019810e0e541cb801920c1006e29c847b024604ea00cc01b0402006c00c8087006901ee22d8166806b140c0d581be803301ec1ca80870726100c73f8443087614e400c8ee11e6e05540a388a31072025404b8447181e225200dc087072a00641c9807b1dc2019c06180d1038240b481a80dd0a72110c27581810d2e40c401a867b1c1a21a44af87dd012a006c0b888e080f70064043826f00f605c424b80d10186019c1ca80dd0a72110427590dd0302354c34b82611dda3e642ec80e0838310ec06e40ef84c241a204ccfa11f3218cc7cf407b80f610ec0438019084501ee043801904de0e5485a83b902d60edc18e81c1000a11cc426812502e201ec04c8f9d072a03bc711811b1ea103be0af88d711ba03bc2ff8b9f11c9026600c887f10e60cf404c883504c621e203dc019010e0e5475d8ddb1dda3bcc763807b1de103be07880ef118d09be24c8029120e0ee20d5c5090bbd006600c843b01ba06ac0438395072609bc2848473071640ba137c43b02ce118423187d10aa2107c01287c2803300640d5c08700d5048e2a880df0c9e0df417c8d4c81bf15443f9826f0be102ee130836e809b046c43a403587260e54061903501a240b481886970cf600d200cc0bb0356036404684290802100c1cc80190246320c17f401983560e642018401085203642e98541011a021c27581810e0a119402690d10032037a1ccc85b004a12644df436f8bb20dba026c0d90ba615040438395072640c481682ff0186034481a8697009a19ec706803590d2253401a88f485ff021c1ca8393205a39fc8188d5f1ab603642e985410402097417f81551e6e051c45188a9113e22dc28e84ad074e1a043d341ab888602ee1cc91b321a2009400c854701ba10e405d847303550e6606c85d30a82021c360839900ce10e20d5c395010e0e4c7068f8901b2174c2a08201087206ac06f8f370812046c73f8155028e21ba13ec5d304f902ee2e980d9087245c405d8290882b174c06c8526867b21cc04a887e84c7110c3e341c1803e0ee2043c08704c60fec1fc83f30382105419e833886830e5c7508ef91f4e11e4229433d8772) (ReplayFast.packedGroup 6 0xae609682b88b13035402d80030f2616742d4899909aa162459a8fb28b530354564913904721d4a2cec05b00061ed4003906109fe2cd483b45958f1612fc2ca81d300be000c3da80d5000e40ec26a8f3f1f2214ec48d9053056241422cbcb35206516560048007118a40ba2c9c5cf02c516461cf80051691163e0e78baa8b1b122c15b8c2081f7122c15b80fa8b170c041ccc4cd0731125e24184968b13104c62245878ce2141434f4585900a38422bec3e7169d15ee3cf88108aef16047804575892a42022b5c805167611a448c4235853208d22b4c3131759159e02f805b1559159605c83c503ae153e37483348a9720442a0c7b30f22121438045358aae2a52298c40d0575148e2cc896a897f360c25f42bd855e0af228ec9eb150912fe2e8910b0f16001c42584bf09520e7a1b7c2790e9e0dba289c2550e9e17441898a0d2272084c11c836fa1620abc1b7828e8a23453453884cd081a1f4a058c239016113261fc914d099a1322285c73712d5140e0e890da89ff2c145fb44fd88d22cea27ac05700b63932279c2b714c105862ab853f0a6e053c121816105d10f564d683d489c72f840af8a5289c3124c82144df8f0e1e2a25fc551062628341f6882106763714257c623051d10be217910486df0a5c1b744ad9d42126c840440b88162ca2254c313141a44e44a390ee835f102c0d740a9842a02a224dc0570925125e15b8396892b016c24941bd8aa206f412488c1051d124e13c8a5688f30adc594874d0aa243e4593446f81ae040a144c2af0511119e0088b9086bb160c3ae42f9859e173425e829508620be4186898d056a0d72232c583088d0816492820488c32634345445f84f20e9a22ec4090ec1070601380d50381116e01190e888af115c228429d853a02621c7c38f1565115e87c832886cb084c04f41e981b20b3c1b283f108620c3432180fd131a07a41ae44558c2a2e2c3834453859e067a020c02704960b4c6408040888f017400c444586f617c2220c4970b9615dc60b846280c30184108443d855e034221dc6d5066510ce01288c488631734315829488531734214442fa1f20cc2214c10f05a218aa208c5cb0aa5102e13c874e88070c243528326800300044bd43dd80021b921d4c00107510f6e00085b0878300043db43bf80021ff21dbc0010f310ec60008512874f000433f412f800204ba021c00100850e76000876a873300042d6439780021d8a1cac00114b10e4e000875686df00043aa434f800228520bbc00102ed0d2e00088da868300048a3433d80021b2a19ac0010d8d0cce00086ce8663000435f432d80021af2194c0010d750c9e00086a086430004325431d8002153a184c0010c69000e0008002813f000404f40538002014a054c00101510bfe00086048197126c065425d88f6060412e839a853b151c23d818116920a741cd42eba1ba15d43228b8885cb121443842c588f6320c40985e909d50ae63a78b28828300440a042b3800220da14fc0010d7a17d40e7867d04c1026e00087948133026404d4289949a041a13cc0010a4509ce5ca820a84df0a5c3c14031804a00c41de4265856e0342131c1d101a109860e780d0846f303c08641fb878a16220f6c7691829071e24289a883831734167880882b300040bb867b07ce2c8c2f241458022156c0a0c01f0fdd049e29f840a824b122415b8b97224a2f82090c03f0421039e0b280e1861a25d206ec48318bd034600082e4819b00040e786350d4242cc87081af0fc6230a065c4f50401030e0f2801d08b221140e140bb8002178a04dc54707ba2de43e187d1077d026624b848d08f617a409d81888127089c506403180620eea047c47b1026320c2fc85350a0a13aa043c1070f7e0dc2035c001126d01a600085810d75019e527887080970bac02540659dfa41a42099042809b000437e40378a7e049a018c48d0715006e244800921821c5485983ad081a048200cc6d9000300041ca803110f5000601b80010fb20372000c019006e011c440801b1872006460a853900ca030c0338483006e011c018806b100a00040928395073e0e6c002847b1692165c34b8649009a142c1ed806903b2115447a40658036006439883b88037006c00c8629006d006e00c8037008e00c40358805000204941ca86890036019c0618697031210fc21e90dd0c9202ea00dc019006e1a24023838b006200040328649084600640328037008e00c40358805024a10f460a84ab04c20132000c019006200dc0358805008e006c1ca8001093201945bc86490f7610340438189071610f460a84ab04c230ac70d8eed1ffe3a4404d8fd2810f00dc24c8477087101ae0a0801901a20194402808680d300c41ca809904ca261a032c3b3073d00de035803180ca0e4c1cb903b003235cc0c380930062360c066403180320f8400c87310062024c01b8065165e023c6c180690abe30441a58141040a0dd4492886d0f920d02047c0370ede01a60a08031165e024c0c380651b060ec2018c093006e00640c3839700ca006c03380d11b060c243b783b121ba090c1628bcb14062454423803111ee01a46e5403780322014032808f0056157c0658d83019a00dc0d984b10956019c60990dd01ce0e5c0708841210207647f040e7872e38aa070c39701c202e477c40e1872e3a8201bc08f006e12aa047c019182a)) (q (ReplayFast.packedGroup 6 0x36406090e9019200c43c591b3002e11f404480af091a15d4834849b1d2902be00c80571cf239b414f8dc8811303643c585db0182000401291b3002e032423e805f0ba603643c5844304520c1c1868157070a2e1c874829d16ca0c7419686f701120d1c23b8473071602d405784a9040e1f841a08e791eda3c4c8658f828113000401290e90f86063440380d3099a0224057429d8182000401291b3002e11f402f80d90f16110c1148b8721d206741a3847708e60e2c05a80af095208e410387e11326102c14e434781820324000802501b21e2c8748439064a0ebc2758539076903260008b3b068e0324254435185520dc406c84a706a2048a2c9c1d7009916360098af48063164c01845758bb23f5a246c41b2005101680d857f20450a7642e8e788063155c14e8001004a17542ab818d169212a41cd84050061110e12e8001004a107436f83e1137e110c477848d07711016202844a831b00940c641bb9cca0efc78d40018182000204cc057003100060008eef0132005c1d0808702f217bc0dd84411326172a24bc0550031100674d857f1d250e664ca8e9282470cfc2e14099818202640008eee813303042f180c1000212e483b85d302c600042c6801b097214ac7ce801b01b202640d482290602125c1cc82008133026423d8c830aea12340c484010245163600080c11fae030400083a50bba12e4803855f0956163435c40c1830e03044bb82008bbb174c0b1800108fa05e429585dd1efd178e0008fd68bbf05e4785458b882a162c3514417882e30e22eec05b04f21d3c80182b70eb241a2029c3bb03de103402945cb87260cb20abc2d502ad08a606c85d30451168658583288973172c2ad8552888f003c273400182f2017c00085d7003100060bc8000820b069425c81a6800300042e9801702c60e8404385ef088e0414220c017044e305411e85a104ee30a2000c179079e036422080010bae249a2edc595124d000600084470b2b160c85340018b2a06ec000805d079e176c2958b650031000638980011fdd176e15b8713000224143a78759213917662c18fee8baf160c78545d5891a2cba2e7c7130001165623e85948b8714cc07e82a5060e0dc21e0c3c11f61165e4c980188b2b05e42ca440188020e6a295c4990872174c60b852a8b2b165c1e7859480a708e402945bf844e08322cbc41b0031165602e89388b231bc419a458d805612ac4158483072f0abc1cb408f8b8a023a1c4c5830711159602a8564837b09140de41e98ab207a2042c01501090ba629f82e88aeb11ec2f440c587f2031228cc2690eb5020e1bf80828a2717343f542eb8aae0baa0fec3f3073506ce0d981fc8a1f09244c64035802200d2254c473100111f62af819c866f143c19b434781b20d1a051c005014510462aa841088f30fdc314445d8b06237a0e0c55d0381006e0c7801a889f11b4361417b82f61462225c55705d6090c5ac83850c99106e2c190228713146c46f840d07ce16421c1c1d7078a2f74868438182be16320c6c41b077505160a284bf00363f5a0a2c01b137a0e040c6801b09aa017c025853b1f9a05147f6418d803606346ff438180363f820c6c05f04f21d3c89d838882ff18fc2fb4039823600e200dc4bf0f1605fc0c6801b0aea0e0c55180d920ba3d5489c8e9d00be283411c827904261d0c3a788291652420c1c09084870712fc3c5818d0036015c13c83350e861bc455180d920ba3d541898a0d2196084c83f88290432420a0bfc18d003612fc3c58a7d03aa05fa0c6c18d00be144a1b7c00705790db626a82bd8e122c9436d4247845a11720c6caa30f16112400d8575097e194c7a480d51f32442c89c8239057241b45b0902b090e091c0c6906a848f44e4123824d141a0c4c2e88381043223041f6828f0c32113a06dc0db164a0d9a00dc01b0ba20c4c89c8a0d0472084c02f836e81f3135402f87068097121c2d4844a80371e2c59a804b0aea12fc00d80f901b2419207cc78b097e15d4025801b02fe2a1c07c8299166a0adc52e8a5b039a036470c85d1100a3154254417f81aa2b1a07cc0d920c5006e59a8653003641ec5a38f51031a234424385968037194c46880f9090a05fc0c6800715f2006c3d684fe831b0a642368b530f561ecc38590e10f820d2c0c6417f81aa442c189913907063e7a07ccc3322160c4c89c84890705012e3c584bf00962cd41b6817f057a2a1c06c80d5227238648328ac70472122c15b811b01f10af625f878b00960db40bf8b350012001c06c80d5227228348328ac70472084c24582b7186a29e407c417f81b240a2025c4bf0f1605fc025857513b22cd423c80070b2a258c02b87190f6613fc5a38f511d32121c5cb8313057a18e223cce2301aa0c4c89c84851bea0e0e11c847882ff2cec23e88050f16170c2ba8b3501aa0e0c254404b8f1615d425f804b11a230cc70681cf1e6e04942cb404b8012001c4688805167630cc1f3847d01d60e0c0258f371cfe02dc02b814702fe0cd22dcc5811c6d16de13c89628b631604824459d80220ac22cac25512c5162644c8b288aeb1e2c06c85890f1612fc2ca805f0b3a15d42d6c5a906cd16762498efc8b2b2aac02d82790e9e198483445898f1603643c584bf0b2a16742c48ef900be13541728b351e1116a623481668b3b162477580d51d8e44ec15c8b351de5) (q (ReplayFast.packedGroup 6 0x3f8406a824b00460904108820d1902066c143821304e2045407e81cd03d60bd40c986b521c21c7419340758fda01d410b800713ee03840be82e3067a0af43b29032867b001c15e8c3282fb085c03a80e113ee05f426b833d12e641da0bec075042e03844fb800702fa071c83e40e184960354003802313261e6c10680e1061a0a1c0cd8c9b11190af602f82bc86b7205440f433d80be0dba195c485090e399a17ac24b0046066c2a181730e550afe0449060842f092c01182f5042e15442ac879b041a3204186819b04e203f415f8c9b127e070a022c0451f9903d608d80f506610b9626a805f05c90c661e286e6860714fc320878085f317441f742df88760e22169c53f0946216a168c3930c490b0e20e816d1b061f9a03ac0751b0603543c384ca84ef00ac2af88d504ee2efa156c55f117a277214eca7504a3051c53641c1880e2fac46c869c830b08e4206842882f700544d58b6282db2cec0c38184826b061c5978135169104fe24f84aa826b195c24e877b093e112a020c04501b21e2c0b685d900823b4c209805d008a036422a4041808a03646178dff008205b47de8f23026a3ddc08d805f06620cf438b86eb0a922a247f684111fcd04d6022808d008205b42ec83cf1f7a3fbc69e80eb08de39bc09a8059077e051c1a0830106060cc438387a106e21c3c396840f07b20a5c071813f07d203a425b817a82db01141fe8fd6808301141d2825102da3f5c0208ed303ba017420983190c29010602280d9074a30bc0208dff03823ddc18c8f23055e1b5a0b6c3fd0089010612580d92386174c3ce848f008205b4006862f0419094606c82f883bb03642e9879d059a0fc41958d8f05be09440ee8491055a119c09541c18046092c0e189430a3245a20dcc3870812060611686c918c6022a03dc1b9030201ec14e41b9814606e40e042b5887e1512115c05d0c2e0dac3834155814612a2023d14d07f21374023815483830e9423d816708f6171464184790aa6129426080de8373035c23d8c8308f207f4248818881a7347c25c407584820bd401191c3049622ac1068c8103361064138807501a608ac07e40ab845a0ffc35a843518c9012e1e6855905a60ad45f940459fc2011400389bd00963b4c0af80ab14163f5a055ced300b63c8c1cf83e707f639bc0a3833305fe1bcc18087492191012e02289bd1fc202ac0258fd6815701144de80ab1fc105f602f800706d901167f080451fae05f47bb848703723b4c209805d0a3e3fbc0cf82af06b506e6243878b185e3fbc6ff85ab0f5a43045688fe7037242b47f641b9890e16ac3d690c115a23f9c38a86d3081a06e47de82b7075506e6011824b0e56459c0ae8a3682fb3f5c0dc8ed303823fb4168819f02f9070624289990f1e43e44e141b983723ef43c58c2f02063fbc6ff8e6f09a6016419e8871090a0e0c7f6811f1fcd06e616681c1033e3fb47f7896d1da6040c02040459fc20e941e781b91da60b0c7bb848707be3ef402290ad14963fb438d84f287bf1e2c24c82f91fd90b0e0dc8ed31fc20f3c1d282c31f7a01146c190ad1cde3fb402a85228587009c0e090e91fda39bc2428055014106e67f0878b1fde0f3c1d283df1eee06e402290ad09d20b0c7f643df8f163fbc1e78fe1074a0bd44318045081a42b488f8fec82fb3f5c02e841302fa3fba161c541074e3fa2055c787079e035400483a51b06132c16180450ac624f48858a310a62360c1f2825901562cec3f342f58482085c12582cd0aa208340b68191052106e622d815b099501061ef879b04960104073816d05ea06e21efc2cd049616bc0b681b905ea0f7a274d14d0e3e29c2265c24b00460b0a25ccda7111112a6538849b818a0254212437f86e60dfc1278c808853015421444458b8218f422244998a221504518831c891f156442f447d804618c223ac8c1132d115600187a108aa146c7f74145828a3f9a221c559221510a605c86fb0679102e1fc878c83bf155400888050b3a23f43208378823f1554214811f021e190c31d81de87fb105435180850602133479183bf1cdd0be62ae82f8877343e426440a387f21a22022cfd7008a028a1d7c7b509fd0e2e26b805705c90d1e02b833084430ffc11685a682af121c02b80a0808b12fc5188157008a056e1fc914d02b613a20abc4bf068e28c2022c415060e0c3406c85d30aa615840ab80fd008a088413685a307fa11d41a2863d091e132a1a3c0c5012a020215dc4d7029903ee18e87b3090e1bfc15d40b182be03ea051cfd71fce3ef40588fcd097e3fbc051801102523ddc2438970814712fc7f784d71bfe0f143a28f77137a37fc0eb83c50b2608e464080a321a2040c5ee8e6f00ae0cf2051cdff1da6159473783fb16c643a41f1850701450b0e1088a99061a066a058cfd701623f32042c3fb002a02141d1429d88f607f43bb40b19fc23ef406c829d016243a47698fe71cde002c00885651bfd02c614e80d9185e43a47f38dff1cde0f140eb805718da153c45a840d016e02c20aac15507fa0f8214ec4bf000a151c4258fef1fd63fa4114c67b0652205c20a8c1b0d45055e16182a3020d03261e2880e8183160c71f406780ce1c1a05ac05f04a902be18b82108113160c84740318b024222000c001004a00c424c8089083a0ee2044c0310a5600c406b878a806312e400080250ba6) (ReplayFast.packedGroup 6 0x3f340188d83030900c604c80c9006202d401d8179086a017c02940c98062026405a803b1ddd02d64cd80b48133026401d841c813300ec77780310132021457f4099807600c44cd841900a7220c0008ee6807700c402980990ba6036401d817903ba3e745b2822a807700c402980991336000401d86a3082a3ed426683010e7220442bf8faf0e8206ea029c03100a60b3c1f88631000a03643de845303d20d5c5c882e080a700c40648053013205e41c987a1214e0f7c83b4053813200c4000848b00a60f3c209881d084e1e3c38b80f50d5a122c07580011b1a057c5308b0916060abc300821b020e2c1c19285ed026103d60008427091603ac06c830f02e21acc0af8a6116122c0c1578601020e2c1c56b8c890261014e01880530192026424585d301b2016c83c8f4d0aa61c942ac87e900321fd43ff82c520d20ff414c85e080a7026401880d900a503262c58030816b00040aa4099819200c405a809900024154000815f00ba10dc38983010f420fc422e82af07ce3cfc07a858481330264064c031000200ec7c840b582f200c204cc0310002162c81740538916014a040c05f00d7135429d4053872e067a01dc0d5004e0b34120803b0aa2149c148806b041a06440e1403b859a009c0e581c904821a2c11b89250a1d00c6029803b013200c410e80c9017a0c4c5048ef9211a3e9c1c987930916207483040319df202040b78ef9006200441c987a107ae418204cc03b00a6026477c80bd01fe02d4064c2bf019102d618984431412016c05a8fa681ff05bc0ad40998076026401880c997020062035c2cd004e035403540b5826a122c84640998076014c1d2816f02f6024638e80810132392a040c05b0e3a0062035c50f05ee08da01dc03b002203fc02980bd012201ac06480810ace04fc21a80b5020104fe1898a09027e1c34764413f875e3bca080cef312e63bd2064c423083a071c779406b8022016c06483af00d5032602d831314120ebc06483868123014c01d80bd002205bc10e8d8302520242025c3b9066100ee05e80530076012c0808f090ab2442c09f410180a600ec02581010ab2442c21a8485063a1ecc2288791075a00641e98eee8203014c01d804b0ab2442c08080150e76264c0e34101a35e07ac2428617020107ae24286171d2a153402a90c120ea25bc1c1410183de0062025c55922160e94025817b235e12a4048c09102023b2c20c80fa8203040407d801900aa399a080c3a5080e01540018a4b0193121c7d9409184ee0e940bd82448077014c04880c902023c2471e81fb0e7607ac18e8019120a00ec83641fb9c7a426c1b683c50efa3a62080c053020210d477e81fb1bc50406242805b026903261898a090192040402d805f1de504061d28101090e13ec393838700ca0f146f240c9890a032402d805f141a378c1c78eec8193121409a8de301923bf209ac6170822203a048c053074a05bc0bd815b026a3c241d28e3d050e006402a803b01210a1e1d2840d080d09de20c854a848b25ac2a0800300aa0cf4408413592d6152c00180a58832015419e405380a63b9c09a80a5040904d602982f9026a00ac77c8277048a3b2213bc55f029e1cec2b34245817a3c2420c8489065243e40de8f0b0b563bba0decd8315fd04d62af8135029e10d400c413588320062025c2410ab2035401382cd00960f3423081c880a7014c81d8053037a04d482a902f17920c7402e8254826b014c0de903b02b641544ff829a80a7014c09a82058c060a1a09ac0bd00a606f409a82bf0b9504d602981bd026a04fe02d806ba14e01ac83b41358056014c0de84db0abe46bc02d813516ca3ed47ce8fb109a6053478d4135891214ec290800304f21ee43e287f90e860cb409a85830cbe41a43039074826b13bc83c909d1b7238fc85284cf0ada18cc23583c70c1100ae015855f0d0a03541668245046e1dbc26d820480a7014c052c4170056157c5a480bd026a04fc19180a50f01014e0de8053030e0ab413b802b0abe0354166836e84ef09dc2af836b1f5e016c00c843f8afe3ed2029c55f0056014a0dec44302de0be40de903b2216157421f831314123e4221fc3930f6a4144225843f2055112e4e1848920a510fe81986c51e6d05be0b781bda2160c4c0de913882df137c2e88241227228341228d8302de1a4a21dc4871b790cf619e8ea8886b175c77744238aee3bba1d7c003075d02d605a831c883b017c2bb801881031694204822d0102168a050c48701411066785857f1e0108ae209822a8823387c207c3c520d110361b6909a80770c743c886ed0075101e203857f02f63ab2203c17b1d6d0766721857f1c7102460bd8ea6807707641e2803b0122196a1fec41320e901ee4cd807a86db0f141b6438f84260e3a1f4d061211e0f7e209851a8777015c72543ab8e221ecc28e43878e6e1e4c40e907682030e947d68df7104a04021c1c81d1e990dbe0e58237124a04ac261874a830b37fc0c28e6e86db076405cc055017106162af802b030907be02a8e94830b07bc0c283ba86d70fe409e90f10bce325a19ec57f1d610bd62bf8e3e857b005429740b98172153a143c02b0abe00045a482ed084508d626a823484e300047e64031806241820f5d0770b02427a0c9c5b1205d05f62dc8e1e80eb300403a411586f61a32070c4870b52186a03ac075042e))))) (q (q (q (ReplayFast.packedGroup 6 0x88c00b80d5133e002c868802902ea01c4088407793260cb4358817300ee000c078c567004a066a03bc99301a20c743d982450c5a04ac17182410e12114403b826501e2036c495907a815f088c10f82a101fa02bc09ac24d03f104ae08381c71f6502be1508091843e088c09a40738fae04aa038c4e5074100f656d807305ce01a400b8203043e00f407980fd061a084418b8090807b01a460a83e70406084c0578071047e073401e8211047201340d68205025e1d3a01ec069182a0f9c1018213015e01c40d48017020a0dd411f82ef0216081c01e80bf01fe024205fd03f207205dc81e403d84261c74196803d01aa433c0cf8340807b1c7401e80090032066c0cf403d8e3a0e9405784bd007a072c843817720fd01c60348203043e084c60a83e705ce0a8407e830d042208e401f871d065a164c37c8e9d00e23bda057ce2d1c5205dc717402d8ac2154c142800b005a07141d04073815e055456d8069017e01ca0aacadb00d202bc00b81a902aa08fc4ed8105039a2234109837502e208ec0b9899303de05a4026415583520a840aa81b107922eba0fcc5670b2d05c68149039207a3a04341903e80e705c4039415593260a9415080690426087c0aa80fd061a07e43a8859282e305c48144153843e04d60a980fc815f2b6c0348017015e0a34079823d047e276c0f9822301fa1dc409a8009043504d618681cd132604d211ec069002e0a3411e8286851b14fc1bc426f854a005c079821f104e03f418682c904de0a52143c017050e094c0054287854a02bc00b80f30352087c41380fd119609be2bc8b5b073d08f600480d504370e9420f8993076a086a057c01700d206a4057858d047e276c08281cd111a0dd44c9823d009a002406a82390032066c2b340af80d20a941508adb132608f41408019015e159a0fcc1f91d3909162508420847b38ac840803d8612430419686dd0dde0f140eb8b8d15a2196c01e82af09061abc08c80f11df20c547d341f9a0ba420c843868320fd07c6690882e82db14dc262869d2239033e00f800f030e05b459d837909ee131c0f880ce82d70a8466940f3854207dc0d240bf8aae005c2198b73073e0de44838c0c80e740fc22f903880d305e40348017010e0a5c1d0846900e60a1c00080bf01e605ac0fc90591e823a24818904b21ce015c26c83eb079507e600080bf074211a40b581f9064e1c2c3e090e70bca3a3433d8e84817f02fc1d0406982f2005c1d08069017f1a8c05f842c80d3005c0438297074211a4039828701e601a414d83a108d20b4c2c1823d1cb23d941f5857b08b908f602f83a108d209142968eaa80d303cc00b8087052e0a1c0348f69002e0e842348087052e0ad402f80f3048a14b475740f3802e021c03985d3044e154c019823d187a03cc2b78c2880d30e8423482ad051a01a413742ad8cf615fc1564069874211a40348f62851b0e8423482450b9e3a4c200828c85a73d3c1228e96856b3d4c1228e9a855b200c193429b9ed6091475a426f9d263d2c122c245068d09b610f81f304ad0806136860a81d3051c21c820108d21334074826f077d0a3630f8326850f004c0d4858d082a0894106882105420c3418b8083049d09de78783dd1dfd02ee3f280ba80d319ec03441f99e823cdc79e830500d31f54034407983f246946238805167601e445c427181ae448212fc3f91829094600b8b90848b1c3c87342419f2a397c7c481311f1d08de4ff9054845f0bd471b422b887e3eba10dc5670cd1010e15b8042840b3a8c2bf8e9e83f70c344c241ef865a07ae2b3800283d3087c0d182690411077661e85bd185214e418f8d0883a7253c15a8ab4839740f47168fa92122097c84141c9845e068a0e1c60d015d06fe2e483110d5606ee2c3867682d705ac2c08583209d067e02d83ba8323015c33441859266425a0bdc03f041905c602c8e8082df2ce4741416ba05a15fc81a41559c52372c7168e2f0d0638620a2c29105ba0a4a09fc1cd0099041e0838328826b10f4146413187d6189a083d0f9122d04062aa830281ff000461f40f580ce06fa06fc00105d9032600082d280eb1844015406780ea00aa02ac6a3082a133441d40359da601147f0802b1f7a01047e6804501320154022802b0b8e00d47f78f231fae135c0338d831cdd019e1df83b1060226f4293403580ba3c8c7f784d30bb20f3c4388067090644dc27680db0ad6005401a8dff14ea39bc0eb825080cf134c00180670f6a1e84002857d07b101560648055097e3f5a064cf2312763faa04cc1d3028a1e2a02acfef08ca3f5c02a80211b060262010c187004102665188099063901560208d831cd601547e7800304f21ed41d384c91f9502f61f383648043053c01080c4816b0de430783b281330e74737408b882610a2029c01508121b2411683a30116169c286832f0d3500c605185c508f6154c0fe847901be23340b5402b806202f40154045800200ea018c03104e200c4020402b806200ac769403b80823f32015c03100823f341f780310056136c022402b806201047e684ab006200ec020802b040a3f32015c4830062174401d807f0aea010401584571f8d00ae2e38d530ba21ab4241803b09da00c403f80531822303c0158fed05b22c5c57086011625014e2e885750b8e0abc166805302be1682029cf7307823dea01dc0310082) (ReplayFast.packedGroup 6 0x1c8c0bc8a0d1e5639c410c8ffd04264014414829908da309a0b0c15f0092013e0278fbc82bf05e40334155803600ec0008098809f006c3918e79062605e410c8f31201a08d480f4049957e406a01bc049009e00dc4d9414f80ce00ac06c8216815300b402040a5814a0084054805d20f102a6010805f1de9029602180188043010c7b48d83014a008408680ff1d62125c7868f05053202a2052c043021a02cc04d80ff072a379a021c04302aa00e408681d100c641bc10e81848087010c01c815520f22a54086814f083212540c24043821a156c2a881550072057c6c18129067a058405280ff01aa1064021822a82c302fc85140a581fe0294082415f821a41bc4c9873b1602124a0acc84b0e39055601c810d03aa259a031c1d1039e38d201ccab11ed242940aa8063004204340e78557000200e45d5866d0bea120c49a82bf065905562688e3e816b02d40a9406382aa12748528039821a073c01c875f02363ed201cc00109a204347ae90931c5e3eac14c81cf02360acc5d5873d0e861bac38880391582038c23480630742005475141558aae037c0a9c2eb048616ec1c2864d163a0ba20a1c4fb07a213c209fc203182a084c1f38078827b00b47e4801b208d02be108826707f60fdc1fc8d1909721a1c68f8a27128e02bc12740c7884a0f8205ac55b2266061c00081630486058405a40ab88d21a34802404794e2102c05180470935029e35a822107fe13e4612850518ca02ac06380a6826b37a42278e0682570fe429f809503fa2f042404129830e00841bd813c824f085403c4117905a044687080f2821f3d5c845858f1c5504360168fee821700b47f54105835e1aa41ed4101835e1f8c1ed40f383a219f413140f1887641e2068c02d0075033e159897d035d02fe2bf90a6815f30541f980af066e111419c40b3830e0dec59d40af8b8230541f9801706f602bc155817e815f02bc10f87cd034502be05780b18446070a057c17b034d027e6c486912205024623683aa80f3015c2c8910280ef04041bc402d805a024c03b40738ba20b9c8858313037601cc4b086b280ef00b418982e700ee0aa40c585152272001c1ac81e90cba435203bc02d0ba20b9c18981bb00ee1acc0168073221501de1b0913880e70c4c2e882e7141a44e40dd81bf03ea12ba038c013039101a61548c3715f615542f3402d835200b42e382a90aa60b9c026822706d2095c0fb8282809b0aa42e3804d00e6001c86a81a70ae22bc2026c2a90b8e01a40268007094e062c03886190516050c2f9404d8552171c026407384da0aa42e384a703160c3418380fd18f2191c0a1828a80e30aa40c584a70b8e238c0a1869d0a6e202a034c2a90b8e0da400782d702d6069c1118af101fa05b418682cb0c9d01364ed823f020a0bf4578403d8542080461e402d805a005c273402d805a01cc16b816b05ce03f4186820f04262b6c01e896118a20c5c0078129047201a413d80cf00f201c456d804d0e3a1064052822b02be028452a9052809b30541f38adb065a1be403b831d0f660c9c3e08309216630541f983e715b601340e6823f052e0244228809f015e2ca47c840afa09a415c0ac905a813f0cb437c80fb0656440c41f4091899a10941f240779d4202fc8818f591eb63d5475e80b11e3101c62e6807080e72b6c0168069001e201459d83790a12049a038c62d03e20a3a016c017005900f61738153041900b601e807305ce2b6c0d48c1504060f9c109821f005a42b407980fd061a084411c831704d60bac03880d504de1dc2038c0af067a1064052822b013e02ca016c203035201c4103807701aa433c0878527001600a401681db020900b6101827b04fe07d41af802c80ef01c411c80770406084c60a83e704f62b6c0d4809106ea31444b0824d020a08ac19e8419014a07c404f862d016716240ec409180ee080c0388207043e084c60a83e705ce2b6c0d481f501fa06940e682ef051e173412780ff016501de038823904f62b6c0d4807706ea31444b0835f049a04140f8862d005a024406a811681230c2485990b1009a02440eb84f50031024618e8091056e0e546eb40919ba60e746f240778472080c0fa813f034901c6101821f042630541f3827b05ce2b6c0348211061a03f415081a50f7e073417d82fd012201c403b80b301fe08ac19e8419013e138c0ec40b3846e08ac19e87af090e1bcc381874f17c2440c7b3407780d2080c10f82e704220c3407e82a1034a1efc17d807115b601dc07f8aff003101c6038820280ef09ec1088203043e0b9c18680fd05421efc0d282fd01222b6c03b80af803202bc02d8ae8815f03ec0e3805b1d95024669f862c80ef080c10f82e704220c3407e82a1034a0cb40e68c1502162b6c0cd80090a2604ac00180571d16099472f4073807a2b6c00b80770362276c66a81cd054a01cc0f980fd02220c341054073802e01dc4ed81b103522ebc134899304ea0ddc0e68cd500e60344157809101aa43440ba8116812303c400c4073802e01dc4ed81a903622ebc1bb8269132609d466a8073039a03441578091015e0354868817504a60432057c173003202cc2b34091966e107a03bc21f0446005c03b80f301fa04d400b807701e6024203bc22300d2005c34c81a9015e08fc08281cd111a0dd417d82fd05de01c403b81118472264c0264071843e)) (q (ReplayFast.packedGroup 6 0xd4c127404b805a00d402584bf01fe0342021c02d008600d4011803b026e012c021c01b0116010c049c15b0045010e04a80930b06010c045801b057e1c3482a40958036009c5b240938036009c5b280930086003c08d896300921c643d9801b015a121c09c80f68087022c00d82bf0036009c5b2800f039e006c0218583024a14a483b40938116006c15f408b801e073c04580cf004606e405c408b803601fe0118031018a0254049404b805a012c2ba4027933a009a022c01b0075009e022802701161232013c14f004e005c1c88023088226942f78b72808b022c0118045133a102405c802d009215d2022c0450746005400389f1011601fc3c5848d0aea012405cc05f155d01fe02289f1029d01160458023008a26742468033029d0116234808b005a01fc00d80451fc20d9c7eb407f805a11a4045807f057e15d41b380b908fe0124045802300ae060474a40b9817a012203fc07f0352008c000847b192e02e40658560817311cc23b80230b66062203fc19d0aa61744016808b08d202e405e807f00922e3a03fc02d085e012403f40bd805a008c029805700be022c0118e9b1d1e18dc7368e9709ae113a05cc023005a003c2f385a7042602e41d4805f00ae022c011822d1d2902e604585748127008c8a683f901dd022e011899d0252008c0238023133a056a030c0230126053a024c5b7001d008e03a80230116012403083d51fee266c806899d1b063e140ab8e7881170184024802306fe0c4c5068d831e620fb409f8e7880fb05e4806406180c201d60a7806d8a660b9c19f807c80c31014024c061001e008c0248963005a12fc09780850679018600780230092258c01684bf0e3a095402b8d83067901260168023097e28c2011c08b00ea018402480b90846008c125879b15b608341808399042601b47a640b98172022c03a800f0fb630540d880bd073102e605f819300ea018402485330116264c00781cd03c6079c0b588550732103c05c40bf80c201240f680748117264c03a80bf011608341078c6906a607840d8408b80ea02fc2c0800f044a3aa4060879b068608442bb81e3047212c4045819281830c4c4c940bf80c2012203ac061029e0122030c993009700b40aa403d9d1a0004751400f801e00f40308e04801f003c223804a801f00f4030800f080900f601e800f00ce024c03a81e5096a2ff2049c533044e083410782f1012618740f181a105560772049c227185a342203ac00f045d00f6030800f082a09f41868075024610142df82270342095c01e4061805a012a028c6a301da23bc2e9827d01b20d14028405d8022442419c88048097012c049805d00c2003c05f8419140a162c05f80930afe012c5028e370182017205fc04b029e017405380e91c56039c6e740a189264202025c05d00c2003c0258419043a378a025c0930afe017402d82d108d2012c59d8e36812701d4030800f0126003c0308f0b00ba03ac050871d0b16003c0608e3e8143003c07590a100c23c2c02d807500ba00d4050850b092610fc05f811f213903ae0078e3f01d3087402e40c18002003c0238271045501d6007814f00ba101410e8e0480bb003c03a8b6500c210d4075805d0b06053c246803501d2415420983810b2a42b406040e9801e01840758583029e02942464075801e01840758583029e123403a8093814a415203ac00f029e018406a843501d601742c1848d006a01d404981d11ed20f6c0808299214901d6007806101d610d4427800f01d6160c7b4800f01aa018421a80eb00ba160c03a811f0c2e0cd42ca84850e16022407486d11d6103ae030800f132610d403a80eb057e169400883a103560e7a075c00f20f201d427e82d08183124c04940ad979240d2030c14f001e03040308e3f05ea37fc7028e37014e373c07f8e11015a38ac073c4150d460c0426683bf1bdd02b602b82550716295c71e90ad1c6101b60a38057066a0bfc378815d00da02dc05640c180ea01860308c2e816308340b2820e8103039c108803f0525018606c8007001e018438e884b057d0186030912b0ab600ec2aa814f01aa003c040848d16ca024c52b84930f66017c078902e8127259c834408181aa001c00780931b061e1c19e822b00ae0284270406181aa0364003814f001e018404080b1012603ac060884b045503ae00780bf043a427a060c0d50012001c15c823904220d54186819b10962a62058c0d901aa01840408007001e0562049c84b0809020600782bf16ca003c4c9808120ee41e424484d7048e2abc438408181021652030c06100eb003c0608e1e80c30364715800f01fe0bd471e8e370a223842007c00f02be003c19f85330161003e03a811500c23814189811510aa266c8068f311cf2083c109800f182a02bc1f384cd074211a48818691220901860308075022a26747c24061812601d40758363022a0c4c03081790f1640346c182c31cf2055c7fb4061812625840304093941a01d408a8093062617446c1867106760fb208ac02d097d024e03a821d00ea024c6fc840b07f24534701877f099a04ac08a813480eb05840b481610a6601d4058c16b068501d60b081e3016201d40a5817c82d70c2c292407580ea2ff2058c16102d614cc125879b041a089c058817d1936096c669416b82c205a60168049088e38120b0c15502c2057c0248fb70626) (q (ReplayFast.packedGroup 6 0x2b414c80c52006360c73a8c2714ed0316236818280a702b480f80070f0e139c02990031f7608d473a407b815e01f4056901f012a002400388c508da02b4062807b215a3fe2062c0ad000e29a438680bd21f2400c1a390ad1b0639ea04ac0ad0012001c79788c51e5242b405e8f3280fb001c06780c5012a00b405780d91fae006c06680d108da04cc0e7807d069e38948378e9b0f62077a068c009000e41ac46280d12061033600d80cd01a704b402540cda0fa01f483d40c5812a001c0678f4c80a71c8c0294095805a12fc04a8d8301b202bc0628f611cae135c02b866b085d03160048007118a42b40258083025a3d0a04ac095015e03144689098818b02bc00380c50b9a29140419044818b001c0258083025a415a05bc0ab1e0d02566c180af000e02542e68a450a52028c04184d70279025601684bf08da012c0518095025e135c2448eb6815f001c05b80af019a00b4025807f019e03146c18b39025e39ba062c07f0bea00b47eb81d1018a2eac7a840cd815e001c05680cf20061e1c798809321f211b40518be91b12133481383e322720c4c06940af800e020c06680ad000e14a47948093019e11b405190f9200636242668ffb07c6283418980ae819b00b429480db007502de056901f01b6042a056c0d90012019c299833f07860b9c07e830d058e09242b9828f0332082203cc48700c3135c066404588d2026a018c0cf2005006600c86530062097201bc567004500ae02f80571cfd00662e2847b000200dc00c804501b2118c128802b094a130403085f0805711f40154045803200dc23d80d7156e180c01882c48033006401b9022807b016c01140379722001c3c54019800200b4022802d08f6000422480371e8a3f3c0188467064a00642da8e17099a0a5c01e81cf015a0abc03c40ad87e20c041df4079805a296c7e7406188f610e406c84c1023a0a9c030834880df3e04796814700ae0d1c19980790e1e1bcc109806f016e276c37182971c06038c08c89d71fea1c940568ff481cb2b6c739400f801e03ca070c00f022d036e007840281a3003c07040cf801e036a066c00f08ad032e00780f8818b003c13240c3801e0982060c00f019902fe007829e817b003c0e3409d801e027205dc00f12e502e6007882c815b003c40840ab801e0e52053c00f21ed028e007814c8137003c3844095801e186a049c00f0651023e00783208117003c3324089801e03ea043c00f0a95011e00080468107003c083407f801e0cb203ec00f0575012602b804880f7003c3b3407780ae008a038c2b100ed01ae007866880a3003c184404f801e0c9a025c00f063900ce007809a802f003c0c8400d80663c2c0288017009601c4006806b1e0e13641db8301009e0dc2006c033002e3c2c02883cf009601c47808805001a0f9c3b940519dde01ec03e80511e0101f60078eef0bbe01ac1148f0680f73bbc00785df00d63c1c00b804b00e2174c06c85270d46029c1908301099a0d6c7804051802e01ac02585d301b2149c35180510fe216cc1fa859e80e311c4015406b88ce012a02cc0fd18f211d2006c567001a1ad436480830115012e02c804b1db90186051825c80b3005c2e991488097003c01680350ba6036414f8de2806f01ec12e401981b2023c1b840178ba6036400b8edd00320076007802d006a0a7c19381111bbd00660078019002e3b7401680350ba603642338f07064e43845d580f31d7d006600780171dba00b401a81d1063a04bc00c8e4d00be0214776401781b200cc015834d002e15741678430802f003c0158017010e0a9414b83a108d200dc783833f0066000413b82ad00b2012c16682c703c201c40d8801d0466378477d83c500c1016600780ba8097003c0158017010e0e841f8833f018645c42348297006e3c1c0198277055a0c9c02c804b1df50186007802b002e021c1d0917108d20a5c00080371e0e00cc13b82ad064e0c2486080591df6097c032865a80b3003c3e0870b159e379476183191582120c0898eca806f0d44015401d867e079400e803708b1013e14b85df1dba003c1568469064a13341db830107e20abc193832d0dba43840168035032e084c1394049801e220a021c05f004500ce007892713363bba013c02d003600d2011c019001f008c0248061001e0f3c0218023009e003c02180331fee01f480680271f0a0184011823116c239e4810805900d50186007804300c2106a03ec0010066010c7fb80230093012c0a74033806601240118093029d00ce024800f004601f4044814f0a660c6c1138251006626944358c29187901f6024844900ce012c0114049801e010c20d80230e4601240078043004e01f402c81431f0901f60218e788093003c021841b008601f2007c00f0046137c007807f001e01240a78043004e008c80681291fee13a47c24049801e008c0c7804b0091003e0118095001e010c246804b867e012c29981fa812b003c021814f0919003e007814f001e008c049c33f0626012a007c093004e010c7bf800f1e56046c0118723071a39c42b48347028e0a5c3664093804e010c7bf800f1e56046c0118fb70e4639c41a381470e1e038c07282990155012e2998a6b1312226a024c0430046097c7de40438086012c02f804880870254049804b0036010c7a940958126010c5bf40938096006c03f80928117) (ReplayFast.packedGroup 6 0x11e03e800b1c2a388c0368e4309a637c40518e41009a38e42f5870d1ba6025c6fb402b890a1e443d98bc5075a2fdc22884b30856145c27787968003012c4868000803f124c009400180160002006c0a9002500060008013005a010400f8e1f0026004403b800c801f004c03f85f5001d007e031801280030004005801f004300ac011401f8002002c009802d1f8a174c00f80891c19007e03a80128033073c056400b8016011c1fc839b229a004c08a8258802f005c005801900d1005e00b8013022a12a400540178016004c08a81288017004c016801707aa00d400f801700020f5400981150042061c6c1800b15fe09e424980030e861ed40878d89016a19aa00fc01707aa005c00f80130352171c0b1853d037a171c0568012803f02cc00b400b803e00440054017802e004c016803b0092004c019807d1c21012600b803d1dcd005e02780170092360c750805d002600b40208013022a023c01988151ba2375402a8dcc802f013c0248019002e004c0168041003202540358dcb00fa067a027c04f0092014400d8013005a010404380590102360c06d8ea48103004c14c846d069602440354059802604548568d831d6624a475b4051802602ac027801b002600b4020801301b6021c035803300960144856909505320242028ce3900fa3c0a027c449002e01240278013005a010406d808700d6024c87c808f102a02e487085c701060c0422480170026135c0558d89011611a433c81fd0bf2446414b8197032a084c0e6820d0162304c27a81b71ca1013e00981151d61006e02c8f5f002600b4791801b009e02047b48f670172024c02890e121f242cc3538def178e36f406e8f3e810301648568f5e809f013c7ab407580f60036055800c809f004c03a804f1bdd01d6000808f0daa3cfc008880500ee0f9c760809d00ba3d32027c04f21c200b479181cf0512030a033c0330025018e2e9808880b3004c01680db1e45004e0118067029e019c299805917fa018c00987db0b1a026c005880d036a03f418682da80c7019c031809f0acd016619f8066809b171c0408375070a0df402682a30132016418082f30cf217dc23480a680cf01fc03187132005018e033808500c5019e03a80bd203e012c049881700ea018c4cd902300ce04bc02a8e76817b0064031401780da005a003c0070289016600380588103001c040401d800e0072007c007001d02be00380e0815b001c08240a5800e43a204fc007042d026e00391c28133001c23a4097800e040a04ac0070181022600380be8107001c293407d800e30ba03dc00721f501de00390c68017001c0054073800e0a42037c0070525019e0338075008e4032036c0070f15019e224806380c601b403340639b06018a034c0070b8e1e2c09483f9229a1b8429c85010d2a031c88c808080c701dc73c4027804e0292029c01b00c5013600391148063001c86c4017a20e0fec39a86e080130524027400780a600c4026801b00120354003806f00f601a405e80cf00e6005c03e8af908d211b47308f9f057a0702034c07b00d2014c0048007019e30ca03ec00916bd01ee034804d00de42b4018801b0012035402587b30066360c029807b1f2a37cc27e8d8880f7013400480d500a6005c0438e6680df01a4029804d00120354003806f1f1a033c7cc8d83002e398a039c0530062013400d800901aa001c04d80cf09ae3e8a037c03101b60132034c0530062013400d80690042012c3d9816708d23622034c00700d2033c029406980122a2a029c00901aa2b22026c009015a03645ae8007009a033c588404d81aa02b40048d8300ee3972018c053005a002405680d5114a00c48018d83027e3972018c053005a0024056838d0062229417384d50146407c2e3804c80a700244de4031801202b406a80d91f0200b453d400981b200c4034802d1fc200240348053006203646c184ac8013014c004853500a600c406c806f0046360c02b8e8080df014c034803101b2360c00b8ea08013014c034803101b200240038d83118a067c03580ab1dc501a6056806880a702b40188053005a03641c6900b20060354072802d07d601ba029c0ad00a601a601880d92019014e01880d91fc2418400d803101b21c4c3d0908f08ba0f9c04b403180e601a40188053062644e4506910b0b8e02b406a80070f0e360c45883ed128e0dcc1be87a90ce2188c16a405380a602b403d407380e6014c05680430f0e400a039c053015a01cc03dc5ad200501ce0188073000e22c44c084d70062171c02980ad00fe026c1c984691dba17e488c8281024101ce0298031015a01a47de80071e6a40742d690031b0622c473e83e7024d01a601885c7015a0e34173804d80d201342a94069800e43548859139062614540d9806902a1014e06c802d00a601cc01d8099021901ce00d807300a6002400380db019e020c83788c5206901ce029802d097e360c01080890046015c7464053805a194c029803b006a16b407f8fd680a700c42e380531b0601cc522852900ee01e40b7807e80e7014c6c18009000e036c069802300ae3a9c46280791d15014e0188009000e014c4628a67000e033c03c804b025a40ca029c0db000e033c8344031815a001c057807d012a01ec01880ad203e014c80a80c51f7611b46c18c15040601cc73a83e70426027c80c40c588da)))) (q (q (ReplayFast.packedGroup 4 0x40018031002a01f4009801b005a3f8403684ed0352058c0ff800f00be005c7178dcb01ea136414e40178032004a007c00120ba3a3c0e880570159000e0008013005a3f840018b81004e3bac00f82df1ded000e000802d1fc2023402d802700061e84830838901410036000801300da008400680170b8e002c0078b810b321e8401580011df100ae00083e8801f004c0168035004200f4015800f1dda01b477a803b01763bca01dc01300da3bd4016811f007500ae009802d006a00f4010806d01960b947858f0906ba003c764811f00c9005e006802b003600040108013005a00d40208299002e012c03f80ab0b3202447754041807a3c1a015c02100261e2403f400d8056004c0068020805701f401585cd002600840168a450082003c718403b80f23b1a00ec04b0f0a0072017c06d1c7d0036019800c8047011459d4021802600b401d8023005e002c0248021008e40ba010c00b205e000401080130046012400880770096077c2e68905015e3b92011c00b00ce008c02f8e0c8043002c39d80208093000481d40478056012c02389051bb1011e00880ce8057004c015800100fa38aa015c00b008e0124016807d1c1a32446468dfb0096036c0154049808e0b9403e806d009237ac70b8dc709a6028c709804d0262383a024c07b1c21) (ReplayFast.packedGroup 3 0x260098019003a07440048067005d002600984d3001200cc0268e3a803b004c00e84d30066028c0268e32803b01b40338e34802b00340018007001a00c400a8003002600b4005806d003a3f5c0868fe90bd639ba00ec031002a0044009800b0086019c03f8e1b1b9238742fa8502800f004c0d48017014a005439d8029000e003a00cc0671c3d001e000824300e20e840a985ed0b8e191c003400f8026009c26b801b0022003c2e3801c802f002c01b40118026004403b802709ae008a007c0a3016d000e005800d0002004c036802d00363f8400185510b8e050404780670daa38647178389000203d40048e2c8007)) (q (ReplayFast.packedGroup 2 0xfc0b2806e8013029400b4005800200940074001800214fc2ab80df14ce00240028029166e128c85a40098aae04ec23484bb031a002c1de8483089a07ac3da4007801a000c009806d000e00940048039165e120c0304009801a000c0038011002600b400d800b00da00540048fd7021a134c051804d0215) (q (ReplayFast.packedGroup 1 0x166a000c011000a029400085510ab6002442d80c90906003c039829700c2004c016800b00da3fbc00a805f16010056009805307b5003e08482c103a6) (ReplayFast.packedGroup 0 0x1a004c0058003000e00140528001031a0ef401384830ace)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34209 : (runProg 6 (evenMask 217) (s34209,get4 s34209 0) p34209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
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
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h50 h51 h55 h57 h69 h74 h77 h85 h89 h98 h100 h111 h114 h117 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34209 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3857,Z7607,(R u1 Z14 1)⟩,⟨Z1039,(R Z4911 u100 100),Z1039,Z1039⟩,⟨(R u98 Z1962 98),Z5745,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z3006,Z6804,Z3006,Z3006⟩⟩,⟨⟨Z293,Z4095,(R (R Z7819 u55 55) u119 119),Z293⟩,⟨(R u89 Z1286 89),Z5132,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R Z2185 u74 74),(R Z5964 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3175,Z7002,Z3175,Z3175⟩⟩,⟨⟨Z542,Z4339,Z542,Z542⟩,⟨Z1466,Z5280,Z1466,Z1466⟩,⟨(R u112 Z2375 112),(R Z6206 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3393,(R (R Z7163 u55 55) u119 119),Z3393,Z3393⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4713,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z5505,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u49 Z2687 49),(R (R Z6614 u55 55) u119 119),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3616,Z7325,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R (R Z7628 u55 55) u119 119),(R u65 Z125 65)⟩,⟨(R u85 Z1125 85),Z4946,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2025 u111 111),(R Z5781 u100 100),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3042,Z6860,Z3042,Z3042⟩⟩,⟨⟨Z332,Z4155,(R (R Z7845 u55 55) u119 119),Z332⟩,⟨(R u89 Z1335 89),Z5167,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2237 u111 111),Z6026,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3211,(R (R Z7018 u55 55) u119 119),Z3211,Z3211⟩⟩,⟨⟨Z591,Z4415,Z591,Z591⟩,⟨(R u32 Z1531 32),Z5332,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2408 48),Z6272,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,(R Z7207 u74 74),Z3434,Z3434⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4752,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114),Z5563,(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6660 u55 55) u119 119),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,⟨Z3670,Z7375,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z173,Z3987,Z7782,Z173⟩,⟨(R (R Z1170 u21 21) u55 55),Z5042,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u112 Z2070 112),Z5836,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3086,Z6881,Z3086,Z3086⟩⟩,⟨⟨Z377,Z4193,Z377,Z377⟩,⟨(R u89 Z1389 89),Z5204,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2274 112),Z6082,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7049 u55 55) u74 74) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u13 Z642 13),Z4533,(R u13 Z642 13),(R u13 Z642 13)⟩,⟨(R u32 Z1575 32),Z5372,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2482 112),Z6398,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,(R Z7262 u74 74),Z3493,Z3493⟩⟩,⟨⟨Z982,Z4781,Z982,Z982⟩,⟨Z1825,Z5658,Z1825,Z1825⟩,⟨(R u113 Z2921 113),Z6708,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3759,Z7499,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z247,Z4035,(R (R Z7799 u55 55) u119 119),Z247⟩,⟨(R u32 Z1218 32),Z5069,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2131 u97 97),Z5867,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3120,Z6924,Z3120,Z3120⟩⟩,⟨⟨Z478,Z4247,Z478,Z478⟩,⟨(R u32 Z1424 32),Z5253,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2329,Z6119,Z2329,Z2329⟩,⟨Z3333,Z7137,Z3333,Z3333⟩⟩,⟨⟨(R u13 Z736 13),Z4645,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u96 Z1607 96),Z5412,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2626 u119 119),Z6574,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3536,(R Z7282 u74 74),Z3536,Z3536⟩⟩,⟨⟨Z1016,Z4854,Z1016,Z1016⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5699,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6743,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3823,(R (R Z7548 u55 55) u119 119),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z7611,(R u65 Z25 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4923,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u98 Z1969 98),Z5749,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6816,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z297 u69 69),Z4113,(R (R Z7823 u55 55) u119 119),(R Z297 u69 69)⟩,⟨(R u89 Z1293 89),Z5139,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2205,Z5980,Z2205,Z2205⟩,⟨Z3182,Z7006,Z3182,Z3182⟩⟩,⟨⟨Z557,Z4355,Z557,Z557⟩,⟨(R u89 Z1499 89),Z5291,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2385 112),(R (R (R Z6220 u55 55) u74 74) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3399,(R (R Z7168 u55 55) u119 119),Z3399,Z3399⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4725,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z5524,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2743,Z6628,Z2743,Z2743⟩,⟨Z3620,Z7362,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,Z7769,(R u65 Z129 65)⟩,⟨(R u85 Z1129 85),Z4979,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z2030,(R Z5787 u100 100),Z2030,Z2030⟩,⟨Z3046,Z6864,Z3046,Z3046⟩⟩,⟨⟨Z345,Z4167,Z345,Z345⟩,⟨(R u89 Z1342 89),Z5182,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2242,(R Z6036 u74 74),Z2242,Z2242⟩,⟨(R Z3236 u55 55),(R (R Z7027 u55 55) u119 119),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z616,Z4455,Z616,Z616⟩,⟨(R u32 Z1535 32),Z5348,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2456 48),Z6288,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3443,(R Z7218 u74 74),Z3443,Z3443⟩⟩,⟨⟨Z936,Z4760,Z936,Z936⟩,⟨(R (R Z1788 u3 3) u51 51),Z5574,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2840,Z6672,Z2840,Z2840⟩,⟨Z3686,Z7380,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z188,Z3999,(R (R Z7787 u55 55) u119 119),Z188⟩,⟨(R u85 Z1185 85),Z5056,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2083,Z5849,Z2083,Z2083⟩,⟨Z3099,Z6893,Z3099,Z3099⟩⟩,⟨⟨Z386,Z4209,Z386,Z386⟩,⟨(R u89 Z1398 89),(R Z5225 u100 100),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2287 112),Z6092,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3318,(R (R Z7064 u55 55) u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u13 Z677 13),(R Z4575 u100 100),(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u32 Z1579 32),Z5391,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 (R Z2487 u111 111) 112),Z6422,(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3500,(R Z7266 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R Z986 u81 81),Z4788,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1839 u34 34),(R Z5671 u100 100),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2930 113),Z6723,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3763,Z7533,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z263,Z4043,(R (R Z7804 u55 55) u119 119),Z263⟩,⟨(R u96 Z1232 96),Z5077,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,Z5871,Z2136,Z2136⟩,⟨Z3132,Z6946,Z3132,Z3132⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4259,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),(R Z5258 u100 100),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2344 u77 77) u111 111),Z6148,(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,⟨Z3351,Z7143,Z3351,Z3351⟩⟩,⟨⟨(R u13 Z740 13),Z4667,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R u32 Z1633 32),Z5416,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2647,Z6582,Z2647,Z2647⟩,⟨Z3542,(R (R (R Z7289 u55 55) u74 74) u119 119),Z3542,Z3542⟩⟩,⟨⟨Z1022,(R Z4863 u100 100),Z1022,Z1022⟩,⟨Z1933,Z5707,Z1933,Z1933⟩,⟨Z2984,(R Z6751 u74 74),Z2984,Z2984⟩,⟨Z3829,(R (R Z7557 u55 55) u119 119),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3866,Z7616,(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4929,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1984,(R Z5765 u100 100),Z1984,Z1984⟩,⟨Z3029,(R (R Z6852 u55 55) u119 119),Z3029,Z3029⟩⟩,⟨⟨Z304,Z4127,Z7830,Z304⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5143,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2219,Z5999,Z2219,Z2219⟩,⟨Z3191,Z7010,Z3191,Z3191⟩⟩,⟨⟨Z561,Z4371,Z561,Z561⟩,⟨(R u85 Z1507 85),Z5303,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2389 112),(R Z6230 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3418,(R Z7174 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R Z905 u50 50),Z4737,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1658 96),(R Z5543 u100 100),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2754,(R (R Z6638 u55 55) u119 119),Z2754,Z2754⟩,⟨Z3649,(R (R Z7366 u55 55) u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z158,Z3886,Z7773,Z158⟩,⟨Z1134,Z4998,Z1134,Z1134⟩,⟨(R u48 Z2044 48),Z5823,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3051,(R (R Z6870 u55 55) u119 119),Z3051,Z3051⟩⟩,⟨⟨(R Z349 u69 69),Z4177,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1369,Z5186,Z1369,Z1369⟩,⟨(R u48 Z2249 48),Z6048,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3261 u111 111) u119 119),(R (R Z7033 u55 55) u119 119),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨(R u13 Z622 13),Z4463,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1549 96),Z5359,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2467 48),Z6351,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3452,(R (R (R Z7223 u55 55) u74 74) u119 119),Z3452,Z3452⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4771,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1809,Z5583,Z1809,Z1809⟩,⟨Z2866,Z6686,Z2866,Z2866⟩,⟨Z3703,(R (R Z7392 u55 55) u119 119),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4011 u100 100),(R (R Z7791 u55 55) u119 119),(R Z192 u100 100)⟩,⟨Z1201,Z5060,Z1201,Z1201⟩,⟨(R (R Z2109 u9 9) u57 57),Z5857,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3104,Z6899,Z3104,Z3104⟩⟩,⟨⟨Z404,Z4221,Z404,Z404⟩,⟨(R u89 Z1402 89),Z5234,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R u13 Z2311 13),(R Z6102 u74 74),(R u13 Z2311 13),(R u13 Z2311 13)⟩,⟨Z3322,Z7090,Z3322,Z3322⟩⟩,⟨⟨Z697,Z4603,Z697,Z697⟩,⟨(R u96 Z1599 96),Z5403,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u113 Z2512 113),(R (R Z6434 u55 55) u119 119),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,(R Z7270 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z993,(R Z4803 u100 100),Z993,Z993⟩,⟨Z1885,Z5684,Z1885,Z1885⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6728,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩,⟨Z3769,Z7539,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4053,(R (R Z7808 u55 55) u119 119),(R Z270 u2 2)⟩,⟨(R u96 Z1241 96),(R Z5092 u100 100),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2162 u34 34),(R (R Z5938 u55 55) u119 119),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z3153 u117 117),Z6963,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z522,Z4299,Z522,Z522⟩,⟨(R u96 Z1445 96),Z5263,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2350 48),Z6166,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,Z7149,Z3372,Z3372⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),Z4685,(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨(R u32 Z1642 32),Z5441,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2663,Z6594,Z2663,Z2663⟩,⟨Z3575,Z7313,Z3575,Z3575⟩⟩,⟨⟨Z1027,Z4880,Z1027,Z1027⟩,⟨(R Z1950 u34 34),(R Z5715 u100 100),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2993 u114 114),(R Z6762 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z3842,Z7565,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3873,Z7622,(R u65 Z115 65)⟩,⟨(R Z1117 u21 21),Z4938,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z2007,(R Z5777 u100 100),Z2007,Z2007⟩,⟨Z3034,Z6856,Z3034,Z3034⟩⟩,⟨⟨Z320,Z4141,(R (R Z7837 u55 55) u119 119),Z320⟩,⟨Z1327,Z5147,Z1327,Z1327⟩,⟨Z2230,(R (R Z6014 u55 55) u119 119),Z2230,Z2230⟩,⟨Z3206,Z7014,Z3206,Z3206⟩⟩,⟨⟨Z565,Z4397,Z565,Z565⟩,⟨(R u32 Z1521 32),Z5309,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2404 48),Z6242,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3428,(R Z7181 u74 74),Z3428,Z3428⟩⟩,⟨⟨Z920,Z4745,Z920,Z920⟩,⟨(R u98 Z1756 98),Z5559,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2775,Z6650,Z2775,Z2775⟩,⟨Z3658,Z7371,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3979,Z7777,(R (R Z162 u2 2) u3 3)⟩,⟨Z1148,(R Z5013 u100 100),Z1148,Z1148⟩,⟨(R u48 Z2050 48),Z5827,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3078,Z6876,Z3078,Z3078⟩⟩,⟨⟨Z354,Z4185,Z354,Z354⟩,⟨(R Z1381 u25 25),Z5197,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u48 Z2259 48),Z6074,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7039 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u13 Z633 13),Z4505,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R u96 Z1559 96),Z5368,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2478 112),Z6380,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3465,(R Z7258 u74 74),Z3465,Z3465⟩⟩,⟨⟨Z971,Z4776,Z971,Z971⟩,⟨(R (R Z1813 u97 97) u100 100),Z5603,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R Z2888 u119 119),(R (R Z6697 u55 55) u119 119),(R Z2888 u119 119),(R Z2888 u119 119)⟩,⟨Z3715,Z7494,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4025,Z7795,(R u1 Z201 1)⟩,⟨(R u32 Z1210 32),Z5064,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2115,Z5863,Z2115,Z2115⟩,⟨Z3109,(R Z6914 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4233,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1414 32),Z5242,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u13 Z2315 13),Z6113,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3326,Z7099,Z3326,Z3326⟩⟩,⟨⟨(R Z721 u77 77),Z4615,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1603 96),Z5408,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2605 113),Z6448,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3515,(R Z7275 u74 74),Z3515,Z3515⟩⟩,⟨⟨Z1005,Z4825,Z1005,Z1005⟩,⟨Z1896,Z5694,Z1896,Z1896⟩,⟨Z2959,Z6739,Z2959,Z2959⟩,⟨Z3794,Z7543,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z289,Z4067,(R (R Z7814 u55 55) u119 119),Z289⟩,⟨(R u96 Z1247 96),Z5110,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2168,Z5956,Z2168,Z2168⟩,⟨Z3158,(R (R Z6967 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4323,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1452 96),Z5267,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2361 48),(R Z6182 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3380,(R (R Z7154 u55 55) u119 119),Z3380,Z3380⟩⟩,⟨⟨Z777,Z4699,Z777,Z777⟩,⟨(R u96 Z1646 96),Z5476,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2677 u100 100) u114 114),Z6602,(R (R Z2677 u100 100) u114 114),(R (R Z2677 u100 100) u114 114)⟩,⟨Z3595,Z7317,Z3595,Z3595⟩⟩,⟨⟨Z1031,Z4903,Z1031,Z1031⟩,⟨(R u98 Z1956 98),Z5733,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2997 u114 114),Z6793,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z3852,Z7603,Z3852,Z3852⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3858,(R (R Z7608 u55 55) u119 119),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1040,Z4915,Z1040,Z1040⟩,⟨(R u98 Z1963 98),Z5746,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3009,Z6811,Z3009,Z3009⟩⟩,⟨⟨(R Z294 u69 69),Z4101,Z7820,(R Z294 u69 69)⟩,⟨(R u89 Z1287 89),Z5133,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨Z3179,Z7003,Z3179,Z3179⟩⟩,⟨⟨Z545,Z4343,Z545,Z545⟩,⟨(R u13 Z1482 13),Z5286,(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u112 Z2376 112),(R Z6212 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3394,Z7165,Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4715,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z5506,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2698 49),(R (R Z6616 u55 55) u119 119),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3617,Z7327,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R (R Z7629 u55 55) u119 119),(R u65 Z126 65)⟩,⟨(R u85 Z1126 85),Z4947,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2027 u111 111) u119 119),(R Z5782 u100 100),(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3043,Z6861,Z3043,Z3043⟩⟩,⟨⟨Z333,Z4159,Z7848,Z333⟩,⟨(R u89 Z1337 89),Z5173,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R Z2238 u111 111),Z6030,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3233 u55 55),Z7021,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z612 u74 74),Z4435,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1532 32),Z5336,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2409 48),(R (R Z6278 u55 55) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3436,(R (R (R Z7211 u55 55) u74 74) u119 119),Z3436,Z3436⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4754,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z5564,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6664,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,⟨Z3675,Z7376,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z179,Z3991,(R (R Z7783 u55 55) u119 119),Z179⟩,⟨(R (R Z1172 u21 21) u55 55),Z5043,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R u112 Z2071 112),Z5837,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3087,Z6883,Z3087,Z3087⟩⟩,⟨⟨Z378,Z4197,Z378,Z378⟩,⟨(R u89 Z1390 89),Z5205,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u112 Z2275 112),(R (R Z6086 u55 55) u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7051 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z4545,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u32 Z1576 32),(R Z5374 u100 100),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2483 112),Z6400,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,(R Z7263 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R Z983 u81 81),Z4782,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1827,(R Z5666 u100 100),Z1827,Z1827⟩,⟨(R u113 Z2924 113),Z6710,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3760,Z7500,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z249,Z4037,Z7800,Z249⟩,⟨(R u32 Z1219 32),Z5070,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2133 u97 97),Z5868,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3121,Z6926,Z3121,Z3121⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4249,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1425 32),Z5254,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2338,Z6134,Z2338,Z2338⟩,⟨Z3335,Z7138,Z3335,Z3335⟩⟩,⟨⟨(R u13 Z737 13),Z4653,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R u96 Z1608 96),Z5413,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2628,Z6578,Z2628,Z2628⟩,⟨Z3538,(R (R (R Z7283 u55 55) u74 74) u119 119),Z3538,Z3538⟩⟩,⟨⟨Z1017,(R Z4859 u100 100),Z1017,Z1017⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5702,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6744 u55 55) u119 119),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3826,Z7550,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3862,Z7613,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4924,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1974,Z5750,Z1974,Z1974⟩,⟨(R (R Z3025 u51 51) u57 57),Z6817,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4115,(R (R Z7827 u55 55) u119 119),(R Z298 u69 69)⟩,⟨(R u89 Z1296 89),Z5140,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨Z2209,Z5994,Z2209,Z2209⟩,⟨Z3184,Z7007,Z3184,Z3184⟩⟩,⟨⟨Z558,Z4359,Z558,Z558⟩,⟨(R u85 Z1501 85),Z5292,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2386 112),(R Z6224 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3412,(R (R Z7169 u55 55) u119 119),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4727,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1655 96),Z5526,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2748,Z6630,Z2748,Z2748⟩,⟨Z3642,Z7363,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,Z7770,(R u65 Z130 65)⟩,⟨(R u85 Z1130 85),Z4985,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u48 Z2035 48),(R Z5788 u100 100),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3047,(R (R Z6865 u55 55) u119 119),Z3047,Z3047⟩⟩,⟨⟨Z346,Z4169,Z346,Z346⟩,⟨Z1348,Z5183,Z1348,Z1348⟩,⟨(R u48 Z2243 48),Z6038,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3250,Z7028,Z3250,Z3250⟩⟩,⟨⟨(R Z617 u74 74),Z4457,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1546 96),(R Z5353 u100 100),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2461 48),Z6290,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3445,(R Z7219 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z941,Z4763,Z941,Z941⟩,⟨(R (R Z1789 u3 3) u51 51),Z5578,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R Z2862 u55 55),(R (R Z6676 u55 55) u119 119),(R Z2862 u55 55),(R Z2862 u55 55)⟩,⟨Z3697,Z7382,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4001,Z7788,(R Z189 u100 100)⟩,⟨(R u85 Z1186 85),Z5057,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2105 u9 9),Z5852,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3100,Z6894,Z3100,Z3100⟩⟩,⟨⟨Z400,Z4211,Z400,Z400⟩,⟨(R u89 Z1399 89),Z5231,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2292 u100 100),Z6094,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3319,Z7066,Z3319,Z3319⟩⟩,⟨⟨(R u13 Z678 13),(R Z4579 u100 100),(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u32 Z1580 32),Z5392,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u49 Z2500 49),Z6426,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3501,(R Z7267 u74 74),Z3501,Z3501⟩⟩,⟨⟨(R Z988 u81 81),(R Z4789 u100 100),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1843,Z5674,Z1843,Z1843⟩,⟨(R u113 Z2933 113),Z6724,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3764,Z7534,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z267,Z4045,Z7805,Z267⟩,⟨(R u96 Z1235 96),(R Z5078 u100 100),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2139,Z5872,Z2139,Z2139⟩,⟨Z3141,Z6950,Z3141,Z3141⟩⟩,⟨⟨Z512,(R Z4275 u100 100),Z512,Z512⟩,⟨(R u32 Z1432 32),Z5259,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2345 u77 77) u111 111),Z6150,(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,⟨Z3352,Z7145,Z3352,Z3352⟩⟩,⟨⟨Z743,Z4669,Z743,Z743⟩,⟨(R u32 Z1636 32),Z5417,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2648,(R (R Z6586 u55 55) u119 119),Z2648,Z2648⟩,⟨Z3564,(R Z7291 u74 74),Z3564,Z3564⟩⟩,⟨⟨Z1023,Z4877,Z1023,Z1023⟩,⟨Z1934,(R Z5712 u100 100),Z1934,Z1934⟩,⟨Z2985,(R Z6755 u74 74),Z2985,Z2985⟩,⟨Z3830,(R (R Z7561 u55 55) u119 119),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3868,Z7617,(R u65 Z67 65)⟩,⟨Z1095,Z4931,Z1095,Z1095⟩,⟨Z1990,(R Z5774 u100 100),Z1990,Z1990⟩,⟨Z3030,Z6853,Z3030,Z3030⟩⟩,⟨⟨Z308,Z4131,Z7831,Z308⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5144,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2223,Z6002,Z2223,Z2223⟩,⟨Z3194,Z7011,Z3194,Z3194⟩⟩,⟨⟨Z562,(R Z4383 u100 100),Z562,Z562⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5304,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2390 112),Z6238,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3420,(R Z7175 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4739,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5545 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2757 u50 50),(R (R Z6640 u55 55) u119 119),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3651,Z7368,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z159,Z3973,Z7774,Z159⟩,⟨Z1138,Z4999,Z1138,Z1138⟩,⟨(R u48 Z2045 48),Z5824,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3054,Z6871,Z3054,Z3054⟩⟩,⟨⟨(R Z350 u69 69),Z4179,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1378,Z5189,Z1378,Z1378⟩,⟨(R u48 Z2253 48),Z6050,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3262 u111 111) u119 119),Z7034,(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨(R u13 Z627 13),Z4489,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R u96 Z1556 96),Z5360,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2468 48),Z6366,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3455,(R Z7225 u74 74),Z3455,Z3455⟩⟩,⟨⟨Z967,Z4772,Z967,Z967⟩,⟨Z1810,Z5586,Z1810,Z1810⟩,⟨Z2878,(R (R Z6692 u55 55) u119 119),Z2878,Z2878⟩,⟨Z3704,(R (R Z7393 u55 55) u119 119),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z193 u100 100),Z4015,(R (R Z7792 u55 55) u119 119),(R Z193 u100 100)⟩,⟨(R u32 Z1203 32),Z5061,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2110,Z5859,Z2110,Z2110⟩,⟨Z3105,(R Z6904 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z405,Z4225,Z405,Z405⟩,⟨Z1403,Z5235,Z1403,Z1403⟩,⟨Z2312,(R Z6104 u74 74),Z2312,Z2312⟩,⟨Z3323,(R (R Z7091 u55 55) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z4605,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1600 96),Z5404,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R Z6436 u55 55) u119 119),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,⟨Z3508,(R Z7271 u74 74),Z3508,Z3508⟩⟩,⟨⟨Z995,(R Z4816 u100 100),Z995,Z995⟩,⟨Z1886,Z5687,Z1886,Z1886⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6729,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩,⟨Z3771,Z7540,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4055,Z7810,(R Z272 u2 2)⟩,⟨(R u96 Z1242 96),Z5097,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u98 Z2164 98),Z5943,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3155 u117 117),Z6964,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z531,Z4303,Z531,Z531⟩,⟨(R u96 Z1446 96),Z5264,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2351 48),(R Z6170 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3375,Z7150,Z3375,Z3375⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),Z4689,(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨(R u96 Z1643 96),Z5453,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2672,Z6596,Z2672,Z2672⟩,⟨Z3577,Z7314,Z3577,Z3577⟩⟩,⟨⟨Z1028,Z4882,Z1028,Z1028⟩,⟨(R u98 Z1951 98),(R Z5716 u100 100),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2994 u114 114),Z6770,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z3847,Z7566,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3874,(R (R Z7623 u55 55) u119 119),(R u65 Z116 65)⟩,⟨(R Z1119 u21 21),Z4940,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2010,(R Z5778 u100 100),Z2010,Z2010⟩,⟨Z3035,Z6857,Z3035,Z3035⟩⟩,⟨⟨(R Z323 u3 3),Z4145,(R (R Z7838 u55 55) u119 119),(R Z323 u3 3)⟩,⟨(R Z1328 u25 25),(R Z5148 u100 100),(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2231,(R (R Z6016 u55 55) u119 119),Z2231,Z2231⟩,⟨Z3207,Z7015,Z3207,Z3207⟩⟩,⟨⟨Z567,Z4401,Z567,Z567⟩,⟨(R u32 Z1522 32),Z5312,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2405 48),Z6258,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3430,(R (R (R Z7184 u55 55) u74 74) u119 119),Z3430,Z3430⟩⟩,⟨⟨Z921,Z4746,Z921,Z921⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114),Z5560,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114)⟩,⟨Z2776,Z6652,Z2776,Z2776⟩,⟨Z3660,Z7372,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3981,(R (R Z7778 u55 55) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨Z1154,(R Z5015 u100 100),Z1154,Z1154⟩,⟨(R u112 Z2058 112),Z5829,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3080,(R (R Z6878 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨Z356,Z4187,Z356,Z356⟩,⟨(R Z1382 u25 25),(R Z5198 u100 100),(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u48 Z2260 48),Z6076,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7045 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u13 Z634 13),Z4509,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u96 Z1560 96),Z5369,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2479 112),(R (R Z6386 u55 55) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3488,(R Z7259 u74 74),Z3488,Z3488⟩⟩,⟨⟨Z972,Z4778,Z972,Z972⟩,⟨(R (R Z1814 u97 97) u100 100),Z5638,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2890 u119 119),(R (R Z6698 u55 55) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,⟨Z3739,Z7495,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z4029,Z7796,(R u13 (R u1 Z205 1) 13)⟩,⟨(R u32 Z1212 32),Z5066,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2116,Z5864,Z2116,Z2116⟩,⟨Z3114,Z6918,Z3114,Z3114⟩⟩,⟨⟨Z471,Z4241,Z471,Z471⟩,⟨(R u32 Z1418 32),Z5247,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2316,Z6114,Z2316,Z2316⟩,⟨Z3327,Z7100,Z3327,Z3327⟩⟩,⟨⟨(R Z723 u74 74),Z4625,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1604 96),Z5409,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u113 Z2615 113),Z6569,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3528,(R Z7276 u74 74),Z3528,Z3528⟩⟩,⟨⟨Z1010,Z4843,Z1010,Z1010⟩,⟨Z1897,Z5695,Z1897,Z1897⟩,⟨Z2962,Z6740,Z2962,Z2962⟩,⟨Z3810,Z7544,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z290,Z4071,Z7815,Z290⟩,⟨(R u89 Z1281 89),Z5116,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u98 Z2170 98),Z5958,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3163,Z6969,Z3163,Z3163⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z4331 u100 100),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),(R Z5269 u100 100),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2362 48),(R Z6184 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3384,Z7158,Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4701,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z5491,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2678 u100 100) u114 114),Z6604,(R (R Z2678 u100 100) u114 114),(R (R Z2678 u100 100) u114 114)⟩,⟨Z3613,Z7318,Z3613,Z3613⟩⟩,⟨⟨Z1036,Z4904,Z1036,Z1036⟩,⟨(R u98 Z1957 98),Z5738,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R Z2998 u114 114),Z6798,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z3854,Z7604,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7609,(R u65 Z19 65)⟩,⟨Z1041,Z4916,Z1041,Z1041⟩,⟨(R u98 Z1967 98),Z5747,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z3018,(R (R Z6814 u55 55) u119 119),Z3018,Z3018⟩⟩,⟨⟨(R Z295 u69 69),Z4107,Z7821,(R Z295 u69 69)⟩,⟨(R u89 Z1290 89),Z5137,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨Z2203,Z5974,Z2203,Z2203⟩,⟨Z3180,Z7004,Z3180,Z3180⟩⟩,⟨⟨Z547,Z4349,Z547,Z547⟩,⟨(R (R Z1488 u21 21) u25 25),Z5288,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u112 Z2377 112),(R Z6214 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,Z7166,Z3395,Z3395⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4721,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z5508,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2734,Z6622,Z2734,Z2734⟩,⟨Z3618,(R (R Z7328 u55 55) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,Z7631,(R u65 Z127 65)⟩,⟨(R u85 Z1127 85),(R Z4969 u100 100),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z2028 u111 111) u119 119),(R Z5784 u100 100),(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3044,Z6862,Z3044,Z3044⟩⟩,⟨⟨Z334,Z4161,(R (R Z7850 u55 55) u119 119),Z334⟩,⟨(R u89 Z1338 89),Z5178,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2240 u111 111),Z6032,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3234,Z7024,Z3234,Z3234⟩⟩,⟨⟨(R Z613 u74 74),Z4443,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1533 32),Z5337,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2410 48),(R (R Z6280 u55 55) u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3437,(R Z7213 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4757,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨(R Z2784 u117 117),Z6666,(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3677,Z7377,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z181,Z3993,Z7784,Z181⟩,⟨(R u85 Z1175 85),Z5053,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2076 112),Z5840,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3092,Z6887,Z3092,Z3092⟩⟩,⟨⟨Z379,Z4205,Z379,Z379⟩,⟨Z1394,Z5211,Z1394,Z1394⟩,⟨(R u112 Z2280 112),(R (R Z6088 u55 55) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7054,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z4549,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨(R u32 Z1577 32),(R Z5376 u100 100),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2484 112),Z6414,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,(R Z7264 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R Z984 u81 81),Z4783,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1828,(R Z5668 u100 100),Z1828,Z1828⟩,⟨(R u113 Z2927 113),Z6712,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3761,Z7531,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z261,Z4039,Z7801,Z261⟩,⟨(R u32 Z1221 32),Z5071,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2134 u97 97),Z5869,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3130 u57 57),(R (R Z6928 u55 55) u119 119),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4251,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1426 32),Z5255,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2342 u111 111),Z6138,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3337,Z7139,Z3337,Z3337⟩⟩,⟨⟨(R u13 Z738 13),Z4663,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u32 Z1628 32),Z5414,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,⟨Z3539,(R Z7284 u74 74),Z3539,Z3539⟩⟩,⟨⟨Z1018,(R Z4860 u100 100),Z1018,Z1018⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5704,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6746,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3827,Z7551,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3863,(R (R Z7614 u55 55) u119 119),(R u65 Z62 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4926,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,Z5751,Z1977,Z1977⟩,⟨Z3026,Z6848,Z3026,Z3026⟩⟩,⟨⟨Z300,Z4121,(R (R Z7828 u55 55) u119 119),Z300⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5141,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2217,Z5997,Z2217,Z2217⟩,⟨Z3189,Z7008,Z3189,Z3189⟩⟩,⟨⟨Z559,Z4361,Z559,Z559⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5298,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2387 112),(R Z6226 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3415,Z7171,Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4733,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1656 96),Z5534,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2749,Z6632,Z2749,Z2749⟩,⟨Z3644,Z7364,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z3884,Z7771,Z139⟩,⟨(R u85 Z1131 85),(R Z4992 u100 100),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u48 Z2038 48),Z5807,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3048,Z6866,Z3048,Z3048⟩⟩,⟨⟨(R Z347 u69 69),Z4171,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1359 u74 74),Z5184,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u48 Z2247 48),Z6040,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3258 u111 111) u119 119),Z7029,(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨(R u13 Z620 13),Z4459,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨(R u96 Z1547 96),Z5357,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2462 48),Z6349,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3446,(R Z7220 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4768,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5580,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R Z2864 u55 55),Z6680,(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3699,Z7386,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4007,Z7789,(R Z190 u100 100)⟩,⟨(R u85 Z1188 85),Z5058,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5855,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3101,Z6895,Z3101,Z3101⟩⟩,⟨⟨Z401,(R Z4213 u100 100),Z401,Z401⟩,⟨(R u89 Z1400 89),Z5232,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2295,Z6098,Z2295,Z2295⟩,⟨Z3320,Z7082,Z3320,Z3320⟩⟩,⟨⟨(R u13 Z679 13),(R Z4583 u100 100),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R u32 Z1581 32),Z5393,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u49 Z2501 49),Z6428,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3503,(R (R (R Z7268 u55 55) u74 74) u119 119),Z3503,Z3503⟩⟩,⟨⟨Z989,Z4794,Z989,Z989⟩,⟨(R Z1844 u34 34),Z5679,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6726,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩,⟨Z3765,(R (R Z7535 u55 55) u119 119),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4049,Z7806,(R Z268 u2 2)⟩,⟨(R u96 Z1236 96),Z5083,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2146,Z5879,Z2146,Z2146⟩,⟨Z3147,Z6951,Z3147,Z3147⟩⟩,⟨⟨Z518,Z4279,Z518,Z518⟩,⟨(R u96 Z1440 96),Z5261,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2347 u77 77) u111 111),(R (R Z6156 u55 55) u119 119),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,⟨Z3357,Z7146,Z3357,Z3357⟩⟩,⟨⟨Z749,Z4673,Z749,Z749⟩,⟨(R u32 Z1638 32),Z5436,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6588 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3572,Z7307,Z3572,Z3572⟩⟩,⟨⟨Z1024,Z4878,Z1024,Z1024⟩,⟨(R Z1945 u34 34),(R Z5713 u100 100),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2988,(R Z6756 u74 74),Z2988,Z2988⟩,⟨Z3831,(R (R Z7562 u55 55) u119 119),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3869,Z7618,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨Z1999,(R Z5775 u100 100),Z1999,Z1999⟩,⟨Z3031,Z6854,Z3031,Z3031⟩⟩,⟨⟨Z309,Z4135,Z7834,Z309⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5145,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨Z3201,(R (R Z7012 u55 55) u119 119),Z3201,Z3201⟩⟩,⟨⟨Z563,Z4387,Z563,Z563⟩,⟨Z1519,Z5305,Z1519,Z1519⟩,⟨(R u48 Z2402 48),Z6239,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3424,(R Z7179 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4740,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5547 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2759 u50 50),Z6646,(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3654,Z7369,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z160,Z3975,Z7775,Z160⟩,⟨Z1139,Z5001,Z1139,Z1139⟩,⟨(R u48 Z2047 48),Z5825,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3075,Z6873,Z3075,Z3075⟩⟩,⟨⟨(R Z352 u69 69),Z4181,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1379,Z5192,Z1379,Z1379⟩,⟨(R u48 Z2254 48),Z6066,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3264,Z7035,Z3264,Z3264⟩⟩,⟨⟨(R u13 Z628 13),Z4493,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R u96 Z1557 96),Z5362,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2471 48),Z6370,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3456,(R Z7226 u74 74),Z3456,Z3456⟩⟩,⟨⟨Z968,Z4773,Z968,Z968⟩,⟨Z1811,Z5592,Z1811,Z1811⟩,⟨Z2882,(R (R Z6694 u55 55) u119 119),Z2882,Z2882⟩,⟨Z3706,(R (R Z7394 u55 55) u119 119),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4017,(R (R Z7793 u55 55) u119 119),(R u1 Z195 1)⟩,⟨(R u32 Z1206 32),Z5062,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2112,Z5860,Z2112,Z2112⟩,⟨Z3107,(R Z6909 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4229,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1411,Z5236,Z1411,Z1411⟩,⟨(R u13 Z2313 13),Z6106,(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3324,Z7092,Z3324,Z3324⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4607,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1601 96),Z5405,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u113 Z2603 113),Z6438,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3510,(R Z7272 u74 74),Z3510,Z3510⟩⟩,⟨⟨Z997,Z4823,Z997,Z997⟩,⟨Z1892,Z5692,Z1892,Z1892⟩,⟨Z2946,Z6730,Z2946,Z2946⟩,⟨Z3773,Z7541,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z285,Z4059,(R (R Z7812 u55 55) u119 119),Z285⟩,⟨(R u96 Z1244 96),Z5100,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2165,Z5951,Z2165,Z2165⟩,⟨(R Z3156 u117 117),Z6965,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4307,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5265,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2352 48),(R Z6172 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3376,Z7151,Z3376,Z3376⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),Z4693,(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨(R u96 Z1644 96),Z5459,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2675 u100 100) u114 114),Z6598,(R (R Z2675 u100 100) u114 114),(R (R Z2675 u100 100) u114 114)⟩,⟨Z3589,Z7315,Z3589,Z3589⟩⟩,⟨⟨Z1029,Z4889,Z1029,Z1029⟩,⟨Z1953,Z5720,Z1953,Z1953⟩,⟨Z2995,Z6771,Z2995,Z2995⟩,⟨Z3848,Z7598,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3875,Z7626,(R u65 Z117 65)⟩,⟨Z1121,Z4941,Z1121,Z1121⟩,⟨Z2016,(R Z5779 u100 100),Z2016,Z2016⟩,⟨Z3037,Z6858,Z3037,Z3037⟩⟩,⟨⟨(R Z326 u3 3),Z4147,(R (R Z7839 u55 55) u119 119),(R Z326 u3 3)⟩,⟨(R Z1329 u25 25),(R Z5152 u100 100),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2235,Z6018,Z2235,Z2235⟩,⟨Z3208,Z7016,Z3208,Z3208⟩⟩,⟨⟨Z588,Z4407,Z588,Z588⟩,⟨(R u32 Z1523 32),Z5327,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2406 48),Z6266,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3432,(R Z7186 u74 74),Z3432,Z3432⟩⟩,⟨⟨Z923,Z4750,Z923,Z923⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),Z5561,(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,⟨Z2780,Z6656,Z2780,Z2780⟩,⟨Z3665,(R (R Z7373 u55 55) u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3983,Z7779,(R (R Z165 u2 2) u3 3)⟩,⟨Z1165,Z5030,Z1165,Z1165⟩,⟨(R u112 Z2064 112),Z5831,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3081,(R (R Z6879 u55 55) u119 119),Z3081,Z3081⟩⟩,⟨⟨Z365,Z4189,Z365,Z365⟩,⟨(R Z1386 u25 25),Z5202,(R Z1386 u25 25),(R Z1386 u25 25)⟩,⟨(R u48 Z2261 48),Z6078,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7046 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z4525,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u96 Z1561 96),Z5370,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2480 112),(R (R Z6387 u55 55) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3489,(R Z7260 u74 74),Z3489,Z3489⟩⟩,⟨⟨Z980,Z4779,Z980,Z980⟩,⟨(R (R Z1815 u97 97) u100 100),Z5649,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R Z2891 u119 119),(R (R Z6700 u55 55) u119 119),(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3756,(R (R Z7497 u55 55) u119 119),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4031,Z7797,(R u1 Z207 1)⟩,⟨(R u32 Z1215 32),Z5067,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2121,Z5865,Z2121,Z2121⟩,⟨Z3115,Z6919,Z3115,Z3115⟩⟩,⟨⟨Z472,Z4243,Z472,Z472⟩,⟨(R u32 Z1419 32),(R Z5248 u100 100),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2326,Z6115,Z2326,Z2326⟩,⟨Z3328,(R (R Z7103 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z724,Z4629,Z724,Z724⟩,⟨(R u96 Z1605 96),Z5410,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2616 113),Z6570,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3531,(R Z7277 u74 74),Z3531,Z3531⟩⟩,⟨⟨Z1011,Z4846,Z1011,Z1011⟩,⟨Z1899,Z5696,Z1899,Z1899⟩,⟨Z2965,Z6741,Z2965,Z2965⟩,⟨Z3813,Z7545,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z291,(R Z4083 u100 100),Z7817,Z291⟩,⟨(R u89 Z1283 89),Z5122,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u98 Z2176 98),Z5960,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3164,Z6970,Z3164,Z3164⟩⟩,⟨⟨Z539,Z4333,Z539,Z539⟩,⟨(R u96 Z1457 96),(R Z5271 u100 100),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2363 48),(R Z6198 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3385,(R (R Z7159 u55 55) u119 119),Z3385,Z3385⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4705,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z5492,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z2680 u100 100) u114 114),Z6606,(R (R Z2680 u100 100) u114 114),(R (R Z2680 u100 100) u114 114)⟩,⟨Z3614,Z7319,Z3614,Z3614⟩⟩,⟨⟨Z1037,Z4905,Z1037,Z1037⟩,⟨Z1958,Z5743,Z1958,Z1958⟩,⟨Z2999,Z6799,Z2999,Z2999⟩,⟨Z3855,Z7605,Z3855,Z3855⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z7610,(R u65 Z21 65)⟩,⟨(R u85 Z1070 85),Z4921,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u98 Z1968 98),Z5748,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6815,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z296 u69 69),Z4111,Z7822,(R Z296 u69 69)⟩,⟨(R u89 Z1292 89),(R Z5138 u100 100),(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2204,Z5978,Z2204,Z2204⟩,⟨Z3181,(R (R Z7005 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z548,Z4353,Z548,Z548⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5289,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u112 Z2378 112),(R (R (R Z6218 u55 55) u74 74) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,(R (R Z7167 u55 55) u119 119),Z3397,Z3397⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4723,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z5513,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2736,Z6626,Z2736,Z2736⟩,⟨Z3619,Z7330,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,Z7632,(R u65 Z128 65)⟩,⟨(R u85 Z1128 85),Z4971,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z5785 u100 100),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨Z3045,Z6863,Z3045,Z3045⟩⟩,⟨⟨Z336,Z4165,(R (R Z7851 u55 55) u119 119),Z336⟩,⟨(R u89 Z1340 89),Z5181,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2241 u111 111),(R Z6034 u74 74),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3235 u55 55),Z7025,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R Z614 u74 74),Z4449,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1534 32),Z5338,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2411 48),Z6286,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3439,(R Z7214 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R Z4758 u100 100),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1770,Z5573,Z1770,Z1770⟩,⟨(R (R Z2785 u114 114) u117 117),Z6670,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,⟨Z3684,(R (R Z7379 u55 55) u119 119),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z184,Z3995,Z7786,Z184⟩,⟨(R u85 Z1177 85),Z5054,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z2079 u100 100),Z5844,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3093,Z6892,Z3093,Z3093⟩⟩,⟨⟨Z380,Z4207,Z380,Z380⟩,⟨(R u89 Z1397 89),Z5217,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2281 112),Z6090,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3317,Z7060,Z3317,Z3317⟩⟩,⟨⟨(R u13 Z676 13),(R Z4569 u100 100),(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u32 Z1578 32),(R Z5381 u100 100),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2485 112),Z6418,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,(R Z7265 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R Z985 u81 81),Z4785,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1837,(R Z5669 u100 100),Z1837,Z1837⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6722,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩,⟨Z3762,Z7532,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z262,Z4041,Z7803,Z262⟩,⟨(R u96 Z1229 96),Z5072,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2135 u97 97),Z5870,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3131 u57 57),Z6930,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4255,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1430 32),Z5257,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2343 u77 77) u111 111),Z6142,(R (R Z2343 u77 77) u111 111),(R (R Z2343 u77 77) u111 111)⟩,⟨Z3339,(R (R Z7141 u55 55) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u13 Z739 13),Z4665,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u32 Z1632 32),Z5415,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2646,Z6581,Z2646,Z2646⟩,⟨Z3540,(R (R (R Z7288 u55 55) u74 74) u119 119),Z3540,Z3540⟩⟩,⟨⟨Z1019,(R Z4862 u100 100),Z1019,Z1019⟩,⟨Z1924,Z5706,Z1924,Z1924⟩,⟨Z2978,Z6747,Z2978,Z2978⟩,⟨Z3828,(R (R Z7553 u55 55) u119 119),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3864,Z7615,(R u65 Z64 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z4927 u100 100),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1978,(R Z5764 u100 100),Z1978,Z1978⟩,⟨Z3028,Z6851,Z3028,Z3028⟩⟩,⟨⟨Z302,Z4123,(R (R Z7829 u55 55) u119 119),Z302⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5142,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2218,Z5998,Z2218,Z2218⟩,⟨Z3190,Z7009,Z3190,Z3190⟩⟩,⟨⟨Z560,Z4363,Z560,Z560⟩,⟨(R u89 Z1505 89),Z5299,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2388 112),(R Z6228 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,Z7172,Z3417,Z3417⟩⟩,⟨⟨Z883,Z4734,Z883,Z883⟩,⟨(R u96 Z1657 96),Z5537,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2750,Z6636,Z2750,Z2750⟩,⟨Z3647,Z7365,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3885,(R (R Z7772 u55 55) u119 119),Z141⟩,⟨Z1133,Z4996,Z1133,Z1133⟩,⟨(R u48 Z2039 48),Z5809,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3050,Z6868,Z3050,Z3050⟩⟩,⟨⟨(R Z348 u69 69),Z4175,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1360,Z5185,Z1360,Z1360⟩,⟨(R u48 Z2248 48),Z6046,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3259 u119 119),Z7030,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u13 Z621 13),Z4461,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨(R u96 Z1548 96),Z5358,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2466 48),Z6350,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3447,(R Z7221 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4770,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1808,Z5581,Z1808,Z1808⟩,⟨(R Z2865 u55 55),Z6682,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3701,(R (R Z7388 u55 55) u119 119),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4009 u100 100),Z7790,(R Z191 u100 100)⟩,⟨(R Z1199 u119 119),Z5059,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5856,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3103,(R (R Z6897 u55 55) u119 119),Z3103,Z3103⟩⟩,⟨⟨Z403,Z4219,Z403,Z403⟩,⟨(R u89 Z1401 89),Z5233,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2306,Z6100,Z2306,Z2306⟩,⟨Z3321,Z7088,Z3321,Z3321⟩⟩,⟨⟨(R u13 Z680 13),Z4601,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R u32 Z1582 32),Z5394,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6430,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3505,(R Z7269 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z992,Z4796,Z992,Z992⟩,⟨Z1871,Z5681,Z1871,Z1871⟩,⟨(R u113 Z2936 113),(R (R Z6727 u55 55) u119 119),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3767,Z7538,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4051,Z7807,(R Z269 u2 2)⟩,⟨(R u96 Z1238 96),Z5091,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2159,(R Z5887 u74 74),Z2159,Z2159⟩,⟨(R Z3152 u117 117),(R (R Z6955 u55 55) u119 119),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z519,Z4293,Z519,Z519⟩,⟨(R u96 Z1444 96),Z5262,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2349 48),Z6162,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3359,(R (R Z7148 u55 55) u119 119),Z3359,Z3359⟩⟩,⟨⟨(R Z771 u77 77),Z4681,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u32 Z1640 32),Z5440,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2661,Z6590,Z2661,Z2661⟩,⟨Z3574,Z7312,Z3574,Z3574⟩⟩,⟨⟨Z1025,Z4879,Z1025,Z1025⟩,⟨Z1948,(R Z5714 u100 100),Z1948,Z1948⟩,⟨Z2991,(R (R (R Z6760 u55 55) u74 74) u119 119),Z2991,Z2991⟩,⟨Z3832,(R (R Z7563 u55 55) u119 119),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3870,(R (R Z7619 u55 55) u119 119),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1116 u21 21),Z4933,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z2004,(R Z5776 u100 100),Z2004,Z2004⟩,⟨Z3032,Z6855,Z3032,Z3032⟩⟩,⟨⟨Z310,Z4139,Z7836,Z310⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨Z3205,Z7013,Z3205,Z3205⟩⟩,⟨⟨Z564,Z4389,Z564,Z564⟩,⟨(R u32 Z1520 32),Z5306,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2403 48),Z6240,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3427,(R Z7180 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),(R Z4741 u100 100),(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5548 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2774,Z6648,Z2774,Z2774⟩,⟨Z3656,Z7370,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z161,Z3977,Z7776,Z161⟩,⟨Z1147,Z5007,Z1147,Z1147⟩,⟨(R u48 Z2048 48),Z5826,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3077,(R (R Z6874 u55 55) u119 119),Z3077,Z3077⟩⟩,⟨⟨Z353,Z4183,Z353,Z353⟩,⟨Z1380,Z5196,Z1380,Z1380⟩,⟨(R u48 Z2255 48),Z6070,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7036,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u13 Z632 13),Z4501,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R u96 Z1558 96),(R Z5363 u100 100),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2477 112),Z6378,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3460,(R Z7257 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z969,(R Z4774 u100 100),Z969,Z969⟩,⟨(R (R Z1812 u97 97) u100 100),Z5597,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R Z2887 u119 119),(R (R Z6696 u55 55) u119 119),(R Z2887 u119 119),(R Z2887 u119 119)⟩,⟨Z3708,Z7493,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z4023,Z7794,(R u13 (R u1 Z199 1) 13)⟩,⟨(R u32 Z1209 32),(R Z5063 u100 100),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2113,Z5862,Z2113,Z2113⟩,⟨Z3108,(R Z6911 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),Z4231,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5241,Z1413,Z1413⟩,⟨(R u13 Z2314 13),Z6108,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3325,Z7094,Z3325,Z3325⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4613,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1602 96),Z5406,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2604 113),Z6442,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3512,(R (R (R Z7274 u55 55) u74 74) u119 119),Z3512,Z3512⟩⟩,⟨⟨Z999,Z4824,Z999,Z999⟩,⟨Z1894,Z5693,Z1894,Z1894⟩,⟨Z2958,Z6732,Z2958,Z2958⟩,⟨Z3774,(R (R Z7542 u55 55) u119 119),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z287,Z4063,(R (R Z7813 u55 55) u119 119),Z287⟩,⟨(R u96 Z1245 96),Z5104,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u98 Z2167 98),Z5954,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3157 u117 117),Z6966,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4315,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5266,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2360 48),(R Z6178 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3378,Z7152,Z3378,Z3378⟩⟩,⟨⟨(R Z775 u111 111),Z4697,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u96 Z1645 96),(R Z5464 u100 100),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2676 u114 114),Z6600,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3591,(R (R Z7316 u55 55) u119 119),Z3591,Z3591⟩⟩,⟨⟨Z1030,Z4900,Z1030,Z1030⟩,⟨(R u98 Z1955 98),Z5727,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2996 u114 114),Z6777,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z3849,(R (R Z7601 u55 55) u119 119),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3876,(R (R Z7627 u55 55) u119 119),(R u65 Z118 65)⟩,⟨(R u85 Z1122 85),(R Z4942 u100 100),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z2024 u111 111) u119 119),(R Z5780 u100 100),(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3041,(R (R Z6859 u55 55) u119 119),Z3041,Z3041⟩⟩,⟨⟨Z331,(R Z4151 u100 100),(R (R Z7844 u55 55) u119 119),Z331⟩,⟨Z1333,Z5160,Z1333,Z1333⟩,⟨(R Z2236 u111 111),Z6022,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3210,Z7017,Z3210,Z3210⟩⟩,⟨⟨Z590,Z4411,Z590,Z590⟩,⟨(R u32 Z1530 32),(R Z5330 u100 100),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2407 48),Z6268,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R Z7202 u74 74),Z3433,Z3433⟩⟩,⟨⟨Z926,Z4751,Z926,Z926⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114),Z5562,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6658 u55 55) u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,⟨Z3668,Z7374,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z172,Z3985,Z7781,Z172⟩,⟨(R Z1169 u21 21),Z5036,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u112 Z2065 112),Z5832,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3082,(R (R Z6880 u55 55) u119 119),Z3082,Z3082⟩⟩,⟨⟨Z366,Z4191,Z366,Z366⟩,⟨(R u89 Z1388 89),Z5203,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2269 112),Z6080,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7047 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z4529,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u32 Z1573 32),Z5371,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2481 112),(R (R Z6388 u55 55) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,(R (R (R Z7261 u55 55) u74 74) u119 119),Z3491,Z3491⟩⟩,⟨⟨Z981,Z4780,Z981,Z981⟩,⟨(R Z1817 u97 97),Z5652,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2892,Z6704,Z2892,Z2892⟩,⟨Z3758,Z7498,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z4033,Z7798,(R u13 (R u1 Z212 1) 13)⟩,⟨(R u32 Z1216 32),Z5068,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2130 u97 97),Z5866,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3119,Z6923,Z3119,Z3119⟩⟩,⟨⟨Z475,Z4245,Z475,Z475⟩,⟨(R u32 Z1420 32),Z5252,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2327,Z6118,Z2327,Z2327⟩,⟨Z3331,Z7106,Z3331,Z3331⟩⟩,⟨⟨(R u13 Z735 13),Z4643,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u96 Z1606 96),Z5411,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2617 113),Z6571,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3533,(R (R (R Z7279 u55 55) u74 74) u119 119),Z3533,Z3533⟩⟩,⟨⟨Z1015,Z4848,Z1015,Z1015⟩,⟨(R (R Z1919 u69 69) u97 97),Z5698,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6742,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3816,Z7546,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z292,Z4091,Z7818,Z292⟩,⟨(R u89 Z1284 89),Z5127,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u98 Z2179 98),(R Z5962 u74 74),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3165,Z7001,Z3165,Z3165⟩⟩,⟨⟨Z541,Z4335,Z541,Z541⟩,⟨(R u96 Z1458 96),(R Z5272 u100 100),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2364 48),(R Z6202 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3392,Z7162,Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4711,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z5501,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u49 Z2686 49),Z6608,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3615,Z7324,Z3615,Z3615⟩⟩,⟨⟨Z1038,Z4910,Z1038,Z1038⟩,⟨Z1960,Z5744,Z1960,Z1960⟩,⟨Z3005,(R (R Z6802 u55 55) u119 119),Z3005,Z3005⟩,⟨Z3856,Z7606,Z3856,Z3856⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34209 ok34209)
