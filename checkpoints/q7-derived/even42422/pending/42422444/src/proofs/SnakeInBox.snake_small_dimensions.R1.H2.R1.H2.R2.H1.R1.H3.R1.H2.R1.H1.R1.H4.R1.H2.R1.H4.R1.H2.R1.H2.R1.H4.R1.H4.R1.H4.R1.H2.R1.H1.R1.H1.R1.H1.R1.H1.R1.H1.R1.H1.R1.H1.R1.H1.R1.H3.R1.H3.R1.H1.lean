import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s37425 : Store4 := (node (node (node (node (node (node (lf 141841429446666) (lf 3408241) (lf 1071939182068645910) (lf 141841429446666)) (node (lf 90673421238059478307602444) (lf 8855211858086892765208) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61028197556295) (lf 1319041) (lf 61028197556295) (lf 61028197556295)) (node (lf 69827109511223) (lf 1062924286098292744) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 43432789794827) (lf 837759151089598488) (lf 13556596772) (lf 43432789794827)) (node (lf 134153036562613) (lf 8043735265026314502172) (lf 134153036562613) (lf 134153036562613)) (node (lf 16577716423) (lf 270356) (lf 16577716423) (lf 16577716423)) (node (lf 1153060609606975676) (lf 78067741655054) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 972865490711134344) (lf 900814494413422636) (lf 15838576690) (lf 972865490711134344)) (node (lf 4094074925) (lf 9372062974519473537064) (lf 4094074925) (lf 4094074925)) (node (lf 17114587343) (lf 13288128545) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 909805195021025294) (lf 3277077) (lf 3277077))) (node (node (lf 122606218043535) (lf 981896879892283468) (lf 130849266532420) (lf 122606218043535)) (node (lf 565315) (lf 9372026953419035902006) (lf 565315) (lf 565315)) (node (lf 1135039063399170220) (lf 630578721601978376) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3350935) (lf 851988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 909811792090529818) (lf 110510650499205)) (node (lf 131404458746023) (lf 6641539521041959993372) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 88519813398536) (lf 131405532717199) (lf 131405532717199)) (node (lf 113643749955258445145505848) (lf 5682236762817187397644) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9346855575561) (lf 810737553593761820) (lf 134148203773988) (lf 9346855575561)) (node (lf 135802505322663) (lf 7379508364282998194206) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 141297310793750) (lf 16711885013) (lf 16711885013)) (node (lf 140204310388959) (lf 675618012786769934) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10404369013426501148682) (lf 1080959575597277230) (lf 130855172161606) (lf 10404369013426501148682)) (node (lf 9298010295745849426076) (lf 8855355984270085161004) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752388292768) (lf 17248993398) (lf 140752388292768) (lf 140752388292768)) (node (lf 3277083) (lf 1062927584633618446) (lf 3277083) (lf 3277083))) (node (node (lf 303139) (lf 1117024657037197347) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 8855392020763685584954) (lf 40136939708425) (lf 40136939708425)) (node (lf 139654084813006) (lf 891787497707831304) (lf 139654084813006) (lf 139654084813006)) (node (lf 3260743) (lf 134148203773972) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033385995) (lf 3359103) (lf 134150754304026) (lf 5033385995)) (node (lf 7583703085) (lf 7527046286976412385308) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 141296639967244) (lf 7583965257) (lf 7583965257)) (node (lf 68727731871803) (lf 675616913275142156) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 792721505079361672) (lf 810734798842003486) (lf 1126030756914511908) (lf 792721505079361672)) (node (lf 8120639529) (lf 8043699237328807100446) (lf 8120639529) (lf 8120639529)) (node (lf 14967070875) (lf 88521021358106) (lf 14967070875) (lf 14967070875)) (node (lf 3195139) (lf 9529753614) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 1144013272338382900) (lf 135255768875116) (lf 1286173)) (node (lf 12819292319) (lf 8855274920576303972398) (lf 12819292319) (lf 12819292319)) (node (lf 8255283307) (lf 141303753916484) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 82466727706644) (lf 3309861) (lf 3309861))) (node (node (lf 819750800968704162) (lf 8043483056850111528976) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 58829040082955) (lf 9298239987019668127816) (lf 58829040082955) (lf 58829040082955)) (node (lf 16846332147) (lf 693629116385280008) (lf 16846332147) (lf 16846332147)) (node (lf 3408207) (lf 693636809342795798) (lf 3408207) (lf 3408207)))) (node (node (node (lf 112711552868493) (lf 819744752043212816) (lf 909811794104107034) (lf 112711552868493)) (node (lf 1378131176279400482) (lf 8043600157037493141532) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 12544308438262711230484) (lf 78073983025166) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727732084845) (lf 9396092940) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10268893331) (lf 810740302842593320) (lf 1062940778772856870) (lf 10268893331)) (node (lf 67624193450035) (lf 7379535391378320605224) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241755165) (lf 141303753916452) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 9530015758) (lf 3178761) (lf 3178761))) (node (node (lf 17044242358287) (lf 954865386523361338) (lf 1098987168514752562) (lf 17044242358287)) (node (lf 1564861) (lf 9298077846437966217268) (lf 1564861) (lf 1564861)) (node (lf 13429788193594314407980) (lf 141303619682408) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440943) (lf 3355738132) (lf 3440943) (lf 3440943))) (node (node (lf 89464347826477860678565896) (lf 9298077826646756917264) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 42336231399437) (lf 9372081009808703979598) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104664576181) (lf 9002758780282980319240) (lf 139104664576181) (lf 139104664576181)) (node (lf 3195235) (lf 747680008495218710) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 10872832132) (lf 3539313) (lf 909809593067536406) (lf 10872832132)) (node (lf 129754989985965) (lf 9371765728147973521432) (lf 129754989985965) (lf 129754989985965)) (node (lf 61028197556239) (lf 630578723279699976) (lf 61028197556239) (lf 61028197556239)) (node (lf 205617131085878) (lf 74773770567688) (lf 205617131085878) (lf 205617131085878))) (node (node (lf 9961593105863934074890) (lf 927831143637172248) (lf 16375513124) (lf 9961593105863934074890)) (node (lf 1499191) (lf 9371927859933582409756) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 10804936724) (lf 1777753) (lf 1777753)) (node (lf 69827243729007) (lf 78069889138702) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1269787) (lf 1080958479508570156) (lf 16778215474) (lf 1269787)) (node (lf 8389107757) (lf 7527082324569524437036) (lf 8389107757) (lf 8389107757)) (node (lf 778329) (lf 13557309514) (lf 778329) (lf 778329)) (node (lf 3211543) (lf 1107963581578117134) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843104910) (lf 1144026466477916236) (lf 9076707920249398837318) (lf 8191210140627843104910)) (node (lf 11953868503918762827842) (lf 8043681238323460374586) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 62129856929839) (lf 639585918440816648) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473729) (lf 16509747220) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110511187435657) (lf 3187075) (lf 91269800181786) (lf 110511187435657)) (node (lf 1071961176731410598) (lf 7526983236581629083676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1071978770998051014) (lf 141296371826696) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 136905775325369) (lf 8781289767206029213708) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 44533509398537) (lf 900809546141335580) (lf 1071965570347876388) (lf 44533509398537)) (node (lf 1107989974287310998) (lf 8043600158137004769310) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1794139) (lf 17248206870) (lf 1794139) (lf 1794139)) (node (lf 9445881518900173848766) (lf 675618016410648590) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 102814874558611) (lf 819754099167117364) (lf 13556842570) (lf 102814874558611)) (node (lf 8523341883) (lf 8855364991469339918380) (lf 8523341883) (lf 8523341883)) (node (lf 1990819) (lf 17247830066) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 1125977980356329486) (lf 3440925) (lf 3440925))) (node (node (lf 29140078370853) (lf 1135039055815114819) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 9371927876426256826426) (lf 57729796874249) (lf 57729796874249)) (node (lf 139654017433774) (lf 1098953083653881864) (lf 139654017433774) (lf 139654017433774)) (node (lf 3490121) (lf 1126008766681628692) (lf 3490121) (lf 3490121)))) (node (node (node (lf 24740957921293) (lf 3473791) (lf 891797393312727066) (lf 24740957921293)) (node (lf 11879702701) (lf 9297933718055750565916) (lf 11879702701) (lf 11879702701)) (node (lf 1745043) (lf 88520215658510) (lf 1745043) (lf 1745043)) (node (lf 13946306040904549089338) (lf 84671790792716) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 29139004497941) (lf 900809546275553310) (lf 111061815083046) (lf 29139004497941)) (node (lf 12416639129) (lf 8855419026968287068190) (lf 12416639129) (lf 12416639129)) (node (lf 14698504347) (lf 1071945232335880218) (lf 14698504347) (lf 14698504347)) (node (lf 3260675) (lf 78072305188878) (lf 3260675) (lf 3260675))) (node (node (lf 33537051025421) (lf 927841589735833654) (lf 137454926381166) (lf 33537051025421)) (node (lf 17114325151) (lf 8855337970971087274030) (lf 17114325151) (lf 17114325151)) (node (lf 8255266891) (lf 141300532576326) (lf 8255266891) (lf 8255266891)) (node (lf 3227943) (lf 84664811470868) (lf 3227943) (lf 3227943))) (node (node (lf 1384489) (lf 8043492064049366286352) (lf 1384489) (lf 1384489)) (node (lf 58829979607051) (lf 9372081006510169096264) (lf 58829979607051) (lf 58829979607051)) (node (lf 2056435) (lf 74771354386440) (lf 2056435) (lf 2056435)) (node (lf 3539285) (lf 693636812966674454) (lf 3539285) (lf 3539285)))) (node (node (node (lf 112711552966797) (lf 927831143100301328) (lf 1098962979259219994) (lf 112711552966797)) (node (lf 31339638579237) (lf 7600896313666168111132) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777863) (lf 88520216346638) (lf 1777863) (lf 1777863)) (node (lf 68727732019261) (lf 135249326424076) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 100615985488019) (lf 918826693899681832) (lf 8707755006783841157158) (lf 100615985488019)) (node (lf 138001394393243) (lf 9297996775047603634216) (lf 138001394393243) (lf 138001394393243)) (node (lf 8523604059) (lf 141298384650278) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 129751902421006) (lf 3244301) (lf 3244301))) (node (node (lf 52228882915343) (lf 1135009371618508858) (lf 1098989367538040882) (lf 52228882915343)) (node (lf 2105535) (lf 8855392017465150701620) (lf 2105535) (lf 2105535)) (node (lf 132507057823949) (lf 1108015261510713452) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195187) (lf 129749620129812) (lf 3195187) (lf 3195187))) (node (node (lf 101166882300070) (lf 6862891440528599253016) (lf 101166882300070) (lf 101166882300070)) (node (lf 59929625468997) (lf 9298239996915272777818) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905641074869) (lf 108860778528776) (lf 136905641074869) (lf 136905641074869)) (node (lf 3342691) (lf 108861718052886) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 22541666230281) (lf 3342709) (lf 9076707893861119770646) (lf 22541666230281)) (node (lf 1062952877965025420) (lf 8855355973274968883224) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100948774286038799349235726) (lf 725164211529007112) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140204444672183) (lf 8707754990291166740488) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113811198713999) (lf 1116982327987077144) (lf 108856349179940) (lf 113811198713999)) (node (lf 30239992635415) (lf 7379454321087469649950) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901705) (lf 111061479538708) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711704186634747998) (lf 1062927584632930318) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 32437539397643) (lf 819750800632234030) (lf 15838576708) (lf 32437539397643)) (node (lf 12685107357) (lf 9371765739143089799212) (lf 12685107357) (lf 12685107357)) (node (lf 1056857) (lf 1319016) (lf 1056857) (lf 1056857)) (node (lf 3375385) (lf 8781541969884674048014) (lf 3375385) (lf 3375385))) (node (node (lf 270365) (lf 1117005968225271886) (lf 9003083075740035301450) (lf 270365)) (node (lf 1630279) (lf 9371846811632964010042) (lf 1630279) (lf 1630279)) (node (lf 61030076637231) (lf 9002650693891923230728) (lf 61030076637231) (lf 61030076637231)) (node (lf 3178821) (lf 111055640870932) (lf 3178821) (lf 3178821)))) (node (node (node (lf 900803498022609028) (lf 3342715) (lf 9076545766473557393434) (lf 900803498022609028)) (node (lf 1071961176664227982) (lf 8855148809891132719132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1071978770998018190) (lf 141296639574028) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9445854497302812229816) (lf 9395404812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849055752) (lf 981874339434151964) (lf 129749620686884) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 7600896314765679738910) (lf 3825655861) (lf 3825655861)) (node (lf 67626341195803) (lf 1157555956185153558) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056889) (lf 9076473702282449567758) (lf 1056889) (lf 1056889))) (node (node (lf 120407194820755) (lf 918833290969448500) (lf 135253487173706) (lf 120407194820755)) (node (lf 4228243487) (lf 9150666019036560490540) (lf 4228243487) (lf 4228243487)) (node (lf 66528037642313) (lf 141304022384690) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 9003083042754686468110) (lf 3408159) (lf 3408159))) (node (node (lf 1315079681447600162) (lf 1144050653250650147) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 118760746303624) (lf 9298276008120105762874) (lf 118760746303624) (lf 118760746303624)) (node (lf 111225898279995991730552880) (lf 82472499068936) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3244363) (lf 134148204068884) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9887652997286160605194) (lf 102265520676922) (lf 1098962979258777626) (lf 9887652997286160605194)) (node (lf 11879686313) (lf 6862999529118679597084) (lf 11879686313) (lf 11879686313)) (node (lf 1990803) (lf 78073982910478) (lf 1990803) (lf 1990803)) (node (lf 139105067032763) (lf 1098955282677268492) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1243022086335823893) (lf 981874339568369694) (lf 134151559610406) (lf 1243022086335823893)) (node (lf 16711622837) (lf 9298239963929923944478) (lf 16711622837) (lf 16711622837)) (node (lf 6241869909) (lf 1318948) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 747675606824828942) (lf 3326211) (lf 3326211))) (node (node (lf 85837127663781805736280076) (lf 1116992774085738550) (lf 108856349327410) (lf 85837127663781805736280076)) (node (lf 516145) (lf 7822239241346715402292) (lf 516145) (lf 516145)) (node (lf 68726792478797) (lf 141300801011786) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424553) (lf 891797393312530452) (lf 3424553) (lf 3424553))) (node (node (lf 57727112241161) (lf 7379508356586416799760) (lf 57727112241161) (lf 57727112241161)) (node (lf 99740291233317385788735498) (lf 9150666036628746534988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528305913909) (lf 1098953083654012936) (lf 66528305913909) (lf 66528305913909)) (node (lf 3375457) (lf 747680004066017302) (lf 3375457) (lf 3375457)))) (node (node (node (lf 918828892453732493) (lf 1134996725959720976) (lf 91262820859940) (lf 918828892453732493)) (node (lf 64324987412517) (lf 9150422815860589019164) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564253847) (lf 1098956383061966862) (lf 14564253847) (lf 14564253847)) (node (lf 114852675792889672658288700) (lf 1062926485121548300) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 1080956280485314600) (lf 1098969576328986662) (lf 1253401)) (node (lf 1126004373065261210) (lf 9150485872852442087464) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8523603999) (lf 1157560355305472038) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 137448483930126) (lf 3293455) (lf 3293455))) (node (node (lf 86440483642843358226989070) (lf 927851485340483656) (lf 134148204068914) (lf 86440483642843358226989070)) (node (lf 2105533) (lf 9298239976024551850036) (lf 2105533) (lf 2105533)) (node (lf 132507057627309) (lf 1126030759531855982) (lf 132507057627309) (lf 132507057627309)) (node (lf 3391797) (lf 91266444738580) (lf 3391797) (lf 3391797))) (node (node (lf 101166882300040) (lf 9297861658262689251352) (lf 101166882300040) (lf 101166882300040)) (node (lf 130305886871693) (lf 9372081016405773746266) (lf 130305886871693) (lf 130305886871693)) (node (lf 134705544077493) (lf 130851011411976) (lf 134705544077493) (lf 134705544077493)) (node (lf 3309929) (lf 130851950936086) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1188989885655154697) (lf 3309943) (lf 10335059994) (lf 1188989885655154697)) (node (lf 91277957943850287122137102) (lf 9372080980121890029592) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717255) (lf 9127075848) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144050661371822262) (lf 1107960283043528712) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 113261375783055) (lf 711654507528044572) (lf 134148203626532) (lf 113261375783055)) (node (lf 65424633159703) (lf 9371720695450234617886) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777865) (lf 141303619682324) (lf 1777865) (lf 1777865)) (node (lf 115457138711701987074490430) (lf 1125977980355641358) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 50029859659787) (lf 927837191689322542) (lf 16778215492) (lf 50029859659787)) (node (lf 16980091061) (lf 9371783753541599313964) (lf 16980091061) (lf 16980091061)) (node (lf 2105567) (lf 15973228654) (lf 2105567) (lf 2105567)) (node (lf 3490073) (lf 909805197034340366) (lf 3490073) (lf 3490073))) (node (node (lf 1319069) (lf 1135023665269669972) (lf 1319069) (lf 1319069)) (node (lf 13893181639) (lf 8043708259921224646714) (lf 13893181639) (lf 13893181639)) (node (lf 140203907735759) (lf 747672307484491784) (lf 140203907735759) (lf 140203907735759)) (node (lf 3293509) (lf 134148203626516) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1812045835) (lf 3441021) (lf 111061009776666) (lf 1812045835)) (node (lf 3288719377) (lf 6862945485923151052828) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 9395511308) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979499) (lf 1098955282677137420) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 97316510998665) (lf 756694358199435294) (lf 137447141605412) (lf 97316510998665)) (node (lf 3825639465) (lf 9150422816960100646942) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608357357895706) (lf 88521021095962) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105593) (lf 693632412504244238) (lf 2105593) (lf 2105593))) (node (node (lf 981871590655615122) (lf 1080962877555081268) (lf 16375513192) (lf 981871590655615122)) (node (lf 12819325103) (lf 9372080991117006307372) (lf 12819325103) (lf 12819325103)) (node (lf 1621361844068098088) (lf 17247830084) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522847) (lf 9224480000436622770190) (lf 3522847) (lf 3522847))) (node (node (lf 1324083581899038754) (lf 5829873768000938803216) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1663051) (lf 9298077857433082495048) (lf 1663051) (lf 1663051)) (node (lf 1153054011731837104) (lf 9076473698983914684424) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 3457357) (lf 1126034055449444372) (lf 3457357) (lf 3457357)))) (node (node (node (lf 86321394720901) (lf 756694357259911184) (lf 1098962979258925082) (lf 86321394720901)) (node (lf 16174686377) (lf 8043591149838238384156) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 10805690382) (lf 48933972254741) (lf 48933972254741)) (node (lf 1144052860663316666) (lf 9395650572) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 30238650343447) (lf 1134996726899245086) (lf 1071947978161668134) (lf 30238650343447)) (node (lf 9150418326558640242840) (lf 7379481348182792060968) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 6241820749) (lf 141300800765988) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 8781397854696597929998) (lf 3482023) (lf 3482023))) (node (node (lf 103364831715482) (lf 1144014369366499382) (lf 134148203774002) (lf 103364831715482)) (node (lf 466993) (lf 8043618184630142189620) (lf 466993) (lf 466993)) (node (lf 68727060930605) (lf 1157559258209747018) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457325) (lf 1071941381091704852) (lf 3457325) (lf 3457325))) (node (node (lf 57728185999397) (lf 8043681215233716191248) (lf 57728185999397) (lf 57728185999397)) (node (lf 14631420107) (lf 9372062994310682837068) (lf 14631420107) (lf 14631420107)) (node (lf 1675405039931916340) (lf 747672309497905160) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3490145) (lf 82470351699990) (lf 3490145) (lf 3490145)))) (node (node (node (lf 25840603766799) (lf 774708756306296856) (lf 1107976775717404708) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 8043699236229295472668) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826967) (lf 88521021014036) (lf 1826967) (lf 1826967)) (node (lf 139105067245757) (lf 9076689873965052117004) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107210772) (lf 783720904101576748) (lf 557106) (lf 84628054252200188107210772)) (node (lf 4094124085) (lf 9298140890235679752232) (lf 4094124085) (lf 4094124085)) (node (lf 14967070879) (lf 2105394) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 78072305303566) (lf 3457297) (lf 3457297))) (node (node (lf 87421577519247) (lf 1117002669690388552) (lf 1108019656671526962) (lf 87421577519247)) (node (lf 1450145) (lf 9371846809433940754486) (lf 1450145) (lf 1450145)) (node (lf 139104127393965) (lf 630578717038575624) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359035) (lf 409620) (lf 3359035) (lf 3359035))) (node (node (lf 59927477723173) (lf 7379454317788934766616) (lf 59927477723173) (lf 59927477723173)) (node (lf 15839371404) (lf 9372081032898448162936) (lf 15839371404) (lf 15839371404)) (node (lf 9150688575524852891828) (lf 74771354501128) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3211631) (lf 82467935895574) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 1204357) (lf 3457393) (lf 1098960780235522070) (lf 1204357)) (node (lf 130304007577741) (lf 9297933715856727310360) (lf 130304007577741) (lf 130304007577741)) (node (lf 43435743043599) (lf 17247535137) (lf 43435743043599) (lf 43435743043599)) (node (lf 205617131094135) (lf 1071931485487251464) (lf 205617131094135) (lf 205617131094135))) (node (node (lf 43433863536651) (lf 900809545872900120) (lf 852004) (lf 43433863536651)) (node (lf 16376070325) (lf 8855419025868775440412) (lf 16376070325) (lf 16376070325)) (node (lf 14966907031) (lf 1318932) (lf 14966907031) (lf 14966907031)) (node (lf 1153060609606910140) (lf 747675606019375118) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 972878685320454294) (lf 918828892922937388) (lf 15972810802) (lf 972878685320454294)) (node (lf 4094074909) (lf 9372080988917983051816) (lf 4094074909) (lf 4094074909)) (node (lf 14966972575) (lf 13288874054) (lf 14966972575) (lf 14966972575)) (node (lf 3293461) (lf 78072305451022) (lf 3293461) (lf 3293461))) (node (node (lf 7010483411371519295630) (lf 1080976068271767587) (lf 134148204068932) (lf 7010483411371519295630)) (node (lf 581699) (lf 9372062982216054931510) (lf 581699) (lf 581699)) (node (lf 1135037413527748780) (lf 639585915219591176) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3375425) (lf 15838576660) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325701) (lf 3473785) (lf 84669374955546) (lf 92919001325701)) (node (lf 131403384938639) (lf 6715326497336932417564) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439662223) (lf 141296371531784) (lf 122609439662223) (lf 122609439662223)) (node (lf 113643749955257345633878072) (lf 78074720927756) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 26939175854093) (lf 819744752848519196) (lf 137447141310500) (lf 26939175854093)) (node (lf 135801968320663) (lf 7822230222052832739358) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 1157516373765963798) (lf 14564368537) (lf 14564368537)) (node (lf 140204310388927) (lf 675618013994729486) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 87421711769747) (lf 1116988376039227438) (lf 134153707094086) (lf 87421711769747)) (node (lf 4228341815) (lf 9150503889449974857772) (lf 4228341815) (lf 4228341815)) (node (lf 194620672196642) (lf 16778535034) (lf 194620672196642) (lf 194620672196642)) (node (lf 3293467) (lf 1071934784022577166) (lf 3293467) (lf 3293467))) (node (node (lf 319523) (lf 1117024659922944112) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 8855419042361449857082) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654084812974) (lf 74773770174472) (lf 139654084812974) (lf 139654084812974)) (node (lf 3293511) (lf 1062958370958917652) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1155085) (lf 3383707) (lf 135250265948186) (lf 1155085)) (node (lf 3288670225) (lf 7822194192156302082076) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 141296640262156) (lf 5436416017) (lf 5436416017)) (node (lf 69827243630651) (lf 7305586270103599759372) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 10403111059) (lf 819744752982736926) (lf 11140481062) (lf 10403111059)) (node (lf 8120639513) (lf 8855355976573503766558) (lf 8120639513) (lf 8120639513)) (node (lf 138003676356811) (lf 141297579491354) (lf 138003676356811) (lf 138003676356811)) (node (lf 3219847) (lf 78068681310222) (lf 3219847) (lf 3219847))) (node (node (lf 15944730714125) (lf 837769597188259894) (lf 137454792163436) (lf 15944730714125)) (node (lf 17114325175) (lf 9297996778346138517550) (lf 17114325175) (lf 17114325175)) (node (lf 7315742795) (lf 137449758998596) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 891795194289242132) (lf 3326245) (lf 3326245))) (node (node (lf 95668787273890) (lf 6198817656675055681552) (lf 95668787273890) (lf 95668787273890)) (node (lf 58829979639883) (lf 9372026963314640552008) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007283) (lf 747672307484622856) (lf 2007283) (lf 2007283)) (node (lf 3457359) (lf 693636810550755350) (lf 3457359) (lf 3457359)))) (node (node (node (lf 95118293049477) (lf 837759150552727568) (lf 9224281848650087874586) (lf 95118293049477)) (node (lf 1378133375302656034) (lf 9371765730346996776988) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 102762974726248130400518164) (lf 88520216051726) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732084829) (lf 129751768203276) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 100615985504407) (lf 819747502097350696) (lf 1098969576328691750) (lf 100615985504407)) (node (lf 67624193450011) (lf 8043618178033072422952) (lf 67624193450011) (lf 67624193450011)) (node (lf 8389369885) (lf 141304022384676) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 108861181181966) (lf 3211529) (lf 3211529))) (node (node (lf 34636696870935) (lf 981886984287633466) (lf 111057654333490) (lf 34636696870935)) (node (lf 1564857) (lf 9371864822732938641460) (lf 1564857) (lf 1564857)) (node (lf 13429734148749316948012) (lf 141303753916520) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3457327) (lf 4563697684) (lf 3457327) (lf 3457327))) (node (node (lf 97318121824393) (lf 9372026932528314974224) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551710733) (lf 9298239993616737894484) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028069) (lf 9076545756577952743432) (lf 139104933028069) (lf 139104933028069)) (node (lf 3228003) (lf 8781397859094644441110) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 9463472261) (lf 3178869) (lf 82470351962134) (lf 9463472261)) (node (lf 129754184654988) (lf 7379535382582227583000) (lf 129754184654988) (lf 129754184654988)) (node (lf 61028197523471) (lf 1157502079175065608) (lf 61028197523471) (lf 61028197523471)) (node (lf 140204444672243) (lf 1062924286098440200) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 9961593105864873598986) (lf 954852741401444376) (lf 16509747236) (lf 9961593105864873598986)) (node (lf 31339772796967) (lf 9372026939125384740892) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385289) (lf 17247387668) (lf 5973385289) (lf 5973385289)) (node (lf 69827243728991) (lf 891790796242714638) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 17044376608779) (lf 1116987276527599660) (lf 13288128580) (lf 17044376608779)) (node (lf 8389107741) (lf 7822230229749414133804) (lf 8389107741) (lf 8389107741)) (node (lf 778321) (lf 13557047370) (lf 778321) (lf 778321)) (node (lf 3277079) (lf 1125977980356034574) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843072142) (lf 954876381639639118) (lf 9003083073541012045894) (lf 8191210140627843072142)) (node (lf 1459208065542299714) (lf 8855337977568157040698) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 69826572574799) (lf 7305550239107557474312) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506497) (lf 16778215444) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110512261177481) (lf 3219847) (lf 747682205102555162) (lf 110512261177481)) (node (lf 1071953480082833550) (lf 7600770212876601507868) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 999912930287337614) (lf 1157559253780561928) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641107641) (lf 693631310173995020) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 82208726765350394861289480) (lf 918823944650850332) (lf 1098987168514752548) (lf 82208726765350394861289480)) (node (lf 1107986675685179542) (lf 9371765731446508404766) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 51133398212635) (lf 88520752775190) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105473) (lf 8707538820807587446798) (lf 2105473) (lf 2105473))) (node (node (lf 120407060603027) (lf 837768497676632116) (lf 129755928952906) (lf 120407060603027)) (node (lf 4228309039) (lf 9298086849239174463532) (lf 4228309039) (lf 4228309039)) (node (lf 16242213026) (lf 141303082745906) (lf 16242213026) (lf 16242213026)) (node (lf 3473693) (lf 9003074035555431710734) (lf 3473693) (lf 3473693))) (node (node (lf 10773132750418941878306) (lf 1144046257687216240) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 99135754527527676485877768) (lf 9150666026733141884986) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1974385) (lf 1107960283042840584) (lf 1974385) (lf 1974385)) (node (lf 3539273) (lf 1062960569982205972) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42333143965709) (lf 3506559) (lf 909811792090644506) (lf 42333143965709)) (node (lf 11879702697) (lf 6862972507520915324956) (lf 11879702697) (lf 11879702697)) (node (lf 14698586259) (lf 141296773791758) (lf 14698586259) (lf 14698586259)) (node (lf 140204713140467) (lf 693631315408535564) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 46731190542357) (lf 918823944785068062) (lf 11140923430) (lf 46731190542357)) (node (lf 16711622839) (lf 9150566932148176764958) (lf 16711622839) (lf 16711622839)) (node (lf 16846119067) (lf 1157562553523453978) (lf 16846119067) (lf 16846119067)) (node (lf 3285391) (lf 1071934784022020110) (lf 3285391) (lf 3285391))) (node (node (lf 51129237069837) (lf 954863187500105782) (lf 135256305746036) (lf 51129237069837)) (node (lf 9371806279240076607646) (lf 9371846805035894243374) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1941613) (lf 1126008769299300422) (lf 1941613) (lf 1941613)) (node (lf 3260711) (lf 747682203089190932) (lf 3260711) (lf 3260711))) (node (node (lf 26940786663461) (lf 7379454313390888255504) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918146) (lf 8855365009061525962828) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2007157) (lf 891787497707962376) (lf 2007157) (lf 2007157)) (node (lf 3359067) (lf 8707556839604143472662) (lf 3359067) (lf 3359067)))) (node (node (node (lf 774704907479523460) (lf 954852740864573456) (lf 9224434971037418749978) (lf 774704907479523460)) (node (lf 33538661834789) (lf 7822257242551085383708) (lf 33538661834789) (lf 33538661834789)) (node (lf 2023641) (lf 141296774479886) (lf 2023641) (lf 2023641)) (node (lf 68727329366109) (lf 137448349712396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 927833893154439208) (lf 9002902911963730853926) (lf 12282159251)) (node (lf 138001528610971) (lf 9371783751342576058408) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376087583) (lf 91270270189606) (lf 6376087583) (lf 6376087583)) (node (lf 3293453) (lf 130851414065166) (lf 3293453) (lf 3293453))) (node (node (lf 52231030431771) (lf 1135009369000796218) (lf 1107996566926999602) (lf 52231030431771)) (node (lf 1548473) (lf 9150539922645040398388) (lf 1548473) (lf 1548473)) (node (lf 132507057823917) (lf 1126029660020228204) (lf 132507057823917) (lf 132507057823917)) (node (lf 3277107) (lf 130849265975316) (lf 3277107) (lf 3277107))) (node (node (lf 96768366002312) (lf 7379400274593406222360) (lf 96768366002312) (lf 96768366002312)) (node (lf 59928551661581) (lf 9372026973210245202010) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664461525) (lf 111059801817096) (lf 139104664461525) (lf 139104664461525)) (node (lf 3178857) (lf 111060741341206) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 40133852274697) (lf 3211639) (lf 1071939182069088278) (lf 40133852274697)) (node (lf 1433647) (lf 9298077831044803428376) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 88519813136392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130743) (lf 1062924286098735112) (lf 16712130743) (lf 16712130743))) (node (node (lf 113811198828687) (lf 1134996726496591896) (lf 111055640870948) (lf 113811198828687)) (node (lf 65424633258023) (lf 8043537107742221467678) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973286937) (lf 6979592212) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634747966) (lf 1071934784021889038) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 50029725442059) (lf 837765199141748782) (lf 15972810820) (lf 50029725442059)) (node (lf 16980091067) (lf 7379535393577343860780) (lf 16980091067) (lf 16980091067)) (node (lf 1056849) (lf 2105448) (lf 1056849) (lf 1056849)) (node (lf 3408153) (lf 9002902898769591320590) (lf 3408153) (lf 3408153))) (node (node (lf 270361) (lf 1144027565989544014) (lf 9224444004624952574026) (lf 270361)) (node (lf 1468216364308684866) (lf 8043699252721969889338) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 69826438094895) (lf 675614712372822024) (lf 69826438094895) (lf 69826438094895)) (node (lf 3195205) (lf 6979731476) (lf 3195205) (lf 3195205)))) (node (node (node (lf 900812294115631236) (lf 3375485) (lf 10335174682) (lf 900812294115631236)) (node (lf 1450033) (lf 9150296715071022415900) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 1157507577001721868) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410315055288) (lf 76969169551372) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 79724190736521) (lf 981870486714081308) (lf 130849266532388) (lf 79724190736521)) (node (lf 3825655849) (lf 7822257243650597011486) (lf 3825655849) (lf 3825655849)) (node (lf 67626072629275) (lf 1157559254720086038) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056881) (lf 9224047654872394416142) (lf 1056881) (lf 1056881))) (node (node (lf 120409073901723) (lf 927840490224205876) (lf 137452510462026) (lf 120409073901723)) (node (lf 8523341871) (lf 9298239971626505338924) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642281) (lf 141300532297796) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 9076870019049658892302) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 1144050655733727352) (lf 1368103) (lf 1368103)) (node (lf 13490503816) (lf 9372062984415078187066) (lf 13490503816) (lf 13490503816)) (node (lf 111225898279994892218925104) (lf 675614714251886600) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3293515) (lf 135247849914388) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9887797112474236461066) (lf 734170311808974864) (lf 909811792090791962) (lf 9887797112474236461066)) (node (lf 11879686289) (lf 7379508363183486566428) (lf 11879686289) (lf 11879686289)) (node (lf 16309248147) (lf 141296773922830) (lf 16309248147) (lf 16309248147)) (node (lf 140204578660539) (lf 91268860657676) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1243039680132481045) (lf 981871586225709086) (lf 135251071254566) (lf 1243039680132481045)) (node (lf 12416524441) (lf 9372026940224896368670) (lf 12416524441) (lf 12416524441)) (node (lf 6241869901) (lf 2105380) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 7305658328797149446158) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736230924) (lf 1135007172595253302) (lf 111055641018418) (lf 85837127663781805736230924)) (node (lf 1056831) (lf 9371765743541136310324) (lf 1056831) (lf 1056831)) (node (lf 68726792478765) (lf 1157554860163170378) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522857) (lf 909811792090447892) (lf 3522857) (lf 3522857))) (node (node (lf 26940786647049) (lf 9371765723749927010320) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416455883) (lf 9298239989218691383372) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727329169461) (lf 1107960283042971656) (lf 68727329169461) (lf 68727329169461)) (node (lf 3408225) (lf 10066624534) (lf 3408225) (lf 3408225)))) (node (node (node (lf 918828892453707908) (lf 734172511369134104) (lf 91264028819492) (lf 918828892453707908)) (node (lf 64324987412501) (lf 9297996768450533867548) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577667223) (lf 1157559254183215118) (lf 16577667223) (lf 16577667223)) (node (lf 114852675792889672121417788) (lf 1098955282677383180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 13745439023113) (lf 1116985077504344104) (lf 1107976775717945382) (lf 13745439023113)) (node (lf 137451571470490) (lf 9298059825442386935848) (lf 137451571470490) (lf 137451571470490)) (node (lf 1827035) (lf 1125991177113255974) (lf 1827035) (lf 1827035)) (node (lf 3375377) (lf 78069889384462) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550798358) (lf 954873083104755784) (lf 1099008059235991602) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 9372026952319524274228) (lf 1515697) (lf 1515697)) (node (lf 139104127590605) (lf 1157562559563251828) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424565) (lf 1071947978161569812) (lf 3424565) (lf 3424565))) (node (node (lf 1417261) (lf 6862900447727854010392) (lf 1417261) (lf 1417261)) (node (lf 15839371466) (lf 9298276037806919712880) (lf 15839371466) (lf 15839371466)) (node (lf 9298276040563618513108) (lf 134149546344456) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3342697) (lf 134150485868566) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1188989886728896521) (lf 3375481) (lf 84665751076890) (lf 1188989886728896521)) (node (lf 97318524477583) (lf 6198817663272125448220) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 10805641224) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440393833) (lf 1125974681821446152) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 927837191354318991) (lf 756694358065217564) (lf 6979878948) (lf 927837191354318991)) (node (lf 93694038668630720082395158) (lf 6862972508620426952734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2040025) (lf 137449758998548) (lf 2040025) (lf 2040025)) (node (lf 140204578889967) (lf 5682272792713718054926) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 50031738740763) (lf 954858789453594670) (lf 111063962566726) (lf 50031738740763)) (node (lf 12684992669) (lf 7527172396562072010796) (lf 12684992669) (lf 12684992669)) (node (lf 1826977) (lf 17248927854) (lf 1826977) (lf 1826977)) (node (lf 3522841) (lf 8707773007988211138574) (lf 3522841) (lf 3522841))) (node (node (lf 1319065) (lf 1080983768276009050) (lf 1319065) (lf 1319065)) (node (lf 13826064583) (lf 8855364999165921312826) (lf 13826064583) (lf 13826064583)) (node (lf 140203907735727) (lf 9126969352) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342661) (lf 135247849472020) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033271307) (lf 3473789) (lf 10335617050) (lf 5033271307)) (node (lf 7583703087) (lf 7379454319987958022172) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 10805673996) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979483) (lf 1107962482066096140) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 720655664502898824) (lf 774708756708950046) (lf 1071986461069115428) (lf 720655664502898824)) (node (lf 3825639449) (lf 9297996769550045495326) (lf 3825639449) (lf 3825639449)) (node (lf 12765696388745191309338) (lf 10335035418) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2105585) (lf 693632414920163342) (lf 2105585) (lf 2105585))) (node (node (lf 981886983952629915) (lf 1080962874132160564) (lf 16509747304) (lf 981886983952629915)) (node (lf 12819325087) (lf 7379508373079091216430) (lf 12819325087) (lf 12819325087)) (node (lf 1621357445551554600) (lf 141303082745924) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3178789) (lf 82465788182548) (lf 3178789) (lf 3178789))) (node (node (lf 1324087979945549858) (lf 6862891436130552741904) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 50033081294923) (lf 8855365006862502707272) (lf 50033081294923) (lf 50033081294923)) (node (lf 140753663541424) (lf 84671522357256) (lf 140753663541424) (lf 140753663541424)) (node (lf 3490125) (lf 693636808403271702) (lf 3490125) (lf 3490125)))) (node (node (node (lf 112709673787525) (lf 774708755769425936) (lf 891797395594592282) (lf 112709673787525)) (node (lf 16174686353) (lf 8855247889082935050268) (lf 16174686353) (lf 16174686353)) (node (lf 51132995510293) (lf 9530515470) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135045111048782010) (lf 9395798028) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 152834129723415) (lf 1144003926154002462) (lf 1107976775717503014) (lf 152834129723415)) (node (lf 1531963) (lf 7379508369780556333096) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 17247830052) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 9002758783581515202574) (lf 3514795) (lf 3514795))) (node (node (lf 846764701413228684) (lf 900822190994817082) (lf 909835981346619442) (lf 846764701413228684)) (node (lf 1056825) (lf 7822320306140008218676) (lf 1056825) (lf 1056825)) (node (lf 62129722466349) (lf 1157560357721391178) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506477) (lf 1098962979258581012) (lf 3506477) (lf 3506477))) (node (node (lf 57727112224777) (lf 9150485859658302554128) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 9372081008709192351820) (lf 1679437) (lf 1679437)) (node (lf 1675407238955171892) (lf 7305658325498614562824) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3514795) (lf 91269531746326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 43432789811215) (lf 783715955561054232) (lf 409636) (lf 43432789811215)) (node (lf 93091568025198314593222676) (lf 8855355975473992138780) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2023623) (lf 141297579147284) (lf 2023623) (lf 2023623)) (node (lf 139105067180221) (lf 1107962482066784268) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054252200188107210760) (lf 810742501865848876) (lf 13288128562) (lf 84628054252200188107210760)) (node (lf 4094124077) (lf 9371927866530652176424) (lf 4094124077) (lf 4094124077)) (node (lf 1827023) (lf 557089) (lf 1827023) (lf 1827023)) (node (lf 3490065) (lf 1062927584633176078) (lf 3490065) (lf 3490065))) (node (node (lf 105014032031887) (lf 1135017068199903304) (lf 909835981346619460) (lf 105014032031887)) (node (lf 2105521) (lf 9371864823832450269238) (lf 2105521) (lf 2105521)) (node (lf 1135039063399366860) (lf 6124949611188743929864) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3391803) (lf 557076) (lf 3391803) (lf 3391803))) (node (node (lf 59926403915789) (lf 7822176175558769311768) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 88520082333708) (lf 1695823) (lf 1695823)) (node (lf 9298262528114529304756) (lf 891787497708077064) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3244399) (lf 909809593067388950) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 1335429) (lf 3482023) (lf 1107967979624480790) (lf 1335429)) (node (lf 130304812884109) (lf 7379508360984463310872) (lf 130304812884109) (lf 130304812884109)) (node (lf 61029271330891) (lf 141300800765985) (lf 61029271330891) (lf 61029271330891)) (node (lf 1684415537923153974) (lf 1098953083654127624) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 43433863667727) (lf 900803493190197272) (lf 15838576676) (lf 43433863667727)) (node (lf 16376103093) (lf 9150566931048665137180) (lf 16376103093) (lf 16376103093)) (node (lf 16577716375) (lf 1056788) (lf 16577716375) (lf 16577716375)) (node (lf 1153060609204256956) (lf 9529622542) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 7969822190145161576584) (lf 927836092177694764) (lf 16375513138) (lf 7969822190145161576584)) (node (lf 8389107765) (lf 8855220876281263800364) (lf 8389107765) (lf 8389107765)) (node (lf 17114587295) (lf 17248600134) (lf 17114587295) (lf 17114587295)) (node (lf 3326229) (lf 1062927584633323534) (lf 3326229) (lf 3326229))) (node (node (lf 8191075032088930599054) (lf 1080976068271767619) (lf 135247849914436) (lf 8191075032088930599054)) (node (lf 614467) (lf 9372080996614564446262) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 639585916293333000) (lf 1957999) (lf 1957999)) (node (lf 3408193) (lf 15972810772) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187370117) (lf 3506553) (lf 1062934181702828058) (lf 110511187370117)) (node (lf 131404458745999) (lf 6862900449926877265948) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 891801246032773128) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775554777) (lf 639588117464072204) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 26939175854089) (lf 837759151358033948) (lf 909835981346619428) (lf 26939175854089)) (node (lf 855785096552431766) (lf 8043591150937750011934) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16711885001) (lf 10066599958) (lf 16711885001) (lf 16711885001)) (node (lf 9445881521099733975230) (lf 7305586271203111387150) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 102815008792731) (lf 1135002774548742190) (lf 135253218738246) (lf 102815008792731)) (node (lf 4228341807) (lf 9298077842039919706156) (lf 4228341807) (lf 4228341807)) (node (lf 1990885) (lf 17249026170) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 1098956382189453326) (lf 3375389) (lf 3375389))) (node (node (lf 417827) (lf 1135039055815114787) (lf 417827) (lf 417827)) (node (lf 57729796874309) (lf 9150566947541339553850) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957436039342) (lf 1062924286098046984) (lf 131957436039342) (lf 131957436039342)) (node (lf 3342663) (lf 1071965570347876372) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42333143932939) (lf 3408255) (lf 137449289236506) (lf 42333143932939)) (node (lf 7583703081) (lf 8043555121041219354652) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 1157554856002420748) (lf 7583965201) (lf 7583965201)) (node (lf 69827243499579) (lf 9076473701182937939980) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1237139) (lf 837759151492251678) (lf 11140628518) (lf 1237139)) (node (lf 12416639157) (lf 8043708244528061857822) (lf 12416639157) (lf 12416639157)) (node (lf 122610245001371) (lf 1157536165243994138) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227907) (lf 78069889269774) (lf 3227907) (lf 3227907))) (node (node (lf 33537051025429) (lf 900819991971561526) (lf 134156391448686) (lf 33537051025429)) (node (lf 12819226783) (lf 9371783754641110941742) (lf 12819226783) (lf 12819226783)) (node (lf 8255299691) (lf 141304022384708) (lf 8255299691) (lf 8255299691)) (node (lf 3162407) (lf 1098960780235292692) (lf 3162407) (lf 3162407))) (node (node (lf 100066833784994) (lf 6862900443329807499280) (lf 100066833784994) (lf 100066833784994)) (node (lf 50033081278475) (lf 9298276015816687157320) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846348531) (lf 9127100424) (lf 16846348531) (lf 16846348531)) (node (lf 3391829) (lf 7305604289999667413014) (lf 3391829) (lf 3391829)))) (node (node (node (lf 112710479093893) (lf 900809545336029200) (lf 1062934181703385114) (lf 112710479093893)) (node (lf 1378133375436873762) (lf 7379535384781250838556) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 16443449557) (lf 141296774184974) (lf 16443449557) (lf 16443449557)) (node (lf 68727732084797) (lf 130851279847436) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10671562903) (lf 837761900606865448) (lf 1107976775717650470) (lf 10671562903)) (node (lf 67623924949019) (lf 8855274917277769089064) (lf 67623924949019) (lf 67623924949019)) (node (lf 1826911) (lf 11141390374) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 111060204470286) (lf 3326217) (lf 3326217))) (node (node (lf 52228882915351) (lf 1080966176089964602) (lf 1062960569982206002) (lf 52228882915351)) (node (lf 1564849) (lf 7822347327737772490804) (lf 1564849) (lf 1564849)) (node (lf 13429788191944845393964) (lf 137449758998632) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3506479) (lf 108856349065236) (lf 3506479) (lf 3506479))) (node (node (lf 101716168335497) (lf 9372080975723843518480) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 9372026969911710318676) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104933028053) (lf 9127215112) (lf 139104933028053) (lf 139104933028053)) (node (lf 3260771) (lf 10066739222) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 9396355205) (lf 3277173) (lf 7453376400973216923670) (lf 9396355205)) (node (lf 1062952877965025420) (lf 8043618169236979400728) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61029271330831) (lf 725157614459142152) (lf 61029271330831) (lf 61029271330831)) (node (lf 136905775538359) (lf 1125974681821151240) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 96217938927759) (lf 981874339165716504) (lf 16778215460) (lf 96217938927759)) (node (lf 34638307680295) (lf 9372080982320913285148) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901717) (lf 10805084180) (lf 8120901717) (lf 8120901717)) (node (lf 69827243663423) (lf 909805195020632078) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 32437673631771) (lf 1135001675037114412) (lf 13556596804) (lf 32437673631771)) (node (lf 12685107381) (lf 8855247897879028072492) (lf 12685107381) (lf 12685107381)) (node (lf 761945) (lf 17248632906) (lf 761945) (lf 761945)) (node (lf 3293463) (lf 891790798524825614) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 981897979403911246) (lf 8781713139655863271498) (lf 1318945)) (node (lf 1459212463588810818) (lf 9150485882748046737466) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 69826572574767) (lf 639585920856735752) (lf 69826572574767) (lf 69826572574767)) (node (lf 3522881) (lf 4563812372) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110512261243017) (lf 3244411) (lf 7305658335394219212826) (lf 110512261243017)) (node (lf 1071961176731410574) (lf 7822131141761518780444) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1071970524325265550) (lf 1157562552315494408) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153058410315284696) (lf 76968230027276) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 82209907429036952849072140) (lf 927831143905607708) (lf 1071967769371164708) (lf 82209907429036952849072140)) (node (lf 1107989974220062870) (lf 7379535385880762466334) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 67626206978075) (lf 141297310908438) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056895) (lf 8781325797102559870990) (lf 1056895) (lf 1056895))) (node (node (lf 120409073885339) (lf 900818892459933748) (lf 130855440597066) (lf 120409073885339)) (node (lf 4228309023) (lf 9298113870836938735660) (lf 4228309023) (lf 4228309023)) (node (lf 16443613413) (lf 141303619682354) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 9076861011850404134926) (lf 3490077) (lf 3490077))) (node (node (lf 1315075283132653602) (lf 1135043453861691427) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 99135754527527676485861384) (lf 9298239979323086733370) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856946281) (lf 675614713312362504) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162443) (lf 129749620686868) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217707533) (lf 3539327) (lf 84669375070234) (lf 42334217707533)) (node (lf 11879702673) (lf 7379481341585722294300) (lf 11879702673) (lf 11879702673)) (node (lf 1990875) (lf 1157507577135939598) (lf 1990875) (lf 1990875)) (node (lf 140204713140443) (lf 9395535884) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 46732801155093) (lf 927831144039825438) (lf 129753513033766) (lf 46732801155093)) (node (lf 12416622761) (lf 9298140884738121613342) (lf 12416622761) (lf 12416622761)) (node (lf 138003407790235) (lf 141298384551972) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293443) (lf 1098956382188896270) (lf 3293443) (lf 3293443))) (node (node (lf 85835946946058649289785356) (lf 981884785264377910) (lf 137455329034356) (lf 85835946946058649289785356)) (node (lf 516157) (lf 8855355985369596788782) (lf 516157) (lf 516157)) (node (lf 68727060930667) (lf 1157562556476244038) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 10334978068) (lf 3309863) (lf 3309863))) (node (node (lf 22542605918217) (lf 7527046280379342618640) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 9298086866831360507980) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867093) (lf 74773770305544) (lf 68727597867093) (lf 68727597867093)) (node (lf 3391835) (lf 9002704744784033169430) (lf 3391835) (lf 3391835)))) (node (node (node (lf 918820095555379332) (lf 981874338628845584) (lf 9224443978236673507354) (lf 918820095555379332)) (node (lf 64325524299827) (lf 8043618171436002656284) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777815) (lf 1062938032275816462) (lf 1777815) (lf 1777815)) (node (lf 114852675792889672658419804) (lf 909804095509250060) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282224791) (lf 954855490918711336) (lf 8781559997477323096102) (lf 12282224791)) (node (lf 104466222637210) (lf 7822320299542938452008) (lf 104466222637210) (lf 104466222637210)) (node (lf 8523604047) (lf 141298385092646) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 134149948997646) (lf 3211535) (lf 3211535))) (node (node (lf 52228882882575) (lf 1144016570873266234) (lf 129749620686898) (lf 52228882882575)) (node (lf 1548465) (lf 9298113875234985246772) (lf 1548465) (lf 1548465)) (node (lf 139104396091597) (lf 1157562559026380908) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309875) (lf 11140382740) (lf 3309875) (lf 3309875))) (node (node (lf 101166412513416) (lf 7526974227183351070744) (lf 101166412513416) (lf 101166412513416)) (node (lf 100344827939109294114947084) (lf 9298276025712291807322) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664461493) (lf 9127657480) (lf 139104664461493) (lf 139104664461493)) (node (lf 3211625) (lf 10067181590) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 40134926016521) (lf 3252619) (lf 1107967979624923158) (lf 40134926016521)) (node (lf 61026049777679) (lf 9298239960631389061144) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929432590) (lf 141296371269640) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114783987) (lf 1071931485487693832) (lf 17114783987) (lf 17114783987))) (node (node (lf 95668115996815) (lf 1144003925751349272) (lf 6979731492) (lf 95668115996815)) (node (lf 65424633258007) (lf 6862963501421172195358) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901657) (lf 17247830036) (lf 8120901657) (lf 8120901657)) (node (lf 115457138711704186634616894) (lf 1098956382188765198) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 50031738724379) (lf 900815593925050414) (lf 16375513156) (lf 50031738724379)) (node (lf 12685058221) (lf 8043618180232095678508) (lf 12685058221) (lf 12685058221)) (node (lf 106390194915959185433296928) (lf 15839010924) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424537) (lf 9076689875064563744782) (lf 3424537) (lf 3424537))) (node (node (lf 270353) (lf 1080980469741125716) (lf 1099009158747635816) (lf 270353)) (node (lf 179225227747394) (lf 8855355991966666555450) (lf 179225227747394) (lf 179225227747394)) (node (lf 13503584177088541573166) (lf 693629111150739464) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 3227973) (lf 129749620244500) (lf 3227973) (lf 3227973)))) (node (node (node (lf 900812294652502148) (lf 3391869) (lf 10335322138) (lf 900812294652502148)) (node (lf 3288719405) (lf 9297870667660967264284) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 747674506507853836) (lf 5436465225) (lf 5436465225)) (node (lf 1153058410180837560) (lf 891789696731086860) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 97316511015053) (lf 1116982328255512604) (lf 134148204068900) (lf 97316511015053)) (node (lf 3825655833) (lf 8043618172535514284062) (lf 3825655833) (lf 3825655833)) (node (lf 12765696389844770185290) (lf 1157560354231730198) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2105599) (lf 693632410356760590) (lf 2105599) (lf 2105599))) (node (node (lf 120409073868947) (lf 954862087988478004) (lf 15838576744) (lf 120409073868947)) (node (lf 8523341855) (lf 9372026947921477763116) (lf 8523341855) (lf 8523341855)) (node (lf 62129453998121) (lf 111061479538756) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 9076897040647423164430) (lf 3473695) (lf 3473695))) (node (node (lf 30239724216359) (lf 1144052854756982908) (lf 30239724216359) (lf 30239724216359)) (node (lf 118760746303624) (lf 9372080998813587701818) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507192107185) (lf 7305586267904576503816) (lf 132507192107185) (lf 132507192107185)) (node (lf 3342667) (lf 1099008059235991572) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9887797121270329483274) (lf 734172510832263184) (lf 84669375217690) (lf 9887797121270329483274)) (node (lf 16174686381) (lf 7527082315773431414812) (lf 16174686381) (lf 16174686381)) (node (lf 133055538430098) (lf 747686058359308302) (lf 133055538430098) (lf 133055538430098)) (node (lf 1144052860663513306) (lf 7305658327697637818380) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1243039680132513813) (lf 1080953531370700830) (lf 137450094542886) (lf 1243039680132513813)) (node (lf 16711622825) (lf 9372080983420424912926) (lf 16711622825) (lf 16711622825)) (node (lf 8389369947) (lf 17247387684) (lf 8389369947) (lf 8389369947)) (node (lf 3416479) (lf 7453232281387094294542) (lf 3416479) (lf 3416479))) (node (node (lf 103914386186381) (lf 1144014369366392867) (lf 6979878962) (lf 103914386186381)) (node (lf 499769) (lf 7379535397975390371892) (lf 499769) (lf 499769)) (node (lf 59930564993069) (lf 1157555959674814538) (lf 59930564993069) (lf 59930564993069)) (node (lf 3375405) (lf 84669374873620) (lf 3375405) (lf 3375405))) (node (node (lf 57727649128485) (lf 8043618164838932889616) (lf 57727649128485) (lf 57727649128485)) (node (lf 13826097355) (lf 9372026965513663807564) (lf 13826097355) (lf 13826097355)) (node (lf 1675407239156768852) (lf 91268592222216) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3440993) (lf 82466727821334) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1171471) (lf 734173610880778264) (lf 1071947978161569828) (lf 1171471)) (node (lf 64325524299813) (lf 9371783744745506291740) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827015) (lf 1107974028549603342) (lf 1827015) (lf 1827015)) (node (lf 114852675792886373586534460) (lf 1107962482066341900) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 31337759301653) (lf 1134999476013858856) (lf 9003083055948826001446) (lf 31337759301653)) (node (lf 137451705688218) (lf 9371846801737359360040) (lf 137451705688218) (lf 137451705688218)) (node (lf 14967070927) (lf 409633) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 891790796242960398) (lf 3408145) (lf 3408145))) (node (node (lf 86441664369572614550798350) (lf 981894680869027912) (lf 1108015258624950322) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 9372080995515052818484) (lf 1515681) (lf 1515681)) (node (lf 139104127590573) (lf 1157562559697469558) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359031) (lf 1098969576328445972) (lf 3359031) (lf 3359031))) (node (node (lf 26941055082509) (lf 7379409281792660979736) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758972044) (lf 9372063014101892137072) (lf 13758972044) (lf 13758972044)) (node (lf 9298276040563618513076) (lf 135249057988616) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3178861) (lf 135249997512726) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1188989886728962057) (lf 3408249) (lf 84666959036442) (lf 1188989886728962057)) (node (lf 131403519221927) (lf 6346391615862070296604) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491851) (lf 9127862280) (lf 131406606491851) (lf 131406606491851)) (node (lf 66528306077753) (lf 9224434961141814099976) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 113261375897743) (lf 774708756574732316) (lf 129749620391972) (lf 113261375897743)) (node (lf 93696104730989123407757334) (lf 8043564129339985739806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777817) (lf 141304022384660) (lf 1777817) (lf 1777817)) (node (lf 140204578824415) (lf 6124994650483552600078) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 50031738707979) (lf 981880387217866798) (lf 13288407110) (lf 50031738707979)) (node (lf 16980091053) (lf 9371846803936382615596) (lf 16980091053) (lf 16980091053)) (node (lf 2105561) (lf 16375881844) (lf 2105561) (lf 2105561)) (node (lf 3195163) (lf 9002920913168100835342) (lf 3195163) (lf 3195163))) (node (node (lf 1319057) (lf 1135026963804553306) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 9371873833230728282170) (lf 1646665) (lf 1646665)) (node (lf 132507191861423) (lf 74770146295816) (lf 132507191861423) (lf 132507191861423)) (node (lf 3162439) (lf 6979878932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1812062219) (lf 3506557) (lf 129752707727386) (lf 1812062219)) (node (lf 3288703017) (lf 8043537106642709839900) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 17248124940) (lf 7583965261) (lf 7583965261)) (node (lf 69827377979451) (lf 6124994649384040972300) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 792721505079378060) (lf 783715955963707422) (lf 1099008059235991588) (lf 792721505079378060)) (node (lf 8120639541) (lf 9371783745845017919518) (lf 8120639541) (lf 8120639541)) (node (lf 14967070923) (lf 10805788698) (lf 14967070923) (lf 14967070923)) (node (lf 3162371) (lf 9002704740385986658318) (lf 3162371) (lf 3162371))) (node (node (lf 981886983818403986) (lf 1116991674574110772) (lf 16778215528) (lf 981886983818403986)) (node (lf 17114325179) (lf 7600896323561772761134) (lf 17114325179) (lf 17114325179)) (node (lf 1621361843598065704) (lf 141303216980036) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3195173) (lf 747680004065902612) (lf 3195173) (lf 3195173))) (node (node (lf 1324087980348203042) (lf 7379400270195359711248) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 58829174317131) (lf 9371873840927309676616) (lf 58829174317131) (lf 58829174317131)) (node (lf 140753663525040) (lf 693629113969360904) (lf 140753663525040) (lf 140753663525040)) (node (lf 3539277) (lf 6125012669280108625942) (lf 3539277) (lf 3539277)))) (node (node (node (lf 95118293082253) (lf 783715955024183312) (lf 8707755000186771390490) (lf 95118293082253)) (node (lf 32439284441139) (lf 6863008536317934354460) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 17248141326) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144052310303523002) (lf 108861046964236) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 152835740336151) (lf 774711505823563816) (lf 909818389160558630) (lf 152835740336151)) (node (lf 67624059232307) (lf 7822230227550390878248) (lf 67624059232307) (lf 67624059232307)) (node (lf 6241820701) (lf 141303082745892) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 9076545759876487626766) (lf 3547567) (lf 3547567))) (node (node (lf 103364831715468) (lf 918836589504331834) (lf 108858631045170) (lf 103364831715468)) (node (lf 1056817) (lf 7822338320538517733428) (lf 1056817) (lf 1056817)) (node (lf 68726792233005) (lf 1157562556744679498) (lf 68726792233005) (lf 68726792233005)) (node (lf 3522861) (lf 91262015537172) (lf 3522861) (lf 3522861))) (node (node (lf 57727649128457) (lf 9298059812248247402512) (lf 57727649128457) (lf 57727649128457)) (node (lf 51132458688581) (lf 9298239990318203011150) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028083) (lf 747672311913824264) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539297) (lf 747680004871340054) (lf 3539297) (lf 3539297)))) (node (node (node (lf 43433863553039) (lf 810737553325326360) (lf 557092) (lf 43433863553039)) (node (lf 12617973941) (lf 9298077833243826683932) (lf 12617973941) (lf 12617973941)) (node (lf 1630359) (lf 10804822036) (lf 1630359) (lf 1630359)) (node (lf 1153060609606975724) (lf 675618010907705358) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84628054252200188107194376) (lf 819749701120606252) (lf 13556596786) (lf 84628054252200188107194376)) (node (lf 4094124061) (lf 9298239969427482083368) (lf 4094124061) (lf 4094124061)) (node (lf 2089183) (lf 1318980) (lf 2089183) (lf 2089183)) (node (lf 3522833) (lf 1071934784022134798) (lf 3522833) (lf 3522833))) (node (node (lf 122606218076303) (lf 1144024267454660680) (lf 1107996566926999620) (lf 122606218076303)) (node (lf 2105505) (lf 9371873831031705026614) (lf 2105505) (lf 2105505)) (node (lf 1135039063399366828) (lf 76974940848136) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3473723) (lf 13288128532) (lf 3473723) (lf 3473723))) (node (node (lf 59927477723149) (lf 7379472332187444281368) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535523139655) (lf 88520216551438) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298276040562678857908) (lf 909801896485994504) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3285391) (lf 82470351814678) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 1335443) (lf 3506545) (lf 891795194289618966) (lf 1335443)) (node (lf 103365905588364) (lf 7822230218754297856024) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232104534031) (lf 137449759055994) (lf 52232104534031) (lf 52232104534031)) (node (lf 205616728432694) (lf 1107960283043086344) (lf 205616728432694) (lf 205616728432694))) (node (node (lf 9961593097067841052682) (lf 918823944382414872) (lf 15972810788) (lf 9961593097067841052682)) (node (lf 134153036562613) (lf 9298140883638609985564) (lf 134153036562613) (lf 134153036562613)) (node (lf 1108007568620961942) (lf 2105364) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 2089087) (lf 78068681179150) (lf 2089087) (lf 2089087))) (node (node (lf 972878685320454280) (lf 954857689941966892) (lf 16509747250) (lf 972878685320454280)) (node (lf 4094009373) (lf 6862999537914772619308) (lf 4094009373) (lf 4094009373)) (node (lf 778333) (lf 13556596769) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 1071934784022282254) (lf 3162391) (lf 3162391))) (node (node (lf 8191210140627843104918) (lf 1117004868713644108) (lf 137447141605444) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 7600959380553625829434) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826572574827) (lf 78074452492296) (lf 69826572574827) (lf 69826572574827)) (node (lf 3440961) (lf 16375513108) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92919001391241) (lf 3539321) (lf 1098962979258662938) (lf 92919001391241)) (node (lf 855780697969049742) (lf 7379409283991684235292) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131406606491791) (lf 1157533965012746248) (lf 131406606491791) (lf 131406606491791)) (node (lf 136905775554745) (lf 639588119879991308) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 44531361882121) (lf 837755297094647836) (lf 108858631045156) (lf 44531361882121)) (node (lf 1107989974287311014) (lf 6863008537417445982238) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564270233) (lf 10805755926) (lf 14564270233) (lf 14564270233)) (node (lf 9445881521099197104318) (lf 7453160223793056235534) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 120407194837147) (lf 1144009973803499566) (lf 137452242026566) (lf 120407194837147)) (node (lf 4228341791) (lf 9371864818334892130348) (lf 4228341791) (lf 4228341791)) (node (lf 1876131) (lf 10805084210) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 1107963581578412046) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 1135039058432458864) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 9298140900131284402234) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144046262788145326) (lf 1071931485487005704) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3424585) (lf 1098987168514752532) (lf 3424585) (lf 3424585)))) (node (node (node (lf 42334217674763) (lf 3441023) (lf 84666959151130) (lf 42334217674763)) (node (lf 7583703057) (lf 8855211860285916020764) (lf 7583703057) (lf 7583703057)) (node (lf 1794261) (lf 1098966829160628236) (lf 1794261) (lf 1794261)) (node (lf 13946297033705294348346) (lf 9224047653772882788364) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 1269907) (lf 837756396606275614) (lf 108862791794726) (lf 1269907)) (node (lf 12416639145) (lf 8043735266125826129950) (lf 12416639145) (lf 12416639145)) (node (lf 16846119115) (lf 88521021653018) (lf 16846119115) (lf 16846119115)) (node (lf 3252619) (lf 909805195020763150) (lf 3252619) (lf 3252619))) (node (node (lf 51129237069845) (lf 918834390481076278) (lf 135255903092846) (lf 51129237069845)) (node (lf 17114325167) (lf 7600959373956556062766) (lf 17114325167) (lf 17114325167)) (node (lf 7449960523) (lf 1157536168196784198) (lf 7449960523) (lf 7449960523)) (node (lf 3211559) (lf 1107967979624251412) (lf 3211559) (lf 3211559))) (node (node (lf 100067236438178) (lf 7379409277394614468624) (lf 100067236438178) (lf 100067236438178)) (node (lf 58829174300683) (lf 9372062992111659581512) (lf 58829174300683) (lf 58829174300683)) (node (lf 2023667) (lf 74770146426888) (lf 2023667) (lf 2023667)) (node (lf 3424597) (lf 7453178242589612261398) (lf 3424597) (lf 3424597)))) (node (node (node (lf 112711552835717) (lf 918823943845543952) (lf 1071941381092343834) (lf 112711552835717)) (node (lf 1482805) (lf 7527109337371195686940) (lf 1482805) (lf 1482805)) (node (lf 16376332501) (lf 891801246435426318) (lf 16376332501) (lf 16376332501)) (node (lf 68727732019293) (lf 134149814779916) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282175639) (lf 900812295390167080) (lf 891803992664358950) (lf 12282175639)) (node (lf 11585104751533025091610) (lf 9150422822457658785832) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 6376087631) (lf 17248337958) (lf 6376087631) (lf 6376087631)) (node (lf 3178765) (lf 9530310670) (lf 3178765) (lf 3178765))) (node (node (lf 34636696870927) (lf 1116994973108994106) (lf 1071967769371164722) (lf 34636696870927)) (node (lf 1564833) (lf 8043735278220454035508) (lf 1564833) (lf 1564833)) (node (lf 139104396091621) (lf 141304022384744) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162419) (lf 6979616788) (lf 3162419) (lf 3162419))) (node (node (lf 828759099802173576) (lf 5829873772398985314328) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 44535388872717) (lf 9372081013107238862932) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028021) (lf 9127362568) (lf 139104933028021) (lf 139104933028021)) (node (lf 3309923) (lf 10066886678) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1122313) (lf 3309941) (lf 891795196571336726) (lf 1122313)) (node (lf 129754989961356) (lf 7527172385566955733016) (lf 129754989961356) (lf 129754989961356)) (node (lf 100949364644900102929465414) (lf 141296371138568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114800375) (lf 891787499989942280) (lf 17114800375) (lf 17114800375))) (node (node (lf 113810124972175) (lf 1080953530968047640) (lf 4563812388) (lf 113810124972175)) (node (lf 34638307680279) (lf 6862945487022662680606) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973385241) (lf 17247535124) (lf 5973385241) (lf 5973385241)) (node (lf 69826975227967) (lf 78072305057806) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50029859676187) (lf 810743601377476654) (lf 852036) (lf 50029859676187)) (node (lf 12685107373) (lf 8855256905078282829868) (lf 12685107373) (lf 12685107373)) (node (lf 761937) (lf 852001) (lf 761937) (lf 761937)) (node (lf 3326231) (lf 8707754993589701623822) (lf 3326231) (lf 3326231))) (node (node (lf 270367) (lf 1080977171206242382) (lf 9224434997425697816650) (lf 270367)) (node (lf 1459212463857246274) (lf 9298059835337991585850) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 62129856700463) (lf 8707502788712033533960) (lf 62129856700463) (lf 62129856700463)) (node (lf 3547567) (lf 108856349179924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 756688309946753156) (lf 3309947) (lf 8781397861293667696666) (lf 756688309946753156)) (node (lf 8781505959783715618958) (lf 8043492070646436053020) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770998050958) (lf 88520081440780) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153058410315284664) (lf 747674506507747340) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 82209907429036952849072136) (lf 954852741669879836) (lf 1098989367538040868) (lf 82209907429036952849072136)) (node (lf 1515577) (lf 7527109338470707314718) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 88520752922646) (lf 52232909840411) (lf 52232909840411)) (node (lf 1056893) (lf 9002686725987477143566) (lf 1056893) (lf 1056893))) (node (node (lf 102815008776339) (lf 900818886352986164) (lf 134153975529546) (lf 102815008776339)) (node (lf 8523341879) (lf 8855419034664868462636) (lf 8523341879) (lf 8523341879)) (node (lf 16376496357) (lf 141303753916466) (lf 16376496357) (lf 16376496357)) (node (lf 3359007) (lf 9224434964440348983310) (lf 3359007) (lf 3359007))) (node (node (lf 1315079681179164706) (lf 1135043456478969976) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14497161414) (lf 9372026955618059157562) (lf 14497161414) (lf 14497161414)) (node (lf 111225898279995991998988336) (lf 6124994647185017716744) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3195211) (lf 130849266532372) (lf 3195211) (lf 3195211)))) (node (node (node (lf 42334217805837) (lf 100066497421366) (lf 1062934181702942746) (lf 42334217805837)) (node (lf 16174686383) (lf 8043564128240474112028) (lf 16174686383) (lf 16174686383)) (node (lf 1794195) (lf 88520215789582) (lf 1794195) (lf 1794195)) (node (lf 140204713140411) (lf 1062926485121433612) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 46732801187861) (lf 954852741804097566) (lf 130853024677926) (lf 46732801187861)) (node (lf 12416622745) (lf 9371927861033094037534) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331803290) (lf 294945) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3318163) (lf 91268994875406) (lf 3318163) (lf 3318163))) (node (node (lf 85837127663781805736280084) (lf 1080963977066709046) (lf 137455463252086) (lf 85837127663781805736280084)) (node (lf 516153) (lf 9372026949020989390894) (lf 516153) (lf 516153)) (node (lf 62129722712109) (lf 111061479784522) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326247) (lf 84665750994964) (lf 3326247) (lf 3326247))) (node (node (lf 57727112241189) (lf 8855211853688846254096) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291233316286277107722) (lf 8855419052257054507084) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727597867061) (lf 1071931485487136776) (lf 68727597867061) (lf 68727597867061)) (node (lf 3318163) (lf 9076491721079005593622) (lf 3318163) (lf 3318163)))) (node (node (node (lf 918828891648401540) (lf 1116982327450206224) (lf 11140382756) (lf 918828891648401540)) (node (lf 29140480991253) (lf 8855274910680699322396) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577667271) (lf 1098966829294845966) (lf 16577667271) (lf 16577667271)) (node (lf 114852675792889672658419772) (lf 76972793675788) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 819742003801809042) (lf 981877088682983464) (lf 1071947978162110502) (lf 819742003801809042)) (node (lf 137451705696443) (lf 8855337967672552390696) (lf 137451705696443) (lf 137451705696443)) (node (lf 6375989279) (lf 1157559255793827878) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 135249460641806) (lf 3244303) (lf 3244303))) (node (node (lf 52231030431767) (lf 918844286085726280) (lf 130849266532402) (lf 52231030431767)) (node (lf 1548449) (lf 9371900851529957670964) (lf 1548449) (lf 1548449)) (node (lf 139104396091565) (lf 1157559260625666158) (lf 139104396091565) (lf 139104396091565)) (node (lf 3326259) (lf 91262820859924) (lf 3326259) (lf 3326259))) (node (node (lf 828759099802173576) (lf 8043483061248158040088) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 100344827939109294114897932) (lf 9372063002007264231514) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664330421) (lf 129751499767816) (lf 139104664330421) (lf 139104664330421)) (node (lf 3260777) (lf 129752439291926) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 40134926082057) (lf 3277175) (lf 9224480004834669281302) (lf 40134926082057)) (node (lf 11142328850567662002190) (lf 9372026936926361485336) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 122609439695047) (lf 1157516372826439688) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114783927) (lf 1098953083654569992) (lf 17114783927) (lf 17114783927))) (node (node (lf 113260302041231) (lf 734173611149213724) (lf 129749620244516) (lf 113260302041231)) (node (lf 65425170161703) (lf 8043555122140730982430) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777877) (lf 141303082745876) (lf 1777877) (lf 1777877)) (node (lf 115457138711704186097745982) (lf 1107963581577723918) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 32437673615371) (lf 918829992434565166) (lf 16509747268) (lf 32437673615371)) (node (lf 12685058205) (lf 8855274919476792344620) (lf 12685058205) (lf 12685058205)) (node (lf 1827033) (lf 17248911468) (lf 1827033) (lf 1827033)) (node (lf 3473689) (lf 9224263827654508593166) (lf 3473689) (lf 3473689))) (node (node (lf 1319071) (lf 1117009266760155220) (lf 9224444023316650246252) (lf 1319071)) (node (lf 179225630400578) (lf 9150503897146556252218) (lf 179225630400578) (lf 179225630400578)) (node (lf 13503521126143666798638) (lf 74769206771720) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3260741) (lf 130849266090004) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1006739467) (lf 3416479) (lf 108861986488346) (lf 1006739467)) (node (lf 3288719401) (lf 9371657643955939688476) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 747674512614801420) (lf 7583965263) (lf 7583965263)) (node (lf 2056315) (lf 76972793430028) (lf 2056315) (lf 2056315))) (node (node (lf 97316511015049) (lf 1134996726765027356) (lf 135247849914404) (lf 97316511015049)) (node (lf 8120639543) (lf 8855274911780210950174) (lf 8120639543) (lf 8120639543)) (node (lf 12765696389844770185242) (lf 1125988427595989014) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 2105597) (lf 84671925010446) (lf 2105597) (lf 2105597))) (node (node (lf 837756402579759250) (lf 981883685752750132) (lf 15972810856) (lf 837756402579759250)) (node (lf 12819325111) (lf 9298276000423524368428) (lf 12819325111) (lf 12819325111)) (node (lf 66527500509225) (lf 141300800766020) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490079) (lf 9224470993237368012814) (lf 3490079) (lf 3490079))) (node (node (lf 10846928735012546469922) (lf 7379382255796850196496) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14497161352) (lf 8855355999663247949896) (lf 14497161352) (lf 14497161352)) (node (lf 140753663541484) (lf 675614717875765256) (lf 140753663541484) (lf 140753663541484)) (node (lf 3391821) (lf 1108016358136594452) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9887797121271134789642) (lf 734173610343907344) (lf 1062934181703090202) (lf 9887797121271134789642)) (node (lf 11879653521) (lf 7822230220953321111580) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 9529729038) (lf 1744981) (lf 1744981)) (node (lf 1144052860663513274) (lf 9076545758776975998988) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1237015) (lf 1116982328389730334) (lf 91266444836902) (lf 1237015)) (node (lf 16711622809) (lf 8855211866882985787432) (lf 16711622809) (lf 16711622809)) (node (lf 6241869853) (lf 10805084196) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 747675610448707598) (lf 3449251) (lf 3449251))) (node (node (lf 87971467575436) (lf 1144014371850010678) (lf 129749620391986) (lf 87971467575436)) (node (lf 499761) (lf 7822257255745224917044) (lf 499761) (lf 499761)) (node (lf 68727060930637) (lf 1098989370558283850) (lf 68727060930637) (lf 68727060930637)) (node (lf 3391789) (lf 1062934181702746132) (lf 3391789) (lf 3391789))) (node (node (lf 31338833158153) (lf 7822320286348798918672) (lf 31338833158153) (lf 31338833158153)) (node (lf 14631403723) (lf 9298276018015710412876) (lf 14631403723) (lf 14631403723)) (node (lf 1675407239156768820) (lf 747672308289945608) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 3473761) (lf 82467935780886) (lf 3473761) (lf 3473761)))) (node (node (node (lf 17043571204107) (lf 756694357796782104) (lf 1098969576328445988) (lf 17043571204107)) (node (lf 64324987297813) (lf 8043681221830785957916) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023647) (lf 141297310679060) (lf 2023647) (lf 2023647)) (node (lf 139105067245805) (lf 909804095509397516) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 48929945329673) (lf 1144006675268616232) (lf 9224443984833743274022) (lf 48929945329673)) (node (lf 1548349) (lf 8855355982071061905448) (lf 1548349) (lf 1548349)) (node (lf 17114587355) (lf 1318962) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 909805195020877838) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550765582) (lf 1080973872671359048) (lf 1126030756914511922) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 8043618185729653817398) (lf 2105529) (lf 2105529)) (node (lf 130307497500845) (lf 630578715964833800) (lf 130307497500845) (lf 130307497500845)) (node (lf 3522871) (lf 1107976775717404692) (lf 3522871) (lf 3522871))) (node (node (lf 33538124849165) (lf 8043492068447412797464) (lf 33538124849165) (lf 33538124849165)) (node (lf 129756131049612) (lf 9372081028500401651824) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298276040563618382004) (lf 137448081276936) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3244397) (lf 137449020801046) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 92918464454789) (lf 3424633) (lf 891797393312612378) (lf 92918464454789)) (node (lf 131403519221903) (lf 6420178592157042720796) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439694991) (lf 17248092168) (lf 122609439694991) (lf 122609439694991)) (node (lf 113643749955258445950812216) (lf 9003083039456151584776) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187857) (lf 783715955829489692) (lf 130849266237476) (lf 1187857)) (node (lf 135802102669479) (lf 6862999530218191224862) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564368585) (lf 88520752660502) (lf 14564368585) (lf 14564368585)) (node (lf 140204578824383) (lf 82472901722126) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10404369013426366930954) (lf 1080959579020197934) (lf 129755660517446) (lf 10404369013426366930954)) (node (lf 16980091037) (lf 7600977387255553949740) (lf 16980091037) (lf 16980091037)) (node (lf 1777825) (lf 17248977012) (lf 1777825) (lf 1777825)) (node (lf 3244315) (lf 9224281842053018107918) (lf 3244315) (lf 3244315))) (node (node (lf 1335331) (lf 1144034163059310682) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 8043735281518988918842) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203773255855) (lf 74771354255368) (lf 140203773255855) (lf 140203773255855)) (node (lf 3211591) (lf 130849266237460) (lf 3211591) (lf 3211591)))) (node (node (node (lf 5033287691) (lf 3539325) (lf 130852219371546) (lf 5033287691)) (node (lf 3288702993) (lf 6862963500321660567580) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 88520081833996) (lf 5436448785) (lf 5436448785)) (node (lf 68727732002875) (lf 82472767504396) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 792721505079378056) (lf 810737553727979550) (lf 1126029657402867748) (lf 792721505079378056)) (node (lf 3825541145) (lf 8043681222930297585694) (lf 3825541145) (lf 3825541145)) (node (lf 16846151899) (lf 17248239642) (lf 16846151899) (lf 16846151899)) (node (lf 3187075) (lf 747675606019506190) (lf 3187075) (lf 3187075))) (node (node (lf 981886983952621714) (lf 1135006073083625524) (lf 130857722298476) (lf 981886983952621714)) (node (lf 12819292335) (lf 8043618181331607306286) (lf 12819292335) (lf 12819292335)) (node (lf 7449976939) (lf 141303619682372) (lf 7449976939) (lf 7449976939)) (node (lf 3260709) (lf 10066509844) (lf 3260709) (lf 3260709))) (node (node (lf 100617059377319) (lf 7822122127965194256400) (lf 100617059377319) (lf 100617059377319)) (node (lf 43435877294091) (lf 9150539933640156676168) (lf 43435877294091) (lf 43435877294091)) (node (lf 16577896691) (lf 7305604282303086018568) (lf 16577896691) (lf 16577896691)) (node (lf 3359055) (lf 84672461881366) (lf 3359055) (lf 3359055)))) (node (node (node (lf 112710479126669) (lf 810737552788455440) (lf 9002902905366661087258) (lf 112710479126669)) (node (lf 11289668611578937106466) (lf 7379517370382741323804) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 64327135043605) (lf 88520215904270) (lf 64327135043605) (lf 64327135043605)) (node (lf 2072701) (lf 111060070252556) (lf 2072701) (lf 2072701))) (node (node (lf 152835740385303) (lf 783718705078321192) (lf 91266444984358) (lf 152835740385303)) (node (lf 67624059232283) (lf 9371765736944066543656) (lf 67624059232283) (lf 67624059232283)) (node (lf 8389369933) (lf 141303619682340) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 9529868302) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 927843788759089210) (lf 1071965570347876402) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 8855355988668131672116) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 13429788193594314408012) (lf 141303082745960) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359023) (lf 294932) (lf 3359023) (lf 3359023))) (node (node (lf 89464347826477860678582280) (lf 8855355968876922372112) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928551710789) (lf 9372026966613175435342) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664576213) (lf 8781397851398063046664) (lf 139104664576213) (lf 139104664576213)) (node (lf 3162467) (lf 747680006079299606) (lf 3162467) (lf 3162467)))) (node (node (node (lf 25840603750411) (lf 819744752580083736) (lf 13288128548) (lf 25840603750411)) (node (lf 134153036562613) (lf 8043708243428550230044) (lf 134153036562613) (lf 134153036562613)) (node (lf 2023575) (lf 17247272980) (lf 2023575) (lf 2023575)) (node (lf 9445872513900345131196) (lf 693632409685622798) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 828750302635278472) (lf 837764099630121004) (lf 852018) (lf 828750302635278472)) (node (lf 8389107771) (lf 9372026945722454507560) (lf 8389107771) (lf 8389107771)) (node (lf 1826975) (lf 2105412) (lf 1826975) (lf 1826975)) (node (lf 3178773) (lf 1098956382189010958) (lf 3178773) (lf 3178773))) (node (node (lf 122608365592731) (lf 954875282128011340) (lf 129749620686916) (lf 122608365592731)) (node (lf 9445588753034933305504) (lf 9371900852629469298742) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1080994217999302828) (lf 630578717978099720) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3506491) (lf 13556596756) (lf 3506491) (lf 3506491))) (node (node (lf 11068532865974057410572) (lf 7527046284777389129752) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 52232104534087) (lf 10805583892) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023543) (lf 74773770420232) (lf 2023543) (lf 2023543)) (node (lf 3309935) (lf 1062931982679687190) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p37425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111412381950d722e0c355837d0809282635b86b5170a0c2c27186bb1702111412381950d722e0c355837d0b9a1234202c623103a207c36a86d70e4e1bdc3ea8151015a1454084816900ea4924555416f8a3a0edc35a86bb17021ae45c192730a662b7c35b8b850d564a1c016802b1412274c0c98495088a05bc5bd84df0aae49d402180b10dea1be437d86d50db21b6c3db87d7100e0fb428a85af080a46645be52758d6a1aec5c086b7170a155c9388c45009649d20b7c6b50d762e0435c8b8324e614cc56f802b13a600b4504928b250e49c40b783f8a4eb498c531416f8d6a1aec5c084450d722e0c24a81930d6e2e1402180b10dea1bdc37c86d50dae1b6439387570e2a1e243eb80fb02de298c0348b110ab20c240ff416f81ae1adc35a8b850d5614641be836909c60c2c28a815106be05bc0848187155549ce93886b50d722e0c35d8b810d6e2e144ab928f0ab2155c5888b7b24ea49cc1fc804300c201a44e98a63032a091c271830b25021bd436a872702a2054c9418495141211245729284a4eb1ad435c8b830a3a0df41bb82c3251649d2939c6b50d722e0c5bf848d0d6e2e142e686bb17024a3c2ab8b7b0ab22c4493886ab06f60dc4311881f0dae1bdc948927313a6091c9408210a5231ad435c8b8316fe123435b8b850b9a1aac311881f0dae1bdc35d8b81251e155c5bd8559162249c494383f92503010c03089d3032a4a02947d2711abd4a368e2879ca5170b041618adf005a2822944c5cb08cd4a1e122824715be00ac4e952858a3a0df41bb8106a507042493886b50d722e0c35d8b810d6e2e14355851d06fa0dc423381590b96298c311927b0286207c2ac85570dae2c445bd86f707f201844e9824725031114058527f848e11142d9527d860a19d293dc30b09c6188c33a9279903a49de41b8834a4eb041c504527386fa0dec03080c08da711843e2881c8357336c69c86d303551e663a087438f9e1e62369c7430da60e3a938c6b512ae49ac937c52d24db170c295471b8dba1c6a935c6b50d722e0c35b8b8506ee0dc41438b5324d3173c66f8c9904de34b2933c38b0f23148c3c8926590521f7a931c37d06e205728fec5c923f949861c2803f0799497e35d86b70af54976177813ea4b705e409c52598a3a002c1db52578e8a1b8641486e0a3fb1adc35a8655099647b23a7c74f23fa0e5292ac0c70011494e13b81b0a4a31ad42808520a49f0cac158835ea46b48cc91a4a49a49e0bfc17d8a48a49f28fc1848a72a49b0d7c31092290f0d492e9138152a463146435a9230a4930da428c8188a48f04a40045245862e490e0cc8158a44714549118462a48306640958158a47f0664188833706fd46861b98363234131062e0852a987f30fc620837ea47b171415445bd8d7616f263ecc7f18fa0dfa91dc3d3085548e63c2835ea46f16b42cb5235838e079a90fd21f06bd48ce0d381e6a463168c2184f7785223dda917c6dd0fb948b60df82a4a4571ab43588b00a4531b5c40f52278a2a1c9c41b87d2a44b20dc3ab52238fa61f1641b87c48fb31b6c3ec8514a443145c21547bb8fb61eea90fc7831083210c420470990561c223b8c8370ee11c7e40a871ea43b0b9487c521b84a20c5410347738336041428e837e84f709ec39488210ee548662e2852aa42f0c5413f40ff833603fa0c1c1970305485667c8cf706fd339e6728ce706fd484e19b82ec990f320c643837e820b066c0825211832e0cec0c1477990861de234cc6ad09da1a62907c6ad0d31483635784e306be054c3c2920b906e1c9a904c6b30b62481e1af8803100a1e22400c837100120b640a882c8f7f210c3df47f590521fd2902c74703711f863f0852295cf1d2c385c7fd0e152b96004800b07f12b8635d86b915ce2b842988ae4a3cf171c8f347a38f9e1e8a901d1dd0e892efe35c851d0b96119c22f8bbe8da71b4c3cd52018da61d3a8ffc74f072e47f636987a48e3b0584090808b0e3a1bb641586eca3f7068c3cf476b8f461f3c3a646cb8ed61b2c364c6c9000147e635d86b50b411ec640a87b0a3ef00e48fac38f0d7f1e4435f86bd8d7a00028f0c1a323c147ce29f8522a3e31b4c3a151ef86ee0dc414051bd800246f40d846ff90521bfa08fc0390286047a0dec1a303791d1e291874710561f820dec215037947b635b86b50b9247ae8e58656a3d3068c14991d18a46474413251e78d721ad41bb83690c3211fc15251e5828603528f1d1ab0ed132d61488cb4a3c30a4c13247e58fca148a8efc76723bb20a439d51dba3ae474429151d984fa17d28ebc27104c51b9e41486e6a3ab0e142a186c6a35f46bc3d851d38a46098c8e8c7e5239f1ff43b546c5902a1b128e6c0b30131472e1b8836905d91ece3e787b2a3930fcc57b46c7879e1ec436391c78d8a00028d9d1b30f611ebe8da87aea38b20a43c851c3870a148a8e0c1bd0d871b0c3a346cf8a461f9c366c6cf0d9a00028dfc001237b1cec41486bca37701040fd83e30286015a8dcc3970f3f1e7c361c6c30d831b0400051b78fc246d6415879ea35b46b468251b38d8e46c63f18522a35f20543f151ad880234328d5c82b0e8d46a60d18ce6a34f073c66951a5834606f212fc1a504bd09860d28260a3470dec1b491a1834e089a8cfc441048a14d42d8519d86f60ddc8cdc1bf03d1466628e8399075d) (ReplayFast.packedGroup 6 0x43c1f38a1701b205bc36a8ccb247a195236ac6b70d6a1aec5fb837106d218dc32092828147009406b86b50d7614741be8377020a1ad435d80a3088e2f940658c7a81471ad435d83690a32009406b837d030e2b4c1b88165021a2ebc2238be507ce285c06580a30c6e0bc21f3c02501ae49ca082c103142d028e35b86b50d762fdc18584e303221c9c35c8bf50d560df41bd85cd091a19c441a8839107a1b5436b86db0e261f4c3e3872d0a2a118c69583e716fe0f4c5ef8439086a278c5e180c116f600a40078aff142e0b0407e40258d761ad435b8bf70d722fd418580250daa20d427186ab0146152c940867481471c9c1fc89d30e4e0dec1b880a3020a3112051c7270d761ad41bd8371009e028a082c20d164d029610683f7164e274a051c20d1669009635a86bb03221c9c35c8bf50a3a0df41bd8713004a285c24a82c301f6003c06089e300260edc5e140258a3a0df41bb81030d6a1aec3c286b717ee0c2c0c886b917ea1aac07280e715a605bc15b832d06be1ad435d802516e61cc40c887270d722fd428e837d06f60ddc08380a313c602f45c18075192a310c0a1817081471c9c35d86b5048608fc57f921b166900963c287310e261adc35a86bb17ee0c2c0c887270d722fd4355837d06f60af43bb8a17004a14242488bc324e603940738ad302de0cb41af817700ea02f44f180a50d761ad428e837706a2090c0518aff02ee00b456980e50209029635a86bb0d722fd40128491178614243898777142e0af43c287310d6e2fdc18581910e4e1aac61980e501ce2b4c0b7832d06be05dc12180a515fe00b460540258d6a1aec35c8bf50e261ddc50b82bd0d6e2fdc2e7881d13561aac28e837d06ee188c0838103004a03840044b83804e00a466e4025804a008c66e4777857a064424a80c901f11c9e35b86b50d762fdc35c8bf500861ddc50b8193092a0b0c5048b730e4e4a543938bd90d6a1aec5c18ad30eee285c0c989ab06fa0dc40ac8109248e4a640048baf106604ac19386df17d61cbc2758172a5331adc35a86bb17ee1ae45fa8a0916e6173c1828bd913561aac9238009175e04ac5f584d50c8219c2393c6b70d6a1aec5fb86b917ea28245b985cf17b22e0c5698777142e0b0c24a804313561aac1bb836901ae03640b782a90bfe187c40e86d50e4e4a6c545925525314a6e0c984e3019234aa94cc37d06e2056294bc3f313a535060c98d40a51f0d7c07d87870e2b208438a528b86fa0dec04880be97b30dec1bb800b03e22f62918c27d10012f66005877724612e0e3bb86bb0d6a26ac1bd837706d24a2c5c182a901d20024005925903e22f625c1c6b50d7626ac28e8b830012002c23d83b10bfa2f0a5c1c3690a320df49458b8305464a3a948c5c70c314a2e5c186b50d7626ac945800900164a4294aca8b09c60324695895901f14a4e3c3835ea5230dec1bb81f103894a3e0638186a517031c28c837d06d203140c3412386fa0dc4091815897071ad435d8b83251626ac062800897071ad435d86b717ee1ae45fa8a0916e6173c5c186b50d7626ac945800914121ae435b84490bed4a2e3bb837b06ee002c0f39231a4b22f622d3c6bb0d6a48c42d35287832603f405892858e2a208437b4777a4e60314942429d904e0a7436e8776a50b49d435d86b513560022941c2f1175d1dd64218774a5030ddc1b8927d8b96173c1408b72a4eb14741be83770016041a939c37d06ee147408152718322043c2759227a44e0542935c82524931f6c38c4d2d99fe34141cf8d12996b14d465a4d2b8616054a677c5cf24f9309e15e86228bfb309c2fe8d33074634e25c1cd2d19de0ddc1b48cb3054a2e0a66ec6bb0d6a33742988d2a99bb1aec35a8cdd178546be6ad87d09abf145437cc71510421f5236cc6d90df1356e421872e9a8303f44ac81529a5f182466ac769102720ac4094c978342069466a4c278bfa0e9c6134b278d761adc35a8b27192e2fda695c53715fd2f56581853117a933c66a083df1ab533762998af4996b00546144c978ab62ce2593c6bb0d6a2c9a613c3a11a912f6635d86b90d6a2fd450b8aff178614dc5eac01718512d8e6978cb519e12c9e2ab855d1669274e4e986b50d762f5435b8bdb16c615643a98b2696c7274c6958cdd0d6a28245b1826f192d2e161c78799035d2e0e148816e97031b7437e4b7f86f61ad44e986b717b61aec5ea837104222c9c2ac8d1696fb46dc29148018d721adc2e185f48eaf20043ab4b7b86fa0dec01580c096f30a9c149816e96a71e441c747df8fbe148a588c03b0a4646bc1e64a638d6e1aec4aa858093a7274c68f86bb0d6e14b42bd4a0986ee0dc413e49d38d721ad45ec86b717b60ddc1b885cb0b9e0a1c5b149598e4e20dc38948038db2200a4aac37b06e2081a3a9c37b06e208222fecc2718460e7c61445f78bfa14942fb4405801600220d5c6dd0ea505be93585cb1412115c35a86bb17021ae45c1816f16f214c4248927112aa1adc5c289591abe15642ab8b1116f60fe4021806100d2274c531840505820af40d54a098d6a2dfc93886b50d6e2e1435d8b8102de2de45be8b7b07f2010c35c8b830a620ddc1b88d5f0ab22c44030806913a6298c50482bd04fa2d4a5bec557070e34ea56fc5c30be52aae061800882df05bc007851d076d101635b86b5170a0c2c27186bb1702)) (q (ReplayFast.packedGroup 6 0x1c6618286af046a157492787850e311eae0ca804b09c2054a3d4c191060e01240a9472f86de0db402f80c08e331abc26d85d30ce91be613882771f1d0a06161849502db145437c80f882b3127408141058f5228dc0b680750d6e1ad44da802506fa0dc4082800f016600244f28281032a091c22280af151a1bcc0ac9247024604ac4218109176a2b545f8872f064e13ac0ba4105820a0ddc1b886b50d6e14742338be70d722fe438c86b50d6e0df41bb851d020e2864082846717ce28dc4da83711856326406580f3151a32cc55581588f531adc35a926305022a323a7c5c50cad0a0608286b70d6a14741bb837108ce2f9c54480cf050111763a781ba82db04140b6845d18e50eb610383f50b0105b60b681050d6e1ad435c8bf9004a14741bd837706e20a1c3d48b750a662c0c0f8802d1512119c50c80cd17cd05b61d6816c8f5304146b08cdb0d6e1ad41bb8371103d05b601286b70d6a2f2422086b917f212440b683910a620eac3d487db104a0414355837706e20a1c22e8c2716e90eb635b86b517920df41bd800f017e279405083ac8e331744140c28116e90eb635a86b706fa0ddc28e81071432041435c8bf9004a004c1d68c2b0e32303a0b6c6b50d6e0dec1be816d017e285c4f243ad892a111412381950a62004c05883ad0dfb1bf43c787aa82db1adc35a86b917f2009428e816d0a620ebc5e44a89820a1adc35a837706e232641438c7f16ea09c46454a75819613746a0416d82da298e28e83ae903f3254143827716e905b600781050d6e1ad435c8bf9004a1aac5e48441092205b450c8d6118d6352464a8719075a1ea43ed8807103e16c48cf82471606009c4f2481f8d6e1ad428c8585081610c45f04719820a1adc35a851d08be298a0b6c16d01ae1adc35a86b917f22f24248800f0d56064c16180fb0e321f6c412862308bb041435b86b50d722fe428e837706e20a1c2338b750ba22f9a0b6c6b50d6e49cc50c8bc9001e05b435b86b5020a14741bb8371050e2dd422e8c99019a298a0b6c6b50d6e49cc50c851906d20df40c58ad51792003c0828cdf194205b4629445d8d6e1ad428c836906fa062c56a827718ee312c0b6c16d031e1adc35a86b917f21244012853108820414355851d0a320b0c24385ff0c42207c41288210fb61f5438c851501fa1174531c46717cd256640386fb8fb61bea39cc247088a02b2082c6b70d6a04145048b74820b04141338800820b1adc35a852d020a1d4c59c41058d6a1adc39c85f116ea041451b89b506fa0dc44ac8a6324aa05624acc6b70d6a1ae45fc851d06f60ddc0f883b7160633744ac4a63820a28dc0f9806b0d6e1ad454687390be22dd435c8bf9004a298c5e4853119b632540d480c91606009c50c4a638d6e1ad435c8bf9004a00ac39c8b030be214cc5ba89598352336a3b9c1f300e5041635b86b506fa0dc43b9895902ba2ce45ed8105009e2a3251bc6b70d6a1ae45fc802506f60ddc92c927500162f2450c81f117a91ce61b883770d6e1ae439c4a17804a1adc35a851d06f60ddc0f883b5160632d45e449e389c634ac41a86748e4f11f439341058d761adc08289d28e7309f42fb472786e20df40ae89550e721aec35b851906fa0da4063895913a616045938c451a760f846a984c902721c9c0c5495987ce0fe241ac83d0e5b1f6c39647c78b7e14aa3c2d2770f091ce68e587388147028c5448a75023628da051c0a3157a043c5d4477386f60dc429682108e731dcc36f87388ee71adc35a85c10cad1ce61b8837b040e009435b86b5176a2c642ac83e71a2d1c9e20d83d88dbf32fc69282e519f11b7635b86b50a32133c2e486568db720fc0ba86d78dba1ce225dcc4507c234ea1f3c6bb0d6e14b42be420da40e16ca052c0250d721ad45d9853315d5028e08a810d159d009635d86b506fa0dc4393802502ba2a2a012c7270d6a1aec1be837b06ee0dc41b4802501ae0294060877313c6285c05189d30096302c0798c30820b16045938c4481471c9c05183f4814b028c39380a507ea2dfa052c1910d6e1ad435d8bf709c60c2c007810517ca0f9c05281510e4e0dec1b8804f166a083439383db14c5029635a86bb001e04145f2851d25121cb436d883d0d6a1aec35b8bf709c60c2c05187270d560dec1b886750a9602921f3c02501ae1aec35a851906fa0da4084818715a6043c2238bea820b028c01280d70d6e1ad435d8bf70616138c35c8bf50d56147428c837d06ee0da42e6848d07ce04240c38ad3021e2fac26786370ce220e436b87c708c2032c08243e78d6a1ae435d8bf50d6e2fdc01280d70616138c28e837d06ee04140b7c48d03220b0c06580fd12b2053a051c6b50d76028c0b784c917d505be35d86b502de009406b851909ce2f7c1b4837d09d62b4c0c586b717ee138c05181090772142c03a808f13c6024c5a7823907ce1b7c3e584bb0c6e12a40638141027a0dc417743e7804a035c35b86b50d762fdc18584e303220dec1bb837106d21bcc39280af029e003c0798773142d05be35b86b50d762fdc0b78baf0c820f9a0b7c16f0da91cc6103857c8dab0dc41b482ee87cf028c08483b90d6e1ad435d8bf70616138c35c8bf50d560ddc1b884b90f961b7c419927d0ce105be25486b70d6a172432a40a3804a035c35d86b70d6a14641be837706d2061c56980a317d6) (q (ReplayFast.packedGroup 6 0x1e8c6294b4f879a1ec45a7523b8f460e52917c5ad0a7548b609c81990a41486e14a91b6a41b0b0c3c65205839a06b28ffc40118a547ce1c286cca3af0a648d251d18e12037a8e5c73706bd1dfe39b877ea3871f0c3e94b7d96fa0e523bdc77b247146e613881b0a36f09c413051af873e0e528cfc65f0abd3e3e05980329b7f0e8c1ca4d618512354e0e481c49a930e9c6df4d3b8c361762699c403079a1ebc6294d2b8d9a33e63b6826099df05e404a4ce9838e070c0bd8cdf858e0aa2661c2e919853376139826099870bac1bf4cb58c9614aa659c31f02b9207640e92770ce132b63eb87669947100c5dd4ca187420e5264ac6870b51278e4f1839a98ff09642de4c7b83b606b263bc289038d31ce11181c29857084c6154b2787f60e6a581c2130b561692546c7e11026181a53ac7d9109528663b186d093c70fec1e64843a36a0e5241bc2650ede1ed2415c3df071520a62d788030fa520860638a8c903f0644925481588862c0a140c193050120360c889e290171abc93d480589ae49c23fec19124191fde2478a7482df13740b747ed891e2c9a3edc4d9103d1f3e3578a188f1f1ac46774781858e48b21c7c381071d188e35886228c431ac43104151832205420a7c191029d05360c8814c82a706440a946958d5a1a5234bc6ad0d2d1a4635686908d271ab434940ab832a02aa1c4c38107110e361c0838c87170e041c5461f8d62187a337c6af0cdd06b60d081ac872b0e0c1ca41af834206ba058c195016102b60ca80ac8b671acc2d940fd832603f207cc19301f103ee0c980fa8ce31abc33846758d5e19d2336c6af0cd919ce3578672879b0e141e643cf870a0f3a1e5c38507950f461c283d08b5f1acc2d7475d8f1e1d7239bc7db0e6d00063c080008edf1e043b7470f8f021c3a382c7810e091b963c086e48e471f3c391470d8f9e1c32381c7cf0e051bae3e786ea8f8720143e147b9900a1ee23b1c8050ec51d6640287588f4f20843d347cd906e1f323dbc8370f6d1dee41b877a8f97210c3e547eb8ffa2032390c7fd0e411c063fe87008fcf20543fb46e9902a1ba23eec82b0fd91b8e41586e28faf20a440547d590521faa291c7e70a4514563ee85148fa71f5c28a47d18faa14523c5c7d30a291e263e8851486bf1e2c1af46d18f120d7a000c6d1000105ce0c7817282eb063c0ba4171831e05c2057c195015d31ae0d291d684c7069413141bb834606ea0dbc1a3036d06e60d181b898a70e0c1cb4177831e05da118c54504612bae2208aea95ff018c57f4c4b89ea48ea569c6b515a52a2635b8a8895ab067456a41598336056239cc1950e713116359927e98670684929449f893e0ec2618c2cd242d03060ce80c08177067405d40bf833a02fa05ec19d0179055e0cc815682b706640ad418b832e062a0c3c197030d16ee35d85ba8b731aec2dc45b78d7616da545c6b3233d041e0cd81068203066c08041038336040a0e1c1a703851a1635b86848c6b1ae431a41c5834e07120e3c1a7038d07060d381c08d531ad435446338d7218ca318c6b90c6118be35c862e8c5b1ae43164185832e06120c4c19703111a9e35a86a68d4b1ad435246838d6e1a0a340c6b70d0119fe35b867e8cfb1adc33e49e5833a2a2a3c3c19b13c91d460ef835f0f0e20843a84c2b8b560fec2d2478d86be1454917878c8f071e0c1af4c2786be1e3c3c64c0f82f2025a605c0b300dd2fe60618179027d2fde059809697eb15242a0912a846314fc8a1422b84560d941184bf18a8e14fc6a94beb87062faa3afc8430ebd2fbe8da873c97d7068c22e4be9803e02523a7c6b70d6a1d3a5f3c4470be52f960058aaa97c31adc35a84cd0b8a19523cfd1b50ed10e4e3cf83928de31f3c3784b8583422e12362c03d0d892f7e30d860697b713241ec4bd98d6e1ad42638654971b0e0c1cb86070f42205e3fe8816836306840d84ae18d722e345704bd58cc20412132c1a504c92f2e1c1839297930e0c1c08d32970b06c439dc52324ca1cea57dc1a1170920b635c86b5004a2fbc2998afa8fc71aec35b802517d218f45d146478a8a19848f98647105a1f8a5e1c38323fe4692377c6bb0d6a1bba3fdc8150ff52f068d58792977b155c4e94baf834a47425ced27524c52e362998b8c96c72ebc6518b63052a33a25bfc6bb0d721adc5bf4b018d721ad40128cdd160214d45e34b9b96e61aec35a8b9b0b1a2e725ddc38323712ed631f864302092ece0158096975f2d8c149829919591d1e3a381ba96f334841bd836906ee0dc46738b7924292c0635c86b519ba2c025d4c17901391fe641587f88fd31fa42914b838d761ae435b855d0ab62dfe5f98afd0a6e2f025bdc6450c8204125bac3df19852dce2c9858f00492d3e3f191c2968f068c9024b3980f601f454e4b358a4646dc1c94b1f93a61aec35b8bcb0b162c7c2ac8bcc8ddf2d1c5de858d17751b160b0808b00021b143774b278322032c15f80fc9607004c11f8049250d177e2ef85eb0a552bfe18d815c95d71acc12285350b652b5612980bc95a713dc3544a8d827e13fc0c54a8b84b602fa544c31f0d0516c635985b0946f1adc16885e70c6105760cc815c94330c2c3394a179ab61c4236dc4d50d5e13ac0c782ff0c82046c19386db0ce5279607382c902b126d624c84fb0a41207e1c3843b07dd1e1628a91af02ed) (ReplayFast.packedGroup 6 0x32fc362872788fa32a21d6c1cf03710386689874f014a0e740918ae10e4e298c0108519085e02441d6800901c200c457443ad814a00841d6800b15d12b86091874f0e4e02940108ae100120eb40058d1315d333fc1d38c1e95c3048c1bb837b15c207c45e2874f08f647ba570c0030e9e048c052839d14c6008428c842f012214741bb81030061298e92780a48e9f34b405246dd84ee06ba052c0a51a250f9e9418cd2814b0f9c531874f02461b745708d25233a0292570c6b90d6a4a4236ec3e714c61d3c01081230d721adc35a851d0dba11ec2e391e70c32069c8ce8bbf075e49540058b0115c234946698c1f0c7a076c5794ae18d762b845c54a638d6e1ad41b8836905de0bb42e284cb0ca926c690181b8905b48043f943e787ce47f469246c7870a1b1a302c52d0a55029630280a48e4f1aec35a837b06d2069c8d18229084a1682052c0a516f620b2302c6bb0d721adc3028b7b0c762eb45d8853315d1181635b87e30c0a14cc57c863d15c5181635c86b717da18f45d243e787ce18dc091837b06d234843028d1f0a5a26c41148d1b034e494c531872724b2002435c86b70b8611242f949b18a3a0ebc296925f07b61ad435d85a107f600846868549070a0dec1bb837106d2109462e92610f6248540d291b08c0b00846868549070a048c35d86b50a3218143448d1b0b4226c41118399085526c61fd837b06d2089c8d484250a464bb468246058c360084686838502461aec35c86b506f60da44d887e50a461f8440b87a30fba181429e828903922f142d083fb038a089c2128bcb1a092f161bd8369038a08a25dfc02107592ed6975858092ab494c68d43e787ce48c468f4639a38a0e321f3cd210c360dec1bb837106d233fc5df8c8680431ae435b86b50a3a0f9c01083af176a2f244aa8d2d1a26348430d8bc50c722f1a5e4c7311a492d2e5a585ae976b00846968bb523f22f825dac02106e20da45e482ef12aa14741d786b70d6a338c5da8b910c722e3a671c3fb00422f2467f8d311a9a2f2c3ce91dd238a4ba41f386bb0d6e16040f991b919c52f864aa8be10a8a346a5f0cbc91a492f6635d86b506f60da41148227084216825e4c37106d21d3c5f082ec92ab33fc01086bb0d6e2f642c083db1792334c696895497b300845e4837b06e2081c5a483fb1a0a34b467646038c36180a398c5c917b10086398852702464bbc28e851906f60da4116841b07360f641db847d17b6113c0c380090042025a977c6bb0d6a10642d052ed8f462f2a975c1f3035925560d0926687cf1aec35b8d1f0a5a15ec1f8895507cd4ba61ed838a8e631aec35b857b07e21cc2973c21503714b9601e86cca5c71e441c652e191e223dc2c688de9397249c2c5891e824747f40914135826a0022091c1231a4903a607481868247272c0918d1aa5bf49dc3c54b79988a256439c41238c6e048c970925316f24b7c0e352e188f6048a96fc37706d211f415452318a5a48c25a0c1a50a452cf659e86bb0d6a2d045a252dd85222eba96dc7430715494e69286891a412d062c58b40a4630ddc1b892309ac7359c3448d628b0f161c29151ef86ee0da41544d6f8e7a46ac0dd4d478d8606ea676ccd303422cd2666cbcb0dca1e925a5c80310911cc635d86b706f60dc439846ef9aa2351c1cf8d3682472d2c28e83af1396146409184290ddd2d2e4e58d1a875b1aec35b837b06e20eb25a4c3f107a9048e091851d075e272c68d86ef9a5a1aec35a86ef16e62d242c58b4a98530e2c67f4c17873e2bd260ad28d1795048e09183fb1a5a33fc6828af59796494c3ce4af186f60ddc1b8836919cd1a361cf9266824714644e584310d761adc28e837b06e20f6c2c0857b0a4e081c1d7868d02462bd43dbc1c319a61edc5784af58166070c5788c15199a074466d4af195e230a40e78c1695e307340ed8cec93971aec35a85a28d1b14741d786bb0d6e0f6c2c0854b0d721ad41bd8371077210842bd85270a5a081c091868d016617f48f78ad915ea2bc45798aef15b616342e78d6e8d1b010c28e83af00ea1a342fe87b7801600ca091c37b06ee07c400580b300da002409180948d1b1aec35b8aef15e6272c21e84df0e720fb43db86f48c3b091c222830b09c6064441e88070ce619d42d785b30c3a1a341af52d98b3e1aa296bc2cb0c654b5612785b8a5a70d140c44c6598c6319429052d18b92132c0638454a59f186c29c52cd813a025c12680c098ef084c63b52cb88020f32964d277247149f61ef927ca58f115c2548454a58b0a240e252c38286015c37491c6a5830a4c0dd5001818a400295fc33b05d94af614c81baa5770a6475052b985da197295bc30d05d94ad614a8264a53f0e1494f52b38c3614f2958c5c10bde196a2ebc61b0bad4abe2518102a55b205c3a552ab8b5614ea954c15f01bd4a9e1d08dc0a54b487c34b52a3874e20aa950c5a504b6026294fd1c724961ec44f151bfa37e06b294ec4fd0d514a6632e865506261a1294ac00b00694a261658630a5070e2c156c79903590aae156836305554a061cf838aa4ff01b4124831b041149f61e784a908aa115c1c74c95853246943048213192949ee0e881ba93c70e744f14db3852636ca939c1cf1b0112fe25f8520a4e30b4c0f452658cb61a141b086a8a4c71fd43ef5253a38a0e2a927c39d0735492e35f838aa47b)))) (q (q (ReplayFast.packedGroup 6 0x2e8c537863b021e332a2fec9cf1342149c01086bb0a3a14641bd837706d21bc438e8a8d1532062c0c3808f0126106c410925507f2002c1d881f10bfa1edc5774a998e621aec35b8ad115321324564863b1a492a6635d86b715a20dc41b482f1199618f455b4a8d94020df2531c73106e20da426480c724b91c764e789a10a4e008435a851d0a320da401281050aae15644e9871d0316061c20d925507f2019c00583b10bfa2c7238ec025020a156401086b506f60dc41048a988de31cc41b4837102120bc44d08519030e0df435d8a010dbe2ada2d3c6f101150df64e78a6309520df441083fb13421cc455e80751a3610642d382130dbe32a465f803d0e39298e1be83d6904313241eb437d939e268429286b90d6a147428c83db07a6298c063845508ae0df403a841b08422a342438d3d0c320a24410815f071e47443c9482180420fe4293813915ae04fa1bec021139e0f4c06383f91342149c1be851906d2062c410813915af01949234a63939e0f4c4d087310d6e1ad428c837106d2061c17886df157a349465f8ca902c2298a561cbd90b46346a55ecd1b139e108462e4a8d996210846264a63956a2aec523c63b1579273e398837106d22f6c1788bdb0e621b7c4e74a018b5a344a4e7ca471402268428c836917b6061c8fc80210d761ad428e837b14c634141168cff012e0f541fc80b30762307c1d089cf1715298e0108a631a2d29ee692895517aa347a531ca4708f61cc46908d2500421ad43448025020a15643a98b18948f47e468d4a0197362cf24e7cb870b162e424d0c0c50a4e002423e837106d21cc417780c50a4e008435d86b70d5614741bb89a1088e0f5c1fc8ae5093e019c032804324ea04f4233827d0dbe172c2fe8b8b171e2d545898a651416156418480c91019268601086b90d6e0ddc1b8827d0bee14ba377c013250d1b56104806a889b008468b8d0d0046008428e837b06e211341f98cff075e0f7c1048b1a889b14741d78d0d004600841f98cff07be04d635d86b7176e15645dc40239a5a008c8fc84250aca0dec1bb837106d2343490a8c5d070a150c0d28523007e47ca011cd1b1a1a1594011839d0d721aec2d689a1164e0e1409a91b10fc21fec3ee92370a72084c0e481c3234e2bc209ac5430a7e3552099c1a70a5503ae14a8a8c804714c4011837b06ee07a429b86bb06e200841048ad7073a345c5c191c880472ba4011839d0a6214dc2268d2d073604d424881330d761ad428c86d50386071c377803101d602cc2d1842e81d70dc41bd80210412009427486bb0d6e1aac1fb899b16662c145008b2109aa0ccc0c9843b00121f6407591ef109626162ff86948ddf0dc41bd80210412009427484910d761adc355800b003e05744cd89cf16662c145008a47032a110c11c84d506660b0c185878c8dab14c429b837106f600841048023004a04d4274849102661aec35b86ab0daa002c1fb899b16662b5c5008b2109aa06fc0c9843b0fb22c3c425832f0c021a5236ac5310a6e113409a84a90266495436a40238f0e0714013802306e20dec0108209026a12a42988537089a124409986d502121bbc923806b07ee26144cdcd1719a607ec61e4985804a13a435d86b70d562ccc4e78a47164213540ca84430616012c91346ef8d6e1ad434546d586e21adc35a836905da1a2e32c8d248cd300841f9455f82ba04da226c6bb06f60ddc0d381e911e104d62b2844d0abe04d2333cd5d07be35122afc0e11a1911362a18d0c826b34341c28531073a04d429187b307960fec1cd8d2c826b008435d83f3130504ce01086bb0d721adc35585190c6e04d401285650a82157c31e863b0cce19a4330844d0d1612441f98985179e260c5ca84cf0a4604b409981090f6629ec56184f10daa1bbc56f8d588ddf064436383cb007610d491346d58d7600841f98447179d1a2e01086bb0d720fcc5e8444d8abe04d4012863d0c6e1aec35c844d0daa2eaa226c55f026a009431d86370a320dc41b4844d0212133c17887e2889b33fc2b28135004a11343458cf107be11ec377444d8aca157c5318af3092210ec33386ab0f161134905899a95e7300c1ef8c0494c72dd4662499b826a1594012855f0c76199c334899b0cc21ae435b8a6307be26946ac4a638d721adc69f89a58b862f9a4cdc6bb150605441f583e31a6d11362af85650aba04d4012863b0d76031c226812d13362cbc57f8008889b15942af8661026a009431d863d0d761ae435b87e3089a111c2f98ba1070e34fa2afc6b70d721aec09a8bf3134a26a44d385650a82298c29585c30fbe1fd42af8cf10c3635641ef8d3e95c3002c92a4a638d6e1aec4d3874f8b8e14aa09ac1350042345c29885570e9e18f431b837106d20bbc01086b907e62e5a3a7c021252d04d6686853100421ae435b81350aca156c1f98bd6826b04d42b2c0211a2d04d635c86b7135a15241c280e10247498c2b240e187be33fa052c293178500860108d0d0e9e298c1fd80e1084a317401f80a51a4a1524091852524be0f6c64b8b4e8247029469285490e9e298c070842518ba00fc09191a307f60e1435d86b706f60ddc1b883690a5614b46698d1f03421fa45a791f107b616040f98c33190d02963a780a50246298c070842518ba344c8d183fb070a084c35b86b5177e2ba4669800b0342172432b8655026a) (ReplayFast.packedGroup 6 0x323c0058c2301e628542ad8209140504be03180d70a320da40c385650046343401086b70a3a0ddc45b83f314fa04d41ef84bb025e00240818c8f001627c40798c2280c717f4184830b0ea6208c0318669004600841bd83710e7604d41048a408e77038435c86b706ee0dc44c145fd81ae14641b481870bfa038435c86b706ee0dc439d87530cd2208c0318747130717048ec47478b961d1c0848023026a29e427484b789aa19c441987cb096d1d1e07086b90d6e2692031c0d70a320da40c387470cd2159401186bb0d6e1ad41b88b9d024a049c0ae86590016018c64e8135185a03cc508855913fd208e06b851906d2061c35b86b50f5a208c09281270cb1208e33492690aca1aec1bb8371050e296c2ab8a548f5b008c692475381ae14641b480c7030d1d1e2b286bb0d721ad41bb8369001226840d38529054a18645b188fd0ab2253a097c6b70d6a04c409786588e77035c28c8369030e1cec01083f709c604242b2802306f60dc410887470ce220f439681511a1a00ec2b28543070a325c36747478d760ddc1b885cb0b9e0a1c3a38b0d0aba2d7a3a3c5570ab22c2239dc4e30282035c28c8369030e04242fe802300860544392872d0f7e20f433885cb0b9a173c06b851906d2062c1e58391004226841f980750d7614741bb837100e2023c233828716ca2da427684370b16105237ec6d90e5517f6010856507e617f207ac0f50f19181e3ee88130a7a358430345fd8bfa274a355c1a10f21199e16184950c4211762d8880310450fa60d187468047008468b83e91a2603840118d0d0a920e1435c86b706f60ddc1b883691a3e170c2f98cff08ae0f7c1c492150e862d02226c1d103710fa61e5847b1a2603840118d0d0a920e1435c86b70cc2348430d89ad0fc21f943ee87eb0a7a175c01086b90d6e0dec1b8820919a606a459b43cb81c20f2a1f3c1a3053211721e5c44d1a250bc6148826083f32e9c0868a8681c30bc40708d0c81131bb404441358042199c6b640e1879633fc178802107e6038468b86bb0d6a07e42d185a10a3a0fa400592752516307c1f386ab0ab2284409a89de8d571ad435d81f90b42168c94582f100420fcc35b851d1426278409ac013076e04d21f3cc1f06e20dec0108209139a27fc009801107cd0fa61f4852724a90fa607080211a2e1aac65f8d25008212cc66981a123a9038601080e11a2d0f2e2b28c3d07c60da435a86bb03f216841fd852507960dc41bb837b0d6e485432a81a50aca150c254838507d11aae35a86b70a4a47aa1e5c4bb070a1aec35a81f90b420fec1e58d670a92336c62181a116210f2e01082f107ee1aac1e58d248d5700841b8837b04221adc4cd8b2487971524178802107ee274c35d86b503f216841fd863b07961eb48ee802106e20dec10882f107ee1aec35c8cd313362c845918533035912ee1bd837706e20da425d83e3187e0f7c25dc021097507e617881f91a191a3e0058c0a8bef1bf41d543e583420f922b0d1dd035d0f962e7856083f3008468b81f907ca34f20fcc5f70b5a07e22fbc3e51a7107e6178802107e6268407081f88be306842b0c73b035d0f9668d89a107be0bc401083f3140207e60fc837b06ee07c417880210d7614641b48b211336002c605842f045a2c7c5b98b4c83f3346c2b28a0105e21adc35d83e503f22f742b2802107e62f4c531919907be2dfc69c43e59a36159450083e50d6a1adc29286550952298c178802107e607e42b28d1b17e203841c286bb13060fa21f2c02514c60e14178802107e607e456885651a362fc435d86b908f6358c1f2838500420bc45f886890c76338467881a107d10f966a2866717a22bdc1f2853707150fa68d983ca83f3346c17880210d761adc1f981f913a60fa42c58bd283f30bc401083f31a3607e420483fb15a2159428e851906f60ddc1b8836907be0f8c6328c3f073649641db80b30ea601ba1f4cd1b0aca0bc401083f315be07e41c283fb15a22fc41cd839d05e200841f986bb18520f964c18790858348a43e841f99a360fec568856505e21aec35b8c0519b22b5c082858b09da2bf41cd839d1a6e354435d86b705e200841f98bd307ca0fa435c8bf305822fc40ea852f03f2115c2f8838d16e21e540d487e70ac107e62e586b70d721aec5f989a9020a1aac5f185f7091a099c3ec8515104a187c3478b8503f2309a56bc5651a360bc401083f315ae2b7e2c58bbc95af00842978d1b05e2336469b838100420fcc0d083fb0aca2fc435d86b91aa22b5c2ae8af717a214dc9334ad785e234dc66c8ad10042346c5f8838103421ae435b87df170a471413385f708ae493c1c64ad185e2346c8d6837106f6008410482f10a3210a42b286bb0d6e2b445958bdd0ab60fcc5e64ad186e20dec010820905e2146421485651a362b5c2ae8ad095af0dc41bd802104120bc428c84290aca346c35d8b290aae2b461f98b1e957b1f9454cd1cf04c12a363a1838c94c70bc468649cf8d761ae435b837b06e22f5c5e8855904122c8a4d0c0210ea51ede29a81ac855b0ab41c6471da4820022378c39f166917f6012855702090bc601082f11a2d0df61c186ce85e30df450085fd02be273c398837106d2298c17886f107a61b7c01086bb0d6e0dec1b88bad172a15741048b168de31cc41b4837102be298c17880250d761adc36f9243175a)) (q (ReplayFast.packedGroup 6 0x6640cd80031876002c03b89bd136e271c64180cb0192275c4e884670bd217bc2e589db13ba0b0c24a830b09c6111c09c89d9021e05446608c1119721ca4548922903b6188a4f5c715252524be278833502e922161ba836f06f20d9c643407780ee320a12fc30b0ce101de67e8cd11876002c60d819b032e24bc4fa819913d630ec12f810b00ee0dd41b78a0b071a1e4c3cd86e30e0a00740698243060606a44fe8067141e138421f81510dfa02b212fc0030016097c0cd819913d622144e989f9019e008a4fcc37506de066c502425f833622144e98c2119ae27e416d86cd0eda1af4370801d0392073467581c50512349c137825e9417033c502c27d140927e60cd819713ea06644f5813714160434660492f9876002c0018b2b147630840798caf13f224bc1378d26925f066c0cb80ef0512274c1ba836f1a4e09f44978d2a93f3000c0cd8197147630ec0058c2101e632bc07780111656147c28d8375033a0dbc4fc8d2704fa09bc5508adb00ee06fc04a8c649477000c61d800b1476004460d4a4d83e606c251dcb2b06ea065c0cc837903362a445138a3b03ce29340df80ef14be03646534a4d8332065c5138b2b06ea06741b78095149a01e462f827d04de294a595c375033a065c0cc83790336304c0798011193e03bc5958a271476079c0df8095165e2932595c19b032e304c0798c9f01de00441ba819d06f203245958adb1542079c0df809516762cbe03c8c4e96570dd41b7827c8d971b2c1324aeda38a47741c680cd035d18e631c879c9523032c064868a93f3000c1ba819703320de40cd8ceb1842335c0f38c8d039a28ec54889f90216032c6608aed088e04e2594c3a7073e30923ffc2cd0ffd2c9e1c086cc964b0e9c30d838d161a14f21f3c38107420f9a107ce8102c23d22105c20b06da083a4ffc9ff00692c8e205839f17952c862a392ca963f091c22285b0963b0b0c24a80fb250a02ba58dc079066205da58cc2c7049606fc0f74b178586187a589c7e110261822588c381070a45ea587c34309fa185c3544b0d8e861fc2584c41b07a92c1621083d49603117c1c680d315ff1c143cd47ff858a07122d3c5a70ffd2be657c8aff0812102c8ad4affa2ce100c8af4afd869214140c44af587422bd257ccefd1dea100477b4af7849a024405e4af389ee194c3524af1868e280a577c65915d319742e0868495cb0d0c3524adf8b4216a456bc24f0b792b461cd8ac389e627fa54bc3e107152a5627f92d294fb4b7c3384a7b874e0e2a531c223038d296e8ae83a122a907060e481c0820f009c0834a558342069483d4a1d8c32285624d8634942714043534a118dca1e6a504c3a10715280e28092d8940303cc00e49ff89320bd2306c2cb25ae18d4306860493e30c44096924293c3140c28285a88eab1d7c3aa49df88be0e324e9c1a519ed273e1ed838e939b0bbc09b49b587060f9a4d6c59d1353093c2dd49a5873e14ec5e587a30fe1268627f81848e1f037c629870f0f49266e24b898389f60bd24b5c5a318fe070a1e8c54909660f424aac1a30522351a416c0b300161a3c411c06d0636490a400c5a10122168a3f1c61325111eb62ac87268ea7126c319474785aa18d239dd22503fd1cc615e85cf0c3d1c9e12085ae8e3b13f41a186170d491b7e12d80c08d7f074429e882d03751aee005815c8bc3178429546b9898e0f5a35bc3470b411ad6039806d04a602fa010c021245912fe01084be8acb00846614521804226d21bfc021247d0bd6010852085e700841bf428585e60d8417a4283850a0dac14140238d7e0e32010c0230e62008c01091f907f64bbc69285650a82334c68281a107061f848da8d2d17951aae1fd83d88c8f0f6c012c3fb07a9008601285c70042345c01285c314f50dee0fc8acc86ef07ec5c24371821e29ca1b4c0370d99009601080251a2d04165a18b450c762cfa070c743101d0096012802301c21aec35a852b034e2b0a012cd2506ee041431d8a01004904162c2810512aa34941bb8b7b0a821aec35c86b70d6a0dc41b4861905120bbc5d6896b0b5a2ebc69443779a4a0dec1bb837106d20bbc3559215034a191c36f8d250046280426487e28c8f198435b896b0c8d1aae1b880e10d721adc1bb91d91a3d1a2e1c68799035d19a61fd8bca87970e0436740238796008c393412991ea23c42ac88dc8047159401086bb0d721adc1bd8371004604a43348bf30ab6082459b46698aca04a401180210d761ae41bd83710aae15741048b308bfb0cd434b412980420fcc01185650042273a031c6ab071d008e01183cb08f6018c2e485c31aea35cc30d8d6680c7018c07080050a55018e03181290f5a12ec8f6451d8fc21f74917451994f22b040868b928977031c2658138826b287454b8115152904a63d686b70d6a04d432c84bb0252002225dc6b70d6a14a432a412986e204a4921413586e21c7435b86b506e20da42948657025a0bb2031c0d700461adc35a851906d2061c0318125024e1a2a097c0b30061018e097806301ae14641b4818700420fcc09a80c700421adc00489a1121a01cc4cd41358a3a0ddc06b810300420fcc03186b7026a284c07086b706f60ddc1b88369097631f4504880116c2322c1388c9889771adc1bb8371019209f45b041358a3a0ddc06b81030aca343401086bb0d6e0dec1b883df0976) (q (ReplayFast.packedGroup 6 0x4c2218bb781fa2ec60a180b0975b065c3598bab96fe2b225d0c2df032e04344fb819d1392004c55f8b9b801e147c1db4a878b9214aa542c04307f10b7e4fb8375033a065c0c6819906de0de451789c1064e0b7c5438685150a179c2f28a5915020be415d80cd091e2ffc4f58a3d16fe2a0c12392930e2a03f45c5c00f03e127ae008824313d603f2542c36f03320b7c5438685032e28bc19389f706f22a142de8a8317162e6c17d8a4506de0de41044b9b833206744e08445048e125416186b10b96065c517851b031a0d9c613878306be209c3af86fb0c462c5c29885330bfe29dc51e86a917422e6c03c807b149e280c53f4b9b8b0a065c0cc8a2f031a2dd410b8a611736293a5d0c199033a27040cb8a2f0a3e13bc0b48a7f015e0e645cec00f07692e6e1ba837923352e2e0cc82df150e0dbc574cae90d0519ae68c8d110b5a345216fc197033228bc19389f705fe0b7c542865f058612545c586590d5e06640ce89c10a3606341bc83670b7a2a0c1238445184e0d7c41386fb249219ac31092090bfe1614354466b907e197c32c81050cd619bc30d8d69172f171432d466b83320de42de8a830a6229dc41f8827033a2704222849505861abc4598197145e04144e9818d0aae153428c866b0ce214542e685cf02d205943f4873901f21c148f2466b892a147c28d83670cd62c5c2ff86a907e60ebc20c83d897171abc0cc819d1382065c51781050a3606341bc83671ad62e2c35280a309e22e5c2de8a83048e16b49524b97832e066451784f10d5e06744e0818d172e2a0c1238445184e1e34413866b0c452e5e0cb8199145e13c4357819d138206341bc85b90b0a1a5c423884b109a48a46138623047219ac52787d90b3a10e453f4b8b8bfe04146b586af033206744e0818d06f216f46b28a83048e14cc2ac8c27147a2914413861f0e62172c6188a5885bf0bfc357865f032e06645178327033a27044fb81050a3e0dd40c6837905be19640518d6b0b7a18cc31a8d65150617fc2e585ad048e1a4c422884d24ee309c33882bb09b62964332c5e915010b7e32f851f0a360dd41b3860f0d4a18c42e0865a820b146c1b38637020a1a9430782de8963065c0cc866485bf04141b786370d06065c0cc82df0962199608d81150c8228d2258c6370a360d9c35285ff0d4e06740cc8a71171612c44f9810f1376111421c8a6f0b3229a2258c9e9092a0b0c1b786370d060dc435784b1095a06740c6819906f21f6441285bd0c3e19943c68b95021e26ec1238a6e972b06740cb89c5048e2ada5c5c36f0c6e1a0c1b889e90a360d9c35385850d4a17fc5ca8b8a94e3065c0cc8ab9021e29c21b8c19703320dc25cac19d033227cc08783311376292c222859b14dd27ce0ce8197138a111421c8ab70b322ac24f4c1970332066c4f4810f13e52e2e1a8834f06a612c42568197031a06641bc84950fb2209440385bd0c3e19842d78ab7021e29ba16fc6370a360d9c08286a70b0a1a942ff836f0d0606740cb818d06f2066c2de8b9105be2ad44ea8ba7141a2e945d186af06160b0c24a8247088a2e2c5c0871b184e059c0b18b8f8e72050c07c42df833a065c0c682df05c627dc0868acb159a27245c78ac8972306740c68199033629b45438a85138227bc54182df05c62e3e35782c3092a091c2228c271717209c404861f0cc216ba5c2ca85021a2b2a5c1c10d09c62b324fbc1970332066c4fb810d13dd0b0635882c3092a0b04310410586de18dc341819d032e06641bc80a316e62dc44ea81051706091c5c34b83833229b41b786370d062e9c271830b032e2ad427883350d5a06341bc8b83184e213490785ff170a2e1e2de8ba2970b06340cd8a0d033a275428f8375088a1e3424a863317492e0e0cd8a0d0a3e0dd415a82c316ee2e94309863296ff0de42de410586de18dc34181970332028c5b98b7114da2e9c1858ab509e20cd40ce89d50d5a0de42c285b9174616341238445020a066c506819d13aa065c55a818d06f20d9c114822d00ea2dd45bb81bf15c6004415f8b7d815e2dee36c86d096eb036415a91cb02ed2dce0cb81990c8a18f41bd4b71832e066431d837186e22aea5b4cb410f4a2f2a36ac37906de06640ce86d4841f083c79d4b6387060e7c5be4b6181da13fc0c34b5f817a4a5405f4b4d85a217a431a4b4584a603025a1c03d00012d060d1800085470a8c5314b3d834230cc13b85230aa7154c2ed4b3b862a09f22dfc5bf0c092cde2e2865c8c7318e45e54b338b8219dc32d4b318fba1cf2597c6c90e02473c06a811504c52cae10589029613000c92d4adb8a0a1a923d7c041080247fc3d783d0933717244cd845495430e2c1de8bca94bf14fc3ef40638702018a529c7fb246d1dfe19382e70efe05d251dc1fb0359283e114809494171a6c2d04a058a36147c632804300160edc60683a700ed27f60ce819b001600c24fcc36f06ce0bba4fac3a1166927760ce81970836025a4edc66108be09dc2ed49d9839a4a0a4ebc9d718b2273428f819d03320dbc1bc84c9197a00e461d8cfd13b208241f8806d1612002c1d889b700ed27660ce8197033201c41e9809693af273401e84c9197927364e3819706ce06641b780c7097627324e8c26f04c5271e6848041197926f63308122936f340c1d08c1a8e4b053c0b98d5b0e4901de28f819d032e) (ReplayFast.packedGroup 6 0x289426b818d0da6145438d8b81058606744e2851f0ffa2e545dc8aad15de2c6e00783b695df1c6c5c08bb68da7026c12f8a71032e06640fc8a2509ae23144f4810506de0de425784e715621ff455b86d315962aec3418d6b177a0dc255dc69b15752b2e0cb839908322ab42988d4e9577147c28d836f090e1724062865b103a1152369c495032e23140cc8a250a360dbc1b386a90d4e17fc30a865b0a561a142f685cb0bd62a7c58b8ab301921b4a53ec51b08f610a23fec3790b3216e212fc765032e07e404d819914fa1ff412f84e916fa028a3b2c19703f20de435987648ffb065c0fc8199144a026c4f4851f06ea123c5598b7d01462dfc5ca8a850c6618d45a686130bca2a7c5538371060a032415d832f0ff92a160cb819d138a0664512804300960fe45574a7d832e06744e283790fdb11143b2425f8136065c0cc81f9144a135c0c683790fb21e2c28a883d24161f145c0871b04be1d962de8ab684bf026c0cb819903f2289408984d7033a27144f4810506de091c12f85cb0d0a0dc43e78557155e118c54f8a852535118e1ba836f050d097e0cb819d138a066451288c713a60dbc12f8abb0d0a17942f38ab3153e0aec1818bb908c507e61b7876515d207e40cc809b021e2dfc5378765020a19646b58d710b5a35920fcc19d0332026c08789bb16fe29bc22281970eca028c35681f909d627a4082851f06ea06341b785850d2e212c539868306e213543ec849514e21fb431a4a7386de2bba3f6c5cb108a49dc425818d0332135433887d9060a123c52885e914d51d960cc809b021e0de43b285bd14dd1d960fc809b0fda2b2c53e8585033a066408789bb149601e422282470d66229c08c84eb13d2274c0c6849514e61f643c48765100e356c10c85b1163614cc06c8d469597026c087851b06ce2b2a3f6c09b021e146c1b387ed15971aa42ff8b7d14e229cc04d89e9092a0b0c0ce8199021e26ec22282470d6607e4275818d06de0de43c687d9104a187c2e58685041229223f6c19d0332043c4dd84eb13d216142cf8a6900f629cc3f68a7d96fa29c23f6c4950fd929ce0cc88a506de13542688a7314d620762ef86848fdb06740cc89bb088a091c359851f031a1f643c48515100e1efc5c085b1082a02bc2988391001e0ed453241f9833a066404d810f1376229c08c89e9020a274c0cb8351066a059c0b18331065a028c5258a5d175a18445378a71088a2c7400886cd14721d340df81b7177e33cc34d8bc68137026c1bc81f9170d17f627885fc85bf207431141f98336026c50681f9174a125416187ed033229b40ce89d5032e2ad40c6836f06f2091c22282df02d60c1c1048b1485bf066c506819d13aa065c55a816702c60cc41968b1d167e2ddc15fc00f00222c64571416b82d61114123878d06be051c0a586fb24921ce40b080f882d7091c0b54281848e1254161830b050205ae0b5816902ca0d7c37d9249171d0a0618584e3088a091c24a82c30f1a14540b3816317021ce40a1828083f31fb404d819b141a06640ce89d5032e2ad4082851f17920b7c15f82b505762b8c5bb8b5916fe18445d180a3088a13c43a3819b141a06645368197156a06342e585e90bce2e7c0fc84dd091e29f23f6c09b06f21acc5c342df81362f3c5e482df033628340cc8a6d033a27540cb8ab5020a147c1ba818d06be48e4924927717622b8c00887ed173e2b2c31a4bb181362f3c5e482df033a27540828b7f176211145d14bcf832e2ad40cc8335065a028c3088b769793066404d8a6d032e2ad41b7830306162d645e481f89763066c506819914da065c55a851f031a0d7c91c924924ee1d1c5658b9f09ba123c065878d02ca03e25d5d2490df6124c5dc4acb8b9617940fc84e30ce10b7e0ce89d5048e2dfc5d1409b820a06740cb818d033227dc16f810d05fa272404d85090a2214342478495158e2b2c1088b7d01462e845528bab184d2a9628f8197057e0aec5498aa50bd21d1a5d0c51f06ea065c426883f0d2a17fc31885cb0bca2e825bec51f06ea1eae30786328423065c0cc832306522aa430880a28137065c16f810d033a272417e89f7020a0dd40c6819906de1eac549801104860afc5e780a301362b24359844513d60c8c5548611159614cc10892870162032437b8aa52452188c2e582868423065c0cc836f06f2010c0248211026927ae15f824300220d7c4f586fb1761026e0ce8197139206341bc85b90b322eb4562809b153a10e459c832517fa2df25e7c9f7057e06740cb810d1392090c00882fd031a0de4356832913d6309c1af8143109a1bec058850b088a1a5c56485850b711eae0cb82df021a27dc3d582b505862aa45658bcd8c262f125e4c5e70d092f1628f83750c65184628f83750c2218ca3d5c2df021a065c08281990f560c941918329153a2aa405181bf177e2f145e3c37506ce0a9a5e2c69b1a452efe1bc836704512eb61bc859b0b711eae16f810d033a065c4e487ab1757091c5d54ba18ce22b323d5c2df021a065c3d58aa513ee06744e4818d175a0bf4949871506be1bec5dc8b7f15921cb461387c9107e234c08889d306de2efc34285cb0bde2b1c26e84628f57063416f810d175a0bf4949871513ee03245d080fc88c7032c3d5924b08c52efe16f810d020a065c0cc836f06f22e0c56687cf177b156410481349773))))) (q (q (q (ReplayFast.packedGroup 6 0x18d402b852d12c61fe21adc463028a06744ea819b141a065c55a809b00ae152c0c6819906b60ad416182bb0da61bf45ac8611014613c428885e70bd20dec5cf84e3091e032c33a880d107a012402587d9162a14642228571174514460cd8a0d05861bf415a86d30a3e1f8a231c19b141a147c2e58463056a0b0c36987e30df9118e2e5819b141a147c23180cb0e55118e0ce89d508c62c5411f81450336283404d818d0e52144428684950f521bf43968bcf06bd1ca60ce89d508c62c54024823f0336283428f881517121ca42878b1b250d1ca60ce89d5033628342318b15009208fc2e58145032e2ad404d851f031a1ea46a087290e5a004438a8ae301f21d1c0b186fd0d620d7a39cc51f08cd1cae2338b9e88c7172c28f837506de05241bd86350dfa173c231428182920dec271819d13aa065c55a80570a96146c1408ba30ae22e4c21f804b0e561b643dc80ad07da01d403c807b07722cfc5cc859d085d1cae0ce89d500ae05241bd8281174615c45c9804b033628341ba836f0e564a6c231c28716b10a06357819d13aa066c5068197156a026c28f8375031a0a0431a86fc829305140ce89d50336283402b856f0af22e8c5c9804b09c20524395815308c603245ac4149833a2754222824700ae152c28d86d90f72200c39c83ed0b5e01d420483b90b0a10bc5cc41458136015c1aa8357060e0524181814506162c545ac8ba70ade2e8c3e4819d13aa11140cd8a0d0a3e4a1c2478495173e2d3437e47c9833a27540cd8a0d06ea0de4007801103e22b8a3e2c675087e4b7a106c247088a08323c5c199033a2704536809b00ae08fc1238a450ade2072336c51b06ce1f1c35244618ada2dc2053c09b105227a402b8b330b96152c0ce8197031a066445289bb144a1fb427580a30d5a19b42f285e714d62944268848f0576033464d84b3192211842a687c90f8a30bc38d878b014e03f2336c1970332289419a84eb0a3e0dd41b88b7109aa20d4336482980ae2ccc2e5809b0a96147c1ba81970332045408d88970fda028c32284e9065220a451a82ff0cde20d641988410d2a17fc3194829832e066c0cc89e70bca179c5168a21019a326a40ec19703322a0c0868ac88ffb065c0cc8a3d021a2a4a3fcc7c717891fb628d83670b7e1a9237ec09b0dfa2e921bdc09b032e06641bd47ada3c606ea3b2d1e50dfe1af237ec19703322e12369c09b032e06645bb8aa7021e2972303c61b0c0d1a4602b865b0cba069c338c573196919ae32d86590b8a280a30ec42107b117b612385ae82a320d40a845e1848e11144144595892a48322acc6890c1115361f883d6881f1bf405843b1876201da12fc7f90b2907e62a089bc8277084c04a4113858612549264105820a190431e8ace820b291c55a409b832e066409d8cbc80af065c0cc813b197a147c1ba819d032e06340cc836f0336041404d8113023604544f389b916fe28c4359844503f2103c2c28057014629cc19486830d2e28d4422884109aa0bfc93b87890ce212542e586351465015e207858503f2066404d8113023606740cb811513722dfc51884450d66225c0c6836f0a9a015c58f880704be1f6202bc09b0226046c08a854d081e07e40cc819d032e26e45bf8a31088a1acc08e81050a3e0dd40c6836f00ae17fc34d86831ad628d426a82ff0ab21e2c3e8813524ee48a433885cb0c6a28cc2998731143630c451040578332065c0cd89e7112e147c1ba836f0c6628cc1618531144e2e6c02b825f89aa134451a881d1459015e2a68585033206740cb89b9088a091c359819b13ce225c44c89d3031a0dbc3e887d30e2a1b6440180fd016216bc8e386e900ae28d4342825f0bbe28840668a2c80af1eb42ab80568a9b06640cb819b13ce12545be8a32881f066404d81130236065c08a8b7f0cd628c20fcc09b0226046c0cc8197022a066c4f388970a360dbc1b384e9014607e435486a70c2e1854511852b0cb61a142f585ed145a2884066825d191107e60cc809b0226045408d8197112e0dbc0fc82ff05f228d4510868504bf17b42f041f98226026c08d8115032e066427480a309ce28ac2cf8a1f064a16140cd89e7112e2df451982c3033a26e45bf8a31088a091c44c811d020a06349048531144e0e6455d871d1a96071c5e591fb19e5044e0ce819706f207e44e287ed16fe026c4f4825f14e212540c68197033207e451284d70eca103c05184e90fb2201c41e884b022606744e288c7020a274c1b78ab70d9a18742a6858514e61a5c3488683069a186c33883708c3b161c58f454d832e06740fc89c5013627a40cc8a2504be29c424a876509ae063420780a309d22adc3ec810506de2ba40cb819901460dc432c861d0b5a35c2207c09b13d2097c538849505861d940cb819903f2289408984d7118e04144e9851b031a0dbc1bc83670da61f64412883d081e16e43548ab70bfe187c2e5868506e21f3c2a686ce881f1d9404d89e904be29c424a8197033207e451284d7031a1b4c28a8b81033a27143fe8ab1081e2eb454d823900fa2a14056440f832e07e43fe8ab10b0a1d9404d89e904be29c424a8199144a135c0c686d30a2a1c6c5c087890f7e1f6440382c3022606744e288c713a6147c55b8b950b5e2ee45778aad001e0ed41c8840f170f150c36747fd8eca026c4f4825f14e212540cb819903f2) (ReplayFast.packedGroup 6 0x17fc10886fd163a03640b28a610d2a185c0514211828e06640558a6d032e28bc19388b100ae06340b5821106be0bec17c8a4514b215d40a4860b0a5508460cc80ab14da22c404d8057032e1acc3568c07103a028c32582018ace14aa0b5c19b033202ac4f782b50576298452c86110291051e0a28199015629b404d8197145e045c193819d13820dec0a3850709be05ac10080a30cb208441a780af0de60afc4208984869f066c0cc89ef033a270445989d300260b8e9258d42857f051c0b58199015629b41bd82ff0d5e065c5178327033627bc02b854b0a3e0dd40c686f50df649dc1af866f0586172c31886fc8423080432c81970332026c0a3816b015628bc0ce89c10a3601d40b0807b196e29fc108847d086108460558199032e28bc0ce89c100f629fc03c8a4f01360804051814702d6051453680570a9616142ce85fd16962072100c199032e026c1bd814709be14640558a2f033a270428d8367040229fc1088079149e167c5018bbf0d4e17143484211815606641008a7f06f6051c26d8a81032e141c53682ff0d5e05145178327033627bc0ce89c1031a2dd453086110dfa0b0c36886d9015e003c0098a770732127a100c19901560dec0a384db1502065c04d84df0a32141c53682ff0d5e05145178327033627bc0ce89c1031a01ec5ba8a610c221bf416186d10db21f0c05780ad001e004c0218a7707ea127c1dc8391082105ae1bd8197033202ac53688b10136015c28d83670c6e18f433180a30d4a16fc68e4147833202ac536837b05fe1abc0a28197145e0c9c0cd89ef033a270404d818d028e18f4051810514fe01ec2778b750b2a298430886fc820b18dc28d8367032e066404d837b015629b431e80a30d4a17fc35385851162015c28f8375020a16fc31a8b90828f06640558a6d05fe1abc0a28197145e0c9c0cd89ef0136015c2a5851f06ea06343398833107a20fc4208c27056a0b0c15d8a610dfa296430880a309e21a543ec85ff091e19943184145833202ac5368197145e0c9c0cd89ef033a2704458809b00ae152c28f818d0a26143c21f84450872146440e8a7f0ae215b41bd8a49020a19cc41f8c27056a0b0c530860d0df9041604d851b032e06641b386370c7a028c2cc86a68157026c02b854b13a606740cb814513ee04344e488d3020a05ac0a3834f05c60c9410886fd092a08041bd8b830f9e20e441d883f0e2a1b6415f80fd15de03ec0a184390d8a02aa15fc09b028a04340cb819d139227dc082816b028e0c9454e8323057e2aa2100c09b028a27dc086810502d6051c10886fd092a065c0cc832901460c9454e8323155206744e482fd00ae152c28d818d04022074222835b026a15e4560804b09c2103440386fb0f761f6405683ed080e01d41dc8ac50b3e10ba206c19d032e2724222837906ce16cc2f685330b0a2a4c1f7c1bf04510d6e222804903fe1d6c37d80b1057f003c0088b19152508060cb819d139206642b6856f158201c40258c3a82d706740cb809b028a04344e4805703321acc357881d159a15b42b78ac100e2012c5fd4105833a065c04d8145021a272402b851b03320d9c11f8239048e04d454e881d0ade04142cd814b8d4e2e5c3544105833a065c04d8145021a2724123881d00ae066411f81350ade0dec32c81051a45051e0cb809b028a043417e89f7031a06641b781470a1214342478495158e1bf45be8aa50146309c5d0863716e617943404147832e026c0a2810d13ee051c15a82c315522f3437e41498a3e0dbc51b85e7166e1a020a3c19d032e026c0a2810d13920bf44fb851f031a1b44613923906be1d643dc8803107e482c9248bab157e05244f5814b02d61e340a38b1b01f905ae04d8145021a065c55f819d13920bf402b854b06f2141c0b585af103a16ec100837b0ce604142cc859b16722b12100c19d032e026c0a2810d13920bf44fb80570a9606642b7856d026a2b0402482010f522a441f7416b80ea065c04d8145021a146c2c2840d158a0e64218414b831a051417e92390292309c41f86d110061b640ce8197013604344e480570a96146c0cc8367029602b42838049009604d428c85790ae20dec40e86730bda18dc08285850d4d05260ce81970136051408689c905fa015c2a58199087e111428c881d0ae204d4024873a828b026c02b8375033a065c0c6819906f20d9c0cd8963156a28344ea814506b6144437e86b1092a05242968b330cda028c19a84f102d62e8c2dd8585057e2e644d68b3f0b7e08e403c86d116ea1d8c369821903660a9a15fc18d0136065c55a819d13aa066c50685110dfa1ac424a835b028a066402b81490a5a258c599866d01460cd40b58ba309e2118c2a5843900f6052c11f8b150ade0dec27187d9107a19d20a5c6d10f1a1b640a580ac8293066c50685110dfa1254358835b028a06744ea8197156a026c0c681491746091c222816b02ce058c198832d163a2cfc15f86d28293065c55a809b03320de40a483350662028c59f82818b3616ea0a4c5110dfa1ac41ad8463028a06744ea80570a9606340cc83790b7605246138281107e2c540248c4700e215b41bd84e30ce905260cd8a0d0a221bf424a86b108c605140ce89d5032e2ad404d80570a9606340cc823f04722c5459f81490ae2166c1bd8b930146138c33a843f09e24b7a288c51f06ea)) (q (ReplayFast.packedGroup 6 0x28c19a84eb014e1254358854b031a091c11f8239015229bc51f8a4b0f121f642b78775107a0dc43c78166822f065c0cc809b00ae04142968b33114a19b405180ab144a13ac0ce89bb0b96029c4f482c3092a1ac42a5818d022e0514537814706ae08fc51f85710ade299c3e28370828f06640c689e9033a26ec0cb8a2509d60514537833502d610fc0a4846114cd0516123844502d5045e04d8057020a2ccc05584ad1a450416053809b015627a416184950d62015c0ce818d03320414275810f1376045c5378247088a051451f814702d6135426983710af2299a0a3c0ab01360414087819913d206744dd8011057e28e20a2c09b01560514082810f0332134439c8a6a828b06740cc80ab0136041408789bb022e29bc2228247114e13ac08c80a713d20b0c24a86b100ae152c4e9818d042217843c485150fb228e43ba8b81028a0d7c180814702ce292c2c486ce828f051c0574167833202ac04d810f114e046405389e90586274c1ba8379001e07bc58c86cd03661b4c3b680d904c60a6a0a2c0a7013602ac4f48495033a0664082810f1376045c53784450d6213ac0c6851517020b0c1088a39048e059c198832d015e292c369800f1631045e0ce81990156026c082810f137613ac05389e90586125435880570a36065c0c68367045e051428a87d9170220f408b8a3f047e0a04533856d02d20dc452486370c761e3405183310d4e166c5254117845e06642a5837506de15bc1b8878f022d0a060ce81991376147c11f804d0162003c00983b714c905a6117854b033215c42b68a490ce60dc20a2c0ab013604140878199033a26ec05389e905861ac402b8197087e10e45338a690ae228fc0a2823f01460cd40b48148845f066426a84d306e215b453342118022090c0b5c1470a2a2e040574149833a06644dd854b031a143c21f8a670ae215b45248371184e20fc3394105814e026c05589e90586015c28f819d032e06644e28a2502922a3c008821102d610fc2228aaf156e15c409a830700921fdc0824211832e0524547819d138a029c055809b00ae146c1b38211087e11144f98aaf156e1aa4353856d172d08464f48197033a271400882430332289426b82c3092a1ac42a5818d15de202428a84e7156206fc0a28ab6837f14cc6224149832e06744e2809b00ae06641bc8149172a08fc11c8135153615c4557843f050205aa0a4c0ab032e066451284d7033a2714053809b13d20b0c35880570a9606340a480a302d205ac21f844508722abc55b8ab10ae215b44d6813506e22a6c183867306664b220b5c09b0156065c0cc80a302d213a451284d7014e27a424a86b100ae152c0c6836f0fb220f43e783710d02172432e416986de18dc3408b70829302ac0cb8199144a135c053809b13d20b0c24a86b10292065c0cc8a25033a271428f818d06f205a455b85bb028a16144f9859b15621e2428a8a9b0f7e2e0438d8aef00fa10545dc800f07220ed4556416986ea06341bc84450a2a2e2c5774149832e231404d80ab13d2029c02b854b0a360d9c28584af09ce2ac40a28ab702921aa43538a7d0c2a196c33883d68293065c0cc8a25033a271416184950a3e161456585ed100e20245d58aef173a2ab20a2c3790b3216ea053c0ab0136147c1ba8197014e043c08a8ab90c6a029c04d80ab022a043c0cb8ab900ae14b40cb88c50ff104162338ab2814f02ac04d851f06ea04140538634822f0a1c5284105832e0664538811b146502ae04d80570a3e0dd40ce8199015622c453689c1022e08fc1238a45103a15ac08286fd0c6a1f1c31941058156045c0cc819d138205141218a3d0472293c1ac8197145e066c4f78367092a041407d80d701b21e0453041058156045c3c5837b033206744e0823f148a015c04d8a6d048e20742b88a7909be10fc1ab835d032e28bc2a5818d0e261c5493b87d10ce613bc0828a7e828f05840b48d5f01f505160cc819d1382090c1a74117832e06640558a2f033627bc0ce89c114da026c1ba8379028e084403a816100f201ec5278a7f080e05ac1aa82f914b2052437e8495022e08bc07d411780ae06640558147042201d40cb8a2f033a270403c8a4f00f629fc2038a6d02d60be452c81490dfa026c17d8a450ade2074051811702d20514193854b0e221c5c4208803037e16cc29987fc82d7065c0cc809b0156051c1088075145e06744e08079149e01ec53f840701461ab408b816902c229b4193819b13de147c1ba818d06b6103437e816b0f064a4c42087150d2a03ec2ff848f0c621794540440d892a0b0c947440786f20d9c2cf822c86b70664055819d1382066c1ad89ee845f003c00881f1147906fe0cc837906ce1a5434b86010b0a29840df822e822f06640558197145e026c0a38a6d022e22cc458805713a60dbc2034211828e06640558a6d0136065c5178117116622c402b89d306de0844203c6370d0214b433680a30c861b3a108c19b033202ac4f7819d138208441adc011069f28f415fc00f06ea0de40f84211828e05140cc80ab14da065c5178327033a270402b851f06ea063405786fb04220afc37e863102d628dc5998a59180e0be41af42bf8332067405589c1028a065c517819b13de0dd41b38b1d01ae03641548a60842306640ce80ab1382051405786f310821bec5368197145e0c9c0cd89ef0136) (q (ReplayFast.packedGroup 6 0x1012335c5250532182434384af096114662a0838108221d044078b3d0a321e4c8da8c5307f60f642638e988ccb131c7594519871e14641388e868c9706841c084110a4516261c08f2d0b12150479c86b907b60e3c3cd87970e86192c74b45898b12198e13b8e968c2b3b7476d8ed7073e0e343cb87eb0c2a34ea325d1f10fd62cf230ac2771d051846263899b07b110463d18743082113462688eda8c1b1b74745460b9d0a117c77642f184e20bc22f6c0410d7917860d785d10a79177e0e78271035d16ce1cf83ad17820e322cacee90a860f7c03145538522101a2a8c5890a320e3c3cd879723e21fac2a981b08a3315542a881b10a32176a2c4c1a107021f943f480630fd647c42ed855d0361161e1a687e88aeb09dc742451583423b9428a8ee88ad71524778451d8702148c3a184b5071914663f5873e8a2b0e042a183df16a5144e10983ac8a2314442a485411e35144678f85431e5d142e285847b1dc5143e78b85411e1d142e7678eed1d823b7c138850b1dce14360e7839f0d15142e22f8e848a133bfc283c45f1d0d139e22f8e8089a3117c74144b5873e3b9a258cef10a823ba2257c4c70a9a4a62256c4191691127e7788ee30a8210645a48ee888c7093c1134461898e153221fc45f04ee0e043f287e900c61c048f883db082b035461981410ee510461c7864718a5041611a8104881b064c5ba4407834a2af21f7c381162503ae0d280ea87a30e04925439983261032089c19302250e2601f8ca286f706848ed43718a7e1472055c3230155059e11f81668583064c160435d834a2d0a1adc1a10d990d5e01f8d3286ab0c2c406434f87022bea09ac247026902a611d80a8869b0e0c5a0412f801604ba04dc495013507b622285ec83d707b41b981ea85c7125458b42bf80820f4214dc4e30f9d0a1e19f878085030d045b0422f86922b6a108c3831621083624d87e283df0cf457941bf873e210a0b5c3a7071905a60d18381073e06ec3a691ab0f461d0c3f08bcb077a0e220a5c2d302050526138826f1d29051e2058215178505161b28373054904d622280ad12b217b208ec7fb0e91046624885310c41045e1248226820b085c3aa81fe81570be415886d08153163c2d840a79e1a3c8c2008f1881470dcc1b6827c81370b0c31040578a36065c0cc836700ae152c04d80ab0152045408d81170146046405385070a16139c5158105146a0bfc339883b1006052c0cc819d032e26e42c285990bda28c2082c1970332026c08b80a3015602a408d811500ae225c0ce89b9020a192c338852b145215d409a8071009a30ea082c36f020904660cb8199022a046c44b836f0c6e12c4082c7ed0d01029e0cb81990136045c05180a7015602a408a819b0236279c24a819d13721ac402b854b0a3606341b38119069a0c9450f8149020a28d4339883d0fb2111421c8a311456166c33586a6820b015c05386b1013602ac05481150236065c0cd819913ce125408c834d022e028c1918a23064a287c0a481450eba0d440ce89b90a9606341bc8367020a1f4c40181471452059c09a856f146217840df811c82cf01340ff4147820a152c0cb81990ada051c5184149832e066444b836f09aa134c2688a35145228b433885df0d01051e0cc819d032e26e41bc8367037e16bc08eca1b0b0a0fba08cc1970332026c08b80a3014e02ac05481150336046c4f38495112e06744dc86b100ae152c28d83670232202408e813505f608fc0a2850f09aa134c51a8a290ada28c42d785850ce21a9a0a2c83f0a96065c0c681990a2a19cc0828a34823b06640ce81971372063408e8515087e11145148571146104760cb819902890466053809b015602a408a81970336066408d89e7058606744dc86b100ae063408e81350232051626a84d3146a15e45144119813606640cb80ab0152046c0c680a70d6204540ce89b90336279c161811d026a045c0518495112e015c2a5851b06ce046451a856f0aea28c42f08585196a1a9a08ec2fb047e309a08cc0a7013602ac0548115032e066c0cc811b13ce0b0c24a819d13721ac402b854b031a0bfc3398c27107a091c11f87d9146204d421f85711451045e053809b015602a408a81970336066408d89e7058612540ce89b90d62015c2a5818d0c8a13a41948117146a135417f8673107a20fc3ec8c27087e111411f8a29146215c409a411781520ca405584e90c8a029c04d8115032e066c0cc811b13ce0b0c0ce89b90d62015c2a5851f031a045c2698a290ada15e45188135048e0bec1068c270a62213451386970b160ebc1cc8a2a822f015c04d80ab0152045408d8105065213a432280a7032e066c0cc89e7092a226408e86b113a606343c488410f961a5c25a85470d9d04160cc819d032e26e421f8445145215b451840a98156065c04d8057020a14b4054810f118a49b2054c057020a2ccc04d80ab13d2274c0ce8197033226ec4538a250232045c00980a909a612b417140a98156026c0cb8199144a274c0ce89bb13d2045c08c88a70d9a004c0088057020a14b459988a50cda028c19a84eb0b96029c16184950d62152c0c680a9028a209441387d9184e10fc2228a6714de15c42b68a48828b1fc416184950d62274c0c686230a76161c2f040a9833206744dd809b015627a408b80111472065c5128057020a14b459988a50cda) (ReplayFast.packedGroup 6 0x31475b84490b661b14142921115461a54188846900d6295c0ce810f097e2d9a336c311248516ce06280c7089e2d5c5b3811b0b65185629380090c2a281463446639dca151c77544b593060f62053c0a71d8215d4236847908ce198a053cec1096a029c33646c5840a1a5690982ed0ceb0ce40e3466d8aea15a433642218442071c1a185a88cd7145c23340a7814e15a624b8466885b1a6c32a41ef83ca0712053c52f014e12d476085750a4a11545b380c713422a8c0f78b57050a10b42b48b650cca13f434f864f090e0bb45b6848909320bdc18886af16b6295c21a88048ccb14942d085670ca915a627d842a885b11ac23b866283df046c75b40a7896a14bc760866503de10b42ba844709e62d942438ee3014e12641cf8b5a83df15d40f744e7868a16a20f7c527088e13cc33a84870912126424d849d16b62dac50381ef15c219ac2738f0c83df064c358844716ca10d42c289a10a0e2a8c31b84ef0d2a07bc3288b6f0b422db42fe856910962d7426f87d88d2b2d5c74f80d916a21a5434f82a906d60b1c9218add14ae14dc0868eba8d2b14942d085670cad1a462da821d0b4919d627a842a8ccb3b042ba86648cdb10b45b28ee51dc61004775466b87662d6c1cf83a71b15199623584f3088e198a25ac1050a5e3b041f88b490a9a12f42648665030a15d42438447093612745518b6b140e3a7c06c84b51e263c5430d8f0c8ccb14bc2a684bd1d8215d433244b587f615d431c8edf073e098479284b50ecd1996223846b0cc70ebc17a89fd16b62ca463446098b6a16822d9c9a11545165612680be8aeb15d474a826f1dfd16060d7855395321cfa28ec3470d4d145636b88268a1704dc267450789e6133a101c20504060bca273c3a11b1913468f8876f034512d68ee87d7035e06c42ed81c903e6197c0e189ad0b0112be13881a2893f47748e287d7035e0e3429b85d888c332b42ed43ef8d36186214bc74104eb1db40d1c1af03924b141304105870204140d18457052e0fbc0d082751db63cc478e85470fca148c3f488170f4647fc789847b08fa3cd475782990a1e156475e92d11e6d09d622f849f08c2117c0d083810fca473c23d847d04ea39f490d8e8688c3117c230849f9d26151c746446188be06841c08e930a461e8c74591ff1d190a5e1f784d1052e12bc24f845f1e6214fc2a28f2b08c23cda24fc49f1d26131c29f854d1d2112be0d083810a4a12d479887e5102e11ec23e8f351d5e0a6430485590d0e12bc79b44b583420e04292845f1d261f9440b847b08fa3a5c73e82990c12156434384af1d310a5e2688663052e127c22f8f310a8a3cda24fce930a8a3a6214bc66303420e0414b8f311e6e1f9429188170f46127a256c26f0aa5127e789849f18a60e541fd83a107b2364425e851505ea3abc23582750532156214bc457093e117c29284ad052e115425e82f508da39f2256c38103421f948e782f10a0d0fbe2738ecc834712d428e83ef1dda12d408281a30a1614742d9838103421fa48f88595039e06bc138847b08fa3a840e784ad1ddd165625a81050346142c28e85b308f611f479385951d5116ce76d8ed50a8e11ec23e8edd0b663a7228ec1051dd5142e08284b50346142c1f78105096a068c77181a10a39142e2858ed883470e042938ebf1d963b1c0d185470a461fa43a18ec902d6361400592551d6a068c1c0850e896b041476084b50cca3bac29f85450cd60fc435c8ef08cd714946368f2f095e131c1ec846924a1199625a806307b60f5c25e866518de1852332cecf096a018c1ed83d7097a06841c087e923e23b9c0e786dd08d2312417a46638a4a12bc26383d90a0210c225ac52f096a3b8a325c3a10719142e7988f111e4614341388efc87df151c77243ab8e8206ba082ceed1d820eac285810504ea13441f7845f0c9611f473e464b8c1a3b9a1d5ceed0a163b041d581051dc63bbc76785950bab11f474f45958702149c14c864b0b2a198c3cd87f310220e3c1ed8ee7039e186c0dd92cf0baa1d142d5865f23ba2ed2331c1a12402143c0dd81cd039e36345708eba8c973c64306c1cf095916ce0d083810fca473c90d8ed08a1f010400044ad853206ec9568bde875704141d583ef08320f64568849f98de117c62443ef9e26117c74543ab820a3b0428585b30c960eac7898419095a0f641ea8f2b098e0f6c79b854100c50eae1d583ef083212b423e83d907aa0f6c1c787932356204c64a8eab0a8219921f7c3ef1d4a14546c581cd164a3c321f7cc6701ae0a641f78449093e0f642a6899b0a1d127e263849e87df0aac37c8b50875706842c283810fca148c3f48063102e1d0c8f883db071a0f5c1ea843b097a106463382f509120eac75285151b16073430643aba402068414c91d707de06ec5ef8333039a072c1d5464b98ea162478a461588d20bd21d5c21707561e9c3b045b398aa3b4c2c4c4190a332b441ec41059d82142c305810488231b943f942ad8dc21e741ca4297818a39f213acf3508be3a5a082c615082212d428c81051e4a05a61cf838d037e1e4a082cee50a96161477381cf073e14342d982ad02d209d414b8104896b2d241fd84b50c71146679a8f270cc61432208c4111dd91456062866c8823185428a85890c96146420888190cd63aac062866d1b1e0e84338c38d0cdf4a341ca466d8a4e)))) (q (q (ReplayFast.packedGroup 6 0x150489a4649a0760b94324882f10621d0c3b7838b04c60e841378da2907f0f6c41f49c5813e00ca4e0c9c1018e420c83e8a55073e266c80c49c1818e26ec3ac90f9137b3dec1378a55206a231c3a08835035e073c862475994aa0e7c4c2899b23e248043b790331e9a03141378fbf035e09843c587589377031452a903b118e43fc4dcc76d1f0209bc41a82611fda0a44865499b807a1e3c1e887a5004b0f6c0128bca930b0e7c3d2879b12b32f2c3239280908b131c1ed884491a71e2c0e787750e89231e1c192e49167150436748a794aa43e4414c26f223220a481a4899839e06ba41ed1830a5a45fa3ddc7bb222120d613782968f17073c3c547f7838e0b1c0e147e784ae2072045c16101151e3e1c18b428f170a440dd475983924b14814454f853e071a045c6ed0e12022a256c2fd0fed022e0458c7701bd112e1c587930fba153c941412b982a282205ac3830cd20f541fd8421087e14b422587590fce031c06286b90256027c04880b5103a1e3c3c583a3230245548bf8f9d201612b486f478f94aa37e47058dbd1b3e20d4706475987aa10841fd8a55018e20b43ac444b8a5a0f5421083fb08961f9c06380c50d7204ac04f80910f1e0e843c5478f87aa0fec1c186f1073e1e3c5e5481d8386071c16381f08f1f0e7c1c18a550f3a46d48ee87d50f1e20743ba81af04de369240ec1c9039e070c6ef88990fc11e3e7018e01245e07240e781c31bad1bc652a8dff1c2637046d188351c35112e29683d508420fec1c18a550fce1ae422589f50de11d6e84a81d120e11bc61c18a550de2373221fc66907aa0fec406843f1bce1d6c3c780c50256027c048878b0746460a3c7c3d508420fec1c180c7018a1ae4095809f01221e2c1d1918122aa41543c791868f172f2c3ce86e123ba006c00c878b0392076c0e18f7101e63f823c7c54510391d6e21f90a1087e379c8478283018e1ae484d83b31ec640748518285074609cc1728b548897112c29f8545217d112e85d8541218110fe1ea83fb0eb610fc1d08bcb0f3a1b848ee91c50f16112a2f0c1db0bc1112e1d083d50256027c048801b0392076c0e18f71100a43c221fc3b30eb60f5421083d70706295409582830122112c3c7883d087e37ca41ec5450d7237da3c7ce051bfe1e3c6ce444b9c3e380c70a8da7089609c41cf845f16b51d6e1ea83fb0eb620f45e586390f3a1b841ea812b013e024400d81c90386229c85a81d120ed229e22f8f5e907b37446e6878f1b2d10fe001883d087e03146c948998a7e151435c8e1c907b09c4001843f080e0a2414881c71b3120e613b87ed81e61fb23acc3831b92427c84e909b0a7e1d623f3c0b302551eee29f91128f17000c0e692050f76006a3adc3a10d6b0e7c6e64669872e3b8a2cbc031005e0e740e492828ac7148c8d887df0e861f9c8ee856307150e5e1cb86b507b620f43348ef31e063a246c4826f03b603140d78ea30b2e1cf2334ca550eb60e5c35a83db107a14b441c88990cd20e0c1cf92810f261e6c3a187dd23e21dbc29188a704de3a446c181db0f1519a66c684c7074219a4504489991323be241ec83d1d891f1e14a8d2e8d6b000c1eb812b017e1ad41b692408cd31e4c1ec91b50cd10e5e40683830a5a295400183971d8a3bcc6318e891e063c14063826f1d7220a478584c70f8e0f6420e83fb05ea12744ff8c53039215843ce4397901a0e5c1ed883d1072226477348a7835e09840e481cf051207147674899898e21161ec883f87f6305a41cc3db070614b452a883f10724a0241fc3830a5a295400185271d1e3be492a8f211e5209bc4148eba907b3b243fac39f0cdf19bc1c547c787b210c478385010a7e16b452f87f50f8d20e63a184b10a4520d6137882985ca15048e94397901a14b41ea83fb0706295435c84b10a461e8c1cb412b800604ac411c82300dd2076172837a901b031c40648198a7e101a256c53f095904ae00183d7025601b2406c80d0eb520561e987d08f3f486c3cf8c52901b1e9c41643ab86b60eaa402c3a113bd1ff68f886dc8f1731ec2a7c54f0a75052e3c58517075e02cc001814a8ff70e845e547f9874633343e447ed87422c023acc3a316691a3e00180b30d1e0254281818706c20d9410487588d1f0fcc347414b825e052c019468f8166000c93f868e8fc72bfc1c745978dc61f2208ec597023a0eb23dbc3a1039a03cc3db8a088fa302cc3c584f9012d1f3e29f91208f97148409747b7942200722b1c7b70ac51f261d181db14011f1e29283d70caa0f6c8cf47c5839231ca3ddc1f3013e01ba3d3c3f10a5d1056001827708291e3e22f852f073e2d241fd86388f1702cc8e680970f030d140c345138a2616a23bac39f23ba47143ea81ad2502156c29d476184a608223adc043014e3b823acd24300d51d560208eb68e8f1d9c130473b8a861e4239cc25504b601ba20bc41705e91cae18a820881ff0b3c07f456b8ad63b92394c199033a01aa38dc0e113b51c46186827e8dfb3b942a18ee88df70e7c1c092e28deb2fbc5e5460b8a4a0fba053c2830c16029a36bccd517bd1b4e1cf86d180820e0428786cf0f4a1e6c55046c58f4a0e5234ac5250c2e197432a8313242519d619b82f28c2b071c66f81c28b670a5474f4105866e19d2075c61b01d5029e05381050a5e3b042d984750c2916ce2ba8003018e) (q (ReplayFast.packedGroup 6 0x29541c186bd0dfe26e4063805113de1f4429690b5204622cc7b347d194aa26e402887d1216122ce22f89d48fa30e0c52a80010f4a26e402887d1116642e24f7c051016a39324dcc38300022612374c45f093d01568b6852d22e1014637480c500aa26e40288a0d1ff101463748383018a015406389b91f8200e40d080010f36400c2968ffd00a2266c7ff49b9818a01547f380c5018e1ba402a81a1070626e44c2800100723efa4dcc0c5018e1ba402a81a107063f2401c86cd1371279e0628e408dd302d402a80c51c7d129e4f78f7880ab01544f390f880a30e0c8aa81a10722000c8ac90471f1a14b401c814322ae471c35e81fb0dd247740d68c7b00a207246fc809f006600bc25383ae8a07140c0c349e780aa031c50189e7144a0e5c13881a10706289c3668297218928964f380c700aa06841c191151ef640d4296826f007228948884a2b8f16073c511c74523ba1bc2501c0c700aa06841c189e71446280c3668a27807240d2511cf9d04de288a512c1fb2379288e0d0883d03f646f401c905493cf01544f34a21a0d214b483247d1898e0f64334c3fb18a5015602a87d10cd228361c18959007228341c181a1000226147c9404584ee0112506c45f0ec919a63e8805503420e0c1388a0d0cd226141cb8297000200e450dc0c72051283602a82710fa206841c180c714061c0c3a186cd007201147a64a0384e21db414b82f12195011622f80d5008a0e3a3e8c055016a28343348a0304e20e5c14b8e5280ab06841c18a1b00aa19a44c2800100721f444acc0c720651f463a6878b0fa2031c82047d1816a14b43e88839818e3d3202aca1b107245c40d080b5070614b48b680c707d607ec02a904d00724b0a41cca1b227214b40d080b50706031c02a826f207600e44ac91bc80ab14b40d0838300063d547d6883900720fac0fd8741238e0f440d686e9073a0e8402a4a1b941a280c334874d016a1e2c50d8a1f8a5a399a50dce310fa309bc3e84a0d816a3982503c69b0cb9281613b9172940702d472c47658072068413b876493fb3f94061903293ef0fac8fb49f5807200024f9cf5b0a5a3d5a4f7c1fb186527ae37f876693d302f401749e7816a396a4eac27323c9274e8ef826293933f2c2968fcc938b09bc71c49c184e20a5a0efc1df035620224dec52d2229266e1f5928092b307ec89a48a784e209bc7c34839870638dc40ac0390d9901560e48da3138a01523e8c741052e06c43d3d0cd03f6394a376c26f1fda0e7c286838d1fb61d0c41a439785e2478c3c540878dda021a05ac397016a43e2391c1210e461db221fc61b052a2e321cbc397016a44547bd8273018a3f9c063903507220a0c29787a70a9a10fc35c84bd00ea05841429119030a0b9454f47918eda098a05ac791018a02d41cb8f791fca4414406907b107237923c8ca55018e02d41cb83831ef24414819845f007a231c8fa86c90e820f6c380841520f51d663e883d88cd30e7c3d1874312b102d61cb83910cd202d440683db018e03143ac87911fa63d7c6e282730fd91e4613881a507061e4440a845f071e1e6c8e287050ede03544538c6a902b09c46cd8a090f361d0c3b7829713791e466dd8fbf0fda3d323acd08900063e1c7f98df304de2052334c791018e031433480c7034a0e0c80c8f5f007a231c22f82730eda47d413183db05ca1ae48464669933606941c18759007a231c36487410eda1c0433489bd9eda0bc479f47598eb240ea4cdc271034a0a5c3a188c71e9a117c1c6839f20751e461cb9089018a031c1cb8791034a3e1c8208ff321a209bc4cd4791818e0e5c0d28f870f2241024ddcd6f0de1266e14888c719f1229e08886bc902b0e840798a090f261e6c371870523e2006406881b1013e05040f9806a8f971d348d2466988be15448fa46498a7e1b3a2a8c3db0829112e22f82770aa10e5e1cb907d089614b440a83db072e420c94091c5210e421452a89ba882313341ec4397889614b40018669018e031440a86d5072e1f2c32491131ef644442d68fe71bce076c1d187c9082214ea324c52d102a0f6c0628a55073e4a043c9879b238a1b8c3ee91f10c92229c4cd86f103b637bc4ddc38314bd266e7c1922f03b6366a453d1f11f0a1bc40ed8df0872f112c40a83db018e19a452a8391072e229c87c844b018e20541c8839714aa19a41ed89bd114f0e7c60b899b081640fa40ac39107ae0f5405a84bd00ea10c2378c26f035d19a61c880c7137619a405a910f21fe000c29686d50f960f6c0628383102a131c37889b907424b6a40ac0c507b20fec62987a313711f2e062881507b2107c3e54831852220a60e68d6f035d1f2e17a849d0f951e464638834889714b41c889c10cd202d421083db07b2112c06380c5098e1f4452a838320fa42148468dc50a821e4450446499ef23f943e48de4889719241c889c10cd210841ec80b507b614b41c180c71052031426387d108963e344539156889729541c1839f25021d0c2918de503b6112c88048298722270433480b50c92031c21083d907b614b406284c70fa229541c188311ef620a4888483187064a043c9879b0e861b8c3b78523105e20c47fb8f8b0f9237da418c2e50a82098c1378f82905f41142a0903c8c930e444e08669016a43fc296842115be1a1c1ed852d07b2443c06384a9018a131c3e8913d0c92) (ReplayFast.packedGroup 6 0x1de451589f28b4f008c53982910342152c3a383b907be150c3ca929f00761fb43c58a2b0e9a39fc71587432546169a3f6cf5504de0e042034747804629cc0d083810e8e1e2c51591ab0fda1f823a3c02314e60a441c087471eaa09bc40c8cc70b12419a539cf511456416a4f1c35b03b61d0437844178e861ecc4f1838a86fb286c063837d082e40f21bec37d018e3d34522903291a709bc4694a4584de0e0452247958342150c1ef879486fb286c063837d082f14b4820437da0660df420b903894e309bc53844179e9a0fe4519826f070229c413783811992234c2a0906d08d2105a376c6ed016a39fa538c53f11a51c8e391826494df0d941044a6d808240f2535c547227d0f2e0d083ca94cb29540004a618a8e148a266c4cd07ad297e296912294af14b47d14a51893e1af2525c0a71c41292601190fa941b029c71149e787020fac01b91f4905b150c7bf47ed98f2150c29f8f530b123d622d3c0551b29130e29f85a6882f105c26182f48b4f169c91b47e783424a7a3e8c38123e91c86212822318e61c843f380988f930f7c2a1929e8e4310941118c73013200ac1cd41218e4204823cac03f253d105e20b83d88dab0cfc11340b593ba02d2369c02320fd1a2e1118a63084a0a0404e4551807a1922286ccd1016a3b020dec2910379142601e86cd0e9a1b3c3c5853f219d106e68c80b51dd51066172912687f3000c20c858907aa1b541fc437d804640da0a5c0231ef902d620d851880ab0fcc416405194aa0df2011c0550fa202d4028838314aa424c84b852d018e4264847909520363d8422f839f0082008a02ac7d100aa02d40288a65029614b45348a670a1203147fc450994ae09dc4fe80410342117c1cf850d071a1a2c3ca879b03921ec438291f10f1e47944f3841507b62c8480080c51fba31cc750414b818a3ffa02aca510fda06843e880b507061b4c02a839f0aa214b40a5845f071a1e6c287895882970e7c06b81a1016a0e441c18a5f018e010428786bd07a21e943cd86e107c22f2c1c687c91ce60fec2018509029638122a8c6d300aa0e7c06b81a1016a0e441c180c7209e010428786bd07a21e9437083e117961f2473883fb080638040a58efa80ab068405a838300aa117c53080410eca1b2435e91f51cde1c048ee85508da7068405a8a4b0da63e4a3f6c7d1141a014405a8a490212035c0d0839107064594296916922a63e4413b839f08be1fb41c686390eca37f43cd83fb1cda1e3c0a58ef6949f03147ea47d1816a293c52a80512126031c3e8901a94d303148014a67818a3ff2532c0c51ff52986063904c94bf031c8284a5d839e46fa52cc0c51fc9295e0628f4094a302d487c4a4f816a293c0d087d112b1293e05a805121f904762d6811c9497031c7a74a49818e412a523c0c51fa51b4606380c51f75182e34d85250caa1a542f1860a816b1b4483e80b50da228ba522c54311a706943f4840723e2234a51fc0c51e7d28f60628ff2945f03147f34a21818a3f0a05aca21145e1b4405a8a3d218a0e5c8874a3d907a28ac512d0e10a5a438a05aca21144a1b440d28383106a1b3402080b4937b26f48884a39a0b214b482b45398d661ac429c49ef93de44aa51ac0c71e9528c629f912c945f28845128543145e28ac368838304de06943f4840723e20a243788d53218928be368910e944b1b44028910c94431b447bd4a03818e3d52347c68f029503460c8819301a1272604d926b01f51de60638a208e8f031c83046ed818e3d4a368c74714062894517839f0dda1b444e487789067421429690888ef3031c518852d204d1b461cf81a50706117c139838d0f361e5c3a187050ede1fac29180d504c2098c2ed854906160a6c19188330ef21b4417346ed944a1bb4517839f1393069436846ed94061d1c51a89c908be031437649c9818e03144e44a35946a14b4517839f140628ac06390412052117c5468834946b1d1c51a8a37818a3fba51aca25146a0104517839f14061d1c0d283830a1e28ac36687a50e822f2c3788403080207248668ee918e644fa51ac7471467031c81e4a2f944a280c3a38a2f0a5a28d485a80c7018a117c8118a331fb128d6517852d144a280c3a3913908be031c062903b0dda28ce0208273034a0e0c28786cd0d7a20443b686ff0bb61764130826301aa034c14a82e5013649e414d4a31818e4092517c7472269289650181a500a20e0c506839f144a14b451890af018e117c1398a2f204128c6512852d141a0e7c501805104de44bc22f838d0a1a1d0c41a90c8945f0e343cd87050ede000406a81118222098a516c52d227128963a380512255280e7c0839f14060694368883893df14b48974747834a27bc3a387d180821f42346c3830d191f8e3f191e48dd71bac3a049d58f92076c371873d0de1234e6b086f08e8f28344f780511406420413780c51fd6275401e8ee5144a14fc896874711a643223a3cc7314c6072414487750e8d28960d2805107061f7c203877505120a440e481c5219128360289128940701447bf49ef834a0144063903b20720e0c2a183df0d1927561cf81a500a20e0c1e887d10d9e15548de826f1efd1f461c18b86816b031c81a40518fa2014405a89d5007239324eac0c700a240624dccf49007238b2459d09d0a5a42823e8c7d100a241f23e8c7d114aa01444dc90948fa3))) (q (ReplayFast.packedGroup 6 0x29422a8c10b000232ac22481a10702158c7fd80b50b123a842a890008ac71d1c224c0010216293a20bc10b000227f21fcca551685042e062810b0002031c7df41bd868e167c509410b87f200040858417037a117c137852f093e0e040d285ec837b06f42a58001089106f606281bd00023fba0dec10b008206943e4410b87f2042c00081bd0892117c1398a37148e158c24f852e8ac70004139876704c60b6c1728525018a3fdc26386b90ae6196a224ca3d018a14b47f7410b82160fe60008a3e821706f4085854b00020e041fc8417089214fc469850c8a5f03147f6450d818a3f6a085c1bd0a960694000838107f2105c13784490a7e1fa4203835d0526042a224c0c51fe1105e0008a46837b00040628fea823b0e041f581fb0ac5044e01e811c8217031405a847b1d61022e1c089f68003044c00080c7037a40647af9085106641ec296845f04e60a0c085808b008229541c08b2f0891042e0de80c7000240647af883320f60a4408541bd837a105c04541bd837a105e52a80c70002169c80c41bd818e00041c081bc821729541c0845f04e633743b4876d0e121c0c36680d50216037a0deca5520323344840907b0a1a162401e90870d9a1d340de4415852234aa1bec1bd042a14fc5298748851f0a647cd416b85221b2a08ec38123ea0f6c22783d68117022c000906e8117044c000811d1d82000452a80c7070240648408cd1007a146436083fb0115047605a908082270004369411184e6101a02ac27708be05aa022c53f02390006088804500aa044c0208001051d05ae1f087e2822705ac0898111008a015420b837d0003117c1c0876500010df637587948003117c13b81a10702000c36680010d7a47d43a0879b0dfe0f6c36e838d01a610540e4839d01e203cc1be44179d0e02d47c8416b8222011402a81a107022d0c01e879b02d60a3c0d083810d7a1bfc3668741000609dc22f87650dba47d41c680d3039207341ed839d01e210541bec0351afd05ae0b5828f808a3de20b5c1a10702044401e86bd0dfe1b343a086c116861e6c0b0804500aa000c13b845f0dba0e3406981c9073a03c4079860b006a375a089c045149104464ac804580aa172c0d0838102d6011408882f10ed21db48d586cd0f1600f401c8041225202d45064111808a01540b582710b96044c01e80390082283405a90c922520a5c7bf870308be127c06a87670221044e02a827103420e0436686bd052e432c3748f6c808b015402282f10ed246ac3c580c72075011650d80550a5e05ac089828f04e2172c14b87030e86031c37689c71e9a117c022838d14960e741cd84690ef10a3e01b803f1466031c7249039089e1532089c05504e206841c086cd0d7a46f43a0876d101e0a5c37f81af04c6098490d8a35047a0bec147845f093e034c2ed85d90d5e044a0b5c02302d60bc43b491ab0f1644720b5c41706fa09c42e58023106a00e402090c71cba446c14b880d223a3df43a18de908be05aa41ac023218e09c40d0838110691126227844916cd278e22f91e4939f151c3f4452f80aa172c2a5852e906b1b3414b46ed8b960ee405a86ed008a292a3f6c45f139d106e07980d2882f008c20b437d84e206841c0802308361b341be876d05e1106e01e8417818e40da1bec1a100461b3414b90c680ab0154324837d00aa106c20b8795808243f220bc41703421f2420d805521f9106e20b841b00aa1bae05a8ede8837106c02a8649a20214b4882441b882e01543ca90fd082e152c0d0838106fa00f402a83f90c92440a20bc055149108861d38a0080ab0df402a8221082e010401e841b14563a1405a8f7e883744a405a8ee6882f08840d083810d9a1d343c584171dce02d420d868f945a44d220dc1a10f9244a220bc1a107021b04384829102c2037a110c02302973df4515911c80ab0154347805506fa052c1108109082e02d434587ed0a5a106c4f785472289106e375841a8fdb106c1be81090296088402a84170d1602d41c088d30a1329ac895441b80aa142220bcee90a5a3bb202ac37d0296088408483810a96106c7b6826f1d9e432c05a90c900820f7c2a189e3082e37543a081b103f60154729441b82121fb420d88350d161bac4f9c543146120d63f6841b148a3b9220dc54b07020fe4538841a8fdb1fb441a80411efd20d60d087c91efd1fb605a8e848f9f076c37846eb8702234a110c1a1070200f40b086bd0d82477411085090de20724305868fa19a14b486845099f0614b47c34221807a06841c086bd23ba1b040b0854b0f2a088437881c90c16432486583f90a11182e0e2828923a108863ca803d1efe152c0d0838107f219247c2414b86fa008c110860b103201041dc81090702035c011854b223a052c771826f13c637a43478e5d03f646ec37581b08c170df4110804103420e0401186cd0c1627cc41a8a568c170df4110804103420e04364870b06ba1ed40b0810900460f7c2a19261079e102425484b301be0a548919121224e182c8924221804620641c0854b0fda042406b802302963b8c88d90c704421f3c4694221844610844b583d90442027427b818694af43ac29690e893e7295c7d3481994be447a3f6c3810046052c863803d0fcf068436688348d871b0c973477988460bd23a3c0410a860f7c3f345a787be150c020929e86fb0df406390330b4e) (q (ReplayFast.packedGroup 6 0x842e482ef0a15008628f851b032e0dbc1b3805700420bb21bac36f06ce1882033c3b907ea019c1ed8cd103e60dd41b7837906ce165c6738c1b13b22af61d38d108b2f07cc2cb4621818e114c17680568b2f06740cd8596853b0a743104abb94aa1e6c3cb87430ede1fac29182630c7e176a070c0e11a752ae61698158956f005c6cd421b83c6086c0e14ab59daa3b642008ed29567125c17a4ab186c60d8413e47cd86321a0213cc2b104ba09e22fbc491002a14dc2fb80ae89731f3425c4aaf834e0a92556c88100110c6e18d82069553094c1034aa5919200224d8c8c50011269602e8ad48f7b017c0ad475d80be0fda0d0c31704f9011e1c181cf03420e7c60b89a513622f2c31c879d236a13648ee81af06022a64023875d07821f823aec43d04820fb43de875d03fd26c660b855b1349260e19881748ceb0b1433a4221a4f6074492b8220930307344d881ae901743dc81784b321d91f261e984ce8a07025428180988f4f173c40546fb84b602f200ec6e1039a2bb400e46418b8611522f7c33f049e0bca2f0c4a50c5915560d086fa879f125c25a439387460e4a0cfc19f088e0f3a0eac1d5035d127e24b849e879f069c67283cf033e127e27982f4879f14a4293849f093617e42f9831904fa0b341678517034e33940028469093227fc863855521950d3e01d83e1079d067e0d38f6d034e067c86a906f218609bc3e4864107ae432424f834f05b64ac45998931219a0f7c862434f869e1c0c3b681a720de2744861434f834e41bc861826f0f92115c06a898113a6127c3e481a720de430c13781410c820d3c2f781b1034e41bc002852703e601cc2c187a6869f069c0cf90d520de430c137834f0c820f5c864849f0a52001429385f5126219dc86683e30bc126060a08981000e069c16d81151551067e0d3906f218609bc3e48457033e1c048e780d5154a098a0cfc1a70c820f5c8648549070a067c3f24981834e43140d3898321aa127c3e4906f21863db413789370bde19044c0845707ae432429383df219a160c0f98315167606c41b1874105de1c0c4b180d5154b05045564983893e1f240d3906f21863db413789370bde3394294865508ca13f417a434f8a52001c22a81a70c82127c861906f0bd20d3c5528930869f127c2f4834f034e3db40d3864107ae432467290c320de09bc49b83bb0a4224ca1a7c1a70c820f5c864849f19ca430c8378529000e126c22a834f0bd23db413789370776260c4994aad834e430c00382db05ca2aa609e9028954f0c3413e4aa584de3db2320c64107b60d3e0d390c320de14a4003800508aa115c7b690c504de0e3c1a7879b03921c1406980f1006a37540ed90ca8c830f6c0d38ce5073a126417a87c908ae43141c78793236a11d432047c98a52001c22a477389fa1972320c395218d127e0d390c5034e434455281a720de430c868849f073a09c41c6879b0f2e1dbc3f585db0ee631ac223865f034e430c83790d104e214a416d865b21aa190414189368ee7127c0d38ce50a52001c5618454893f069c24f90ca8bc306c43b98e52893f069c24f839b218e430c83790d104e20a0c496839f218915560d3906f03d637541d181db11cd127e0d387c9218e0e0c1fd906f21a2430c1388005033e149c862839f125a2f2c3ce91b523ba47143ea849f0fc206bc0d892810bc207240f9855507b6375401a90cd059e160c18c827e8f93069c86890c308fa11ec15587c921a6186c234862d12a11cee39d882a954b117c7b64aa3a22608548624a9f842a440a54ec3a1039a2faa053c043014d1036196840c939f0e144e74a61870a298254dc3830d99143e1c2850e95330e0c5b44a93834e4862510c0c714410d5635783549523069c5704755807e1d52054c43701512a3e0058f8e951b150c93e4a8595021602541c2cf04fd2a061378f7c898b13141ec4a7f84de3e0253ec30f05d9069633b8654822706940894a798a5a310253bc03d1d9d10560d2841494e7069c0044a718cee160a012c7a3004929ae32f81f30b0529a68b59175169239d2533c39f039e2faa52fc54921f9295e12c85b893eb0e044fa4a538a82447a528d1270a92446a527d1270a8a4482525c6770af5292601f80371cd9291e2a3854922ed291601d8e48947b15247fb4a3788be34ea371c6e3140120561c08814946b0b1c1534a3386921aa2518c5491f1528b601a80311437095c0f44a11800e3102305c6770c162cca506c6770bf527f607980dc93ef43542a290ce93df44cc2a2912c938f2fd48a1495992b215242a3919692b3463c2a2918c82d706940b54749834a1d22469c007243120d62a28ff6901b094c39547e38a7e464a3e4cfdb052a434a2a8c2950aa1154e2a986f08e9313443f44709807a058438486c8824300f40b081210d911d1e2f9831904f91c2638580de8ab3205c2ac46ed807e3b3a375cf8519061622369c54122911b2e5088a008d870004003845188a214aa305c6550bdb0cf435445a7884a088c2d2457385a21d4a2b1c543226515467e782912061105e172908c82270a448e04001818a0002085c27321550006085800100463fa2085c10b1ef2105c0628112889306840e786c2822711240d0810b000215447ff852d14d2117c2b18ffb016a044c75045638892042c00085511ffe14b4534827708be299c0d083810082) (ReplayFast.packedGroup 6 0x445a58eca99033d2c6e1c286ce962f14a400384f308a92c560d381ea819f033c0668872960326bc4cc85d1127d1d1e294852705060b3c3a34afb800e00144b1810f13612b9e0d38f5d1ec6365c7b383a703a2239a56dc3b310e22b9c6e48dcb073e2b6a573c1a710e2074483983a715b725e4299897690e323c4479853111cd1cae00280310a52149c0d3872b04120dac18e81e710e225ec2fa893f11ea00542f74ad186260bba561d097217a09cc7b44abf92da164c4894761845e0d2423f8186861f0014105830f0ec12ace2cc8a1287c7152c0fd83e316551d863b0806c94e343e488c82e52069290e187820694830b4c002807300da09440139232945315c41054a07940e09bc13b9170940f3ec41388f928adf0c742b7825504112816503826f1409281e7ca82711f6927fe21983bb082527d60d38249045127764ee901893e725a44b385cd12c127b645783871155277672481fb207900b60169232939b241c027897e938f01240258902937f149c105857b04aa081a4dbc00f01f52036002806d101a01ca4b7c33b256d1de60d38f451eea0a447cc44238a52001429381a70a2e125c483849b09321274238846f12160e6c48088790556108c47e877906ce00c412b81e906c60b340c588fb0bf222ec2e880cd01b23d12211c4230332001424b8907084a02d40d3819d09361274238846f1202242c43c82ab11fa1de41b38031025e095c04783f50b7622ec481890901b20e1c298900a8ef3069c0f588dd0a6e005c3b5cddd1c320a4c6ff4729848e02ba38fc007004614aa35fc13906220bba33ac29104bf469457380de83cb16b412f87d083c7078c0f281968c230c7c92145ef8b12371c6e882731b2d16262c48e0504ee36722c4c27104de36a22b2ce171b9a09c46ff45638b8a281a290cbf50ac6271a28fc1b90a331dac629450992de14aa010c021156512fe01085ee879f00841e744b5804212d224fc021093d116e010867488b3008428c43cd80421de21d8c0210c210dd6010858884070084101436f80422b421b3c02113fd0bd60108ac285e7008425f41fd804215920cec0210a41066e01092508333008417a419780420bca0c6c00120f905f64fa8e4c82cb05f49664163871e03d68e287de80e3100c930405793e61422010c0f5160200840b180f500e20dbc1b382ed07360f4c02b416382c6340a010c02119fa01c41ed8b1a82c700840388cfd07020f6c532879b25023442090c39f07a1008665e803d18b233f407a812115b601c4010872913ba26dc1d84121807230ea07ac9cd19fa03d403883db0d7d03d668e807107ea058c07a8197033204dc1b7836702420bba0b1c3751a3a04860388cfd00420fd458b8b1481eb06740cc800315f5022e2a0852280e333f403886b9024101c60388121197a065c0cc84ba80ef115c55f407180e2048403b851f13ae01dc38f838100721af437389f50f6a065c0c68199033630046848c831a2a0f840a1808b0a862904514805313da116422d83cd047e07f40b28163087203d228fc07700e200e428f83e11a3a1afe52a8c828a3f147c2338039033a06646488d570d7e050c22f8a43137d275e2968a7080e306740cc80711875113e1c08a6482430dbc1b382ef032e0664227813706de0d9c1778cf706ea015c4eb84a90e3e06740cb8cfd1a4632f41c082e5024231644ee8d03012e2c461fd86cc889f0dbc1b382ef089e015a580c0c716012b6e0058b1115b52c6e1ce83d0962f00143944b158b8214ac29683f2962747c43f44b01832e06645804a43809a290a588c0210e512c06264813895f701dc035471f8e3e329a50bca1702e12bce138858095df46ac3e84aed870a00ec0994ae98a862562571c03902650ec6021851f07612b860e681ae95bb46943b5839495970e0c56581b895b706740cc800b00d92b563d08817902e2f7a565c1330e991f2e09987ca910b46d43e8471f910a33da08fc11f0e3e2762442c47d1a062b2c4eb8383018a065c0cd80ef05123344442826f159f04cc67c4acd844e16a2038c07700e12b2e1b7836700ae0bb40cb8199018a04e2564c8430ed1154e13785528d8b0e0c3624ac7839a0eaa562cc6b02661db2362ca650d891afe6ab8c9114aa34d22bbc61b0d7d0de65e58a650f4901de562837906de081c0ce819900da0de41b78207001633f4021851f076e15dc03b451b88062f2a1bac51b099e0dd2562c02119f929561c0845f157d0da652a8368872729541c9473b94aa1cea4faca5513e9205652a88148b0f29542c349cf94aa273a384ca550e11022e52a808a93cf29544f34a6194aa298252eca5514b9047652a811c8d1b29543464ac194aa46f2463ca55118d1e3e52a878e957f29548fa4a9b94aa2a6a287ca550a1d2af652a8b6283f329540fc412394aa048a367ca550d9d0e2652a838886e329541b846c794aa1b1a4fcca55169d1b0652a86c08d7b295435e49d994aa471a364ca550d911fa652a87e88fcb29543f247df94aa1f7a3f0ca552361148e52a85228fa329543f046cd94aa2eea310ca55164d048652a81208b2f0e841e8442d8b8a10b22bbcabd1835142e09c82ec87a329541e8402180420de41b7820686eb27e402b413394aa1b32033ca550fa10086010836f06f208241f88d0880430ee41f9857700ce04cc1dc83750a36065c0cc836f06ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53431584e5033112de22385fa876f074414990b684f31d6c0e681db21ad053659d86270c560b5416882cb05ae053413c887f10fa21dc42983b7096e1c4e00a8882896f12dc34e406f87b6001429381f3035201342ae806f0b06393a13cc71304f1225e4a6893704ba258a389c62b166d12de25b8293112e374a25bc1a71b8609bc6cc42798736053459d8627034e0b5416882cb096e09e438988e310b2004c35a876b116209bc44b8d98916337e41cf8dfa912f09bc1498daa8ed7069c3b54279834e24a447084ad04f21ad43b88b4f1bb91dc60e78dd9073e376a389c1a7095a09e435a826f1b461b6e0e78d988d6b372c35a8dc8896f2cec16a82d105962514473892d095a12dc4ad825d0d3b2c1c6e344b785a224b416a88e716760dac1b9836305da0bbc25b85e50cee25cc104899c896f18dc084892d0b9625ec18284cb096e25d226bc2e51bed12b6008801710c9053659d862b0a52001c00282d505a20b2c16b836b06c60edc1cd814d110621fc43e8877166a17940cc827904ba2ab417682ef09820bf627e865484f32d3452d8b06829b18ac59d83b70736189c2e58529000e0b5416882cb05ae0abc1b5837306c62adc0f98209040e01745a4804300c21a7417782fd0bca2c5c22a8487099e035c08483550e4a12b407c871324161dc40a688a5163e0be413c414d86060532256c48f092625ca1aac8e1125a228449a801709590bf62a585cb0a52149c2fd857b13ca066403a849f09fe0bf426b86db01920d5236dc8a511621b6c44b469d8a52149c33b857b0b760664179869d0ca92ade3158b3b076e0e6c313852905aa0b44165836b06c62d2c55b82ed09964b442f28b538caa2d4627e8198956f0d8c1b582cb05a20b543138b3b0c560edc1cd8b4b0a522adc26592d10bca196a5a5c2ef169624a4470892d002e3714583819f039e2d3e1498e18960f069c5834b4b9696238c47388e504ba296c6fc8dfb073e37fa52dca5b07460e9c8a84b4d9b8e42441d190949697069c5a588ff1286256c0d480171b8e374c1498dc29697069c5a58b3d002e097448081a90eb52d2e0d38dc5035223f412e8b079bae073c6ff4ab78c562cec1db82d505a20b2c1b59243156e22a4450889b1146229444e801704ba06a46e34ab7832618ac59d83b705aa0b4416582d7055e2c1c55b80c9019624a44708933125624b447d8935047a0c8c24984350bca24fc35784e30f192ade5738b4b11c22adc4964b4b800e2d2c5a091a1011a03bc5a781a911c623945a688b8969f23f447f88bb169b097406c810d1f812d2e0d38b4b035223f447f8901036a097400b8dd69697238c4728b4384ba3de25a0c8df035223e259fc29105263d1a59ec8e3002e25124cec901019a06a457348b7a00e403c1d38db48e4b033406488ae89af24dc45f86db12550bf64a9893f1126267446c8969116e135c19680d905fa04340648724967718ac00282d505ae2cdc01a4b398122468259bc19908ea0eba59acb1703312cbe43b81b510f512b643e84ad12552c860da819e963f23f402e88a2960f0bf41838303160d2a3e12c81a724e128d60d38a34910b1acc1228782857b174415e861e8d7f001c14283390d7d0ffe23185a087fb22145e540ff870a1f448da8587077e2f2a03bc077073a04ec8928499033a1b1401d803f1cd23bbc0cc847909fe2fdc07f413b88ea038e234819880ef038c1fd91072116067c7c483fd07fe449403b803b007e01047348eef208602cc54781c913760a447fa81790276147a1ffc07707fa038c01d803f1cd23bbc160812f15722a3a1fecdf501fe0ff4777803f07fe449423883c887fb0ff40714aef8426147a1ffc19f01c60fec1ff8a9887fb03fc16091251bea3e241fd83fc87ff0e8488b43fd833e422c62991170f3a00761d0801c858311c41e640ff9bea422c8838f8904de067c0d382ab1fea0a44079892901fe21fa071d1072116067c1cd91250582161420083fd1f1209bc49980a307ba2cbc48c80e3042a252477781b51752026447582cd07fe02cc91943ffa0863e247348157028622b21eec0a3034e2ac411442c1873644941c482c081c70ff4845819f000a069c1a080e3054e0b1c475803507b90ff6883819f034e0ff2160c2c1163d0ff61558ff5052225221eec1cd1be90b067779147073644941fe83ff166a084c577819f073644948458199222e127424d8b21110625e41ca879d0f4a4714900838b075a0f741604b2187362c848924b358b520274117869f15de2cae0cc8b29892e11b4968818680ef01dc58d4aef8736449459484010806451c7778aef0426278404e4aef833e422c57783ad22752bbe03b838515dd2ca61cd912516522caa597c19f1232027410a8eee9657451c0cf8b2b1232085477784ff01392cae1cd91250426067c845851f039e44ea594c4fd0b52084c883819f17860a4423c8ff4963f0e6c8928b2112e12c76125822686df0a0c499407786de2c7403b912508d20f2203bc2f500ed0dbe03b83fb163e0dbc8924b278932066258fc3c7222e2c7c36243c987360f0e27d819880ef14a40038455092e01dc1e183c9164a1b348924b2588ea066203bd107033e069c03b912508fa0aac7fa8291129901de88b8385163a0ef41e38529000e01dc22a4b1d963a2c8688b8b1f873e44ea58ecbcb0f3a471458e83c10716) (ReplayFast.packedGroup 6 0x7a254ac08d1529179e18c85e6972f15b41f9420184022e56054849b12f62cd25c9c0c9019624d2312c0a90a522adc50e862503312e4612c81e8971f2cfc7a04b8d95be16da3e9c4350d5a13b43e94b0996121ad41d383a1214d2c266e4909b03a241ca4fdc3950f46103a36dcda30db6365a4cec36d02b910ee21d84d916111f6e35692a48917122c24989fa8fa7136424587d30f721f6a404c1cd039e37b233fc2151d3d178e2ee899d1bbd17760e681cf1c2908062ee867f0b8a20241b685e304021a122f1c67f0bba178c90c48098cfe177440492188cff17742e3867e938b39444e28e728cff2e3410085bd06da19fa5c6c5e30a552e2e12e8e588bbb2e2c5c6862f0bba14aa5c6cb8b06d614ac2ee85c90d012e2e2f1880906e618ba2f3c2d10bce09fa363c03b0d8d1ff613b8d3b039e1ff44084a0d8e0a20423cec03b16351d661cf89de8e0f001c1d846e79bd237140cf81a71bda07ac1d981cf0ca30e7c47344b78b8214b450641a58b820692207c3830a450f1611f840e823f00e408f40db8b86194425b40198006340423e8ca50326063c06d8b8d0e0d000e0018c19003233ea001c6e70f3a0fec1e28003000e031c0628b8b197630e401e804118ae1d6468343c58f3a0fec3738b8f19760f145ed8d06878b0fec5c78cbb1722065401d803f078a30e462b80b310da10125c8c191032a063c2648d07007600fc61c8c570166101442b812710a92e3e0c98195031e00e401e80411872315c68380b3080a215c42983d909f212923ceccfb1a1e0e7c5e5879d171b1bfc6408ccf01a209bc67a46e799f61b141cf8d0e80a71b9c0294b8b807200240638cba96ef18a45bb8bf8855b149c01180088033064c0ca83a1055a0062370c6e10e0d2e262a18dee87fb0e7c1fe4b878cd22ea25c2c23d06020d7a22dc30d08b52e0e13781a293d709844f5841a97030d841b6822696ff11ac0cc4b7d827e04e45bbc31102b91656048859496eb0b14153836104fd1bd61d186f518f52dce5b9839f254d2dce6a4905a8aef0e9c2bb4b71966214f22bbc2930aed2dbe1b6837304fd2dae2a183df0d192da620092ed14c12d9e3d187431796191c1c547d78bb21f5c3ef4b658a8204725b1cb63202211f48c44b6388f611fc8064b618a4a13245aec3cf08a91ea626384548e270d24389440f8f5201242074aeb8d36168a0b6c19309ba032c0b641df95d6005429a81de96b70cb4277817696b3004c15a849301f52d5e1b0836d04590b5659f82d51e792d561a386a4969f010401c8e5e969b07345a5c29313752cee7a88fc5203e416c8248a2b20592cde18981969613122c1c39222954b0c7c3de497b8bca18d2404c5670b791f1e19381748f0b15b42dc46318bca18c2246c0d9056a03ea15ec48d05791cb627787848e5305741b680c08e2714140c3462996122aaa21ec43d0b5d1786307862e895b111439444a5893a06621dac2151de10ebe3e392b4815302a427d814c85af12b4389885285ab0a547bb42cb834e1dac34e40a98152053624d819881530ed41d782d50d3a02a40a681a705a20b2c16b8ab70eb60a44314872d10f90b560a6800505aa0b5c01a84a50bc211dc0cc472d81b213fc45f424583c2073c8ca827122dd07860f090f481530ed41d7814d000a069c16a82d105960b5c1b9836310fe24a44a48193015218a40178035094a17840cc8245129e1cb411489110b1e43d483a81e184e24362054c2d7059621fc0c9894905a224a41da83af029a00140d382d5055e0dac1b9836303c200bc01a84a50bc20664122894f0e5a08a448880a9039e163c843472d8d421682122c5ff12920abc1b583730b76161435085a912ae468404686ad0166230c103833511fa1a64180823d243d078616582d112520ed44bd41ab954a36cc6dc4153848a08f448440a99252253c48882450152201c404872d035607840d488fd040e01840218b1f128e0c0c06484e102a52cbe2338b16960f24644c7858d13252ade00384ff01dd2a960d3876b0532381a316cb2f10fd0ed61d7814d05ae003c24d81990c5a2a944298015076a220a552c49b033218b400783af029a0ed4256462d86e6003c05f862d0b562cda316c51706e6003c05f807516760ebc0a68007000a069c16a82cb05ae0dac1b1862d04f22c1c2ff8ab7169a005c59e897704ba16ec5a5895b0b5216144be82ed011a0cbc34c8109125e2a925a6c075000e00141b5837306c621fc447825d0b762d2c5568585112a13fc176832f0d3221d4084892f90961cdc4974b4b834e0dcc1b18505013a166c1144b3b801e0ebc0a682d105ae21f400b892d094a2c1c0cc4b37834e0dcc1b184fd09fe1684114809c960f12941dac62d09020ed255bc889002e25c24ced0ef03b641d24bac94f16f22182314cdd71bc209c46e143af829a0ebc24d862c875f18a416b800505aa25d401a819909020eba4bac97505a20b54470897b829a17ba4bac49b029a18b416b82cb05aa126c1e1819909ca003c43b88e3034e0dcc1b185ff0902183c27f83b511ee22e4473832f01b2004c42c80bf00ea02740bb82290e6e1614425920e926f0e841d1900a91632164315c01311cd05360a6862b07851dae14a82911bc51d6e0d3875b1b6d0ede0d383b70ed61d6e6d681cf1b5d0ede0d38279076e3f44313c1db1fc10ede0e683b6829b)) (q (ReplayFast.packedGroup 6 0x195c06d8654815713fc01084ff0a52149c055814d0bf102ae055815103e62fc45fb83c5056a00145848f79053600c429481a70cf60d841b1833b0692079c32b86850ada01344e283548cf713fc595429b89fe0a6a2f4c3a10d8914260028031034e062658a8305115d054627f818902a20a6e1b28b2a831302ac0258bf7000a00c4480889d17920a6c0c488dd12020a0c6cd80cb120e17a4485853717390a6e42d8d9a83bf0084168415181562fdc00280310a52069c1058151040e290c1b5867b03ce195c0ef85e117a20b5c45841df8f4e126c3d540ab80962fdc002803117b22fc427f81a70c6e21fc441885310e602ac43c820b0a96054443e82b10606077c1038a4306d619ec44081e711260c8c43b86af0536090c96441df84660944124825510ee18b40ef888e82a30c5405182068157220c429844310e600140188bd9009202ac0c4887705ae0acc0a84189834e0b3405181e68157214c4398049047e220c221800500622f6443e850905ae21dc403923306c60dac0548189257e224403a88810d6202b436c80aa900f0db495f8b8b1101012e403804a90cb0a0c2f492d0900f13fc0a6415198120542284cde51af209bc6bb404b82122fdc002803117e218dc4038509162a012a183c29105262722025c00500622f6447988e311ce21dc42c889b0d620b0c009844302a22374025820a82a3069c183823f009202c46bd8b7b1afd012e2a5856f0ae223d447484df06160a6c02581508a13201c5fb8005006214a429382d714de22ac43785371152219402580490a1228a4480486f90de22d40258049130e28a448548ab97ee001401888aa900f2fdc002803117e22ffc2a58bfd034e001401881eb11c6239c43b885910e223c40098c451bba37fc403829124922d625ffc1a7000a00c40f5820b17fe239c43b88dd10b221c444d8013009236025ffc00500622ff616b8bfb8a6a37b2537c1a714dd2fe60d380050062149c0f5857b149615fc33d820716de22bc182802116112fde27f8b2697e7193422a4b09819e2c244504bf181da069c15584ff16fd139e38984e7030d1be608591610df242425f6c3a311cd2fae4a489110b26255a5f1c69b054d2f862948527050609f433c85f2878b228c47e89451296218422180cb09ba004c1e24bdd8ba21de25ecc1950326214a5ebce45052239d25eac21f25412f4e10a819e9727102c20085751d8d281612d85ba825323840948a049613033c5c9887c925b2f44315c2d710b218ac43b40c9834e0c1415d8883125a032445442bb834e005c58482bb10f92f462f7893d11c22f044964a5b834e296c13c88e6915f001401a887711c2239c4388859002615923d3c5290a4e19dc2fa472581520abc47988e1113623d443881290f4d0b7e05482af115e26644cb84e30b9e0b7a067c0cf0e4a222a537cd7b24e635e22eec5e30bba41d40e890b28abb0d84537404d809a15744814a4b8a4e292a5e6c1a717992f3e4c88533131d2f36049822a95b72fbc0d649c7834e178c56d90b290af069c1a288568a6b271c4d1853512f1271e299853712ed22ae16b8dec8bbb069c6e785dd1bbd21ae00b8bc090b7227447d80c910f121562ab8a048abb013442d889c809b0134024855c809b215402688aa90cf23c447188e511c21acc05546b590ce219435a886a824b14a409381248abb216c43345578aba155a42dc9c7009e216a5e4c85b002621e25e3c1a704ae009c0f34bc58162091c11c891e978314dc6f64bbf834e093c114490d800a069c4864125824a196a486c2d3006207aa2abc9090aae243222ec45d0c452ef629b90f296f70a345bd4bbb93fe134c8e14857849608a203ecbbb117a01f442b4bbb810a01ec42e4bb781522eda5dcc1cf1d952ede0d38b9092ff41e40ed90f28cff067c33f8ff089b7136c26f897e849b09341134a2d834e08a4115824d012d1d6e00281a71459189e0d3875b176e07343134bb7834e1d6c7e881d11fb12ed60d38bb503a2076c75f4bb5834e3b240e68ed6953f067c54f8ede9763067c1498ff4975b3ef41498fce8217042c13782711f4d042e0858f649757069c95d8ed097530a440cf4ba786c609f235ac3870d692c1e04285931dd52b0e0428eea934f04b45d3455d8ab615744d34a05940a2b0a037c06f122d272e58389ab9396164c2c789aa80df237c48788f910ba01bc4924ba786220bb257dc23d0fb5045657d8115021a23425d2c6b30d62268a3a3c7470bf11ad60d38b090d6a076c0e690de8d6b069c35a8e088fa714ac10388e911d623b447388f700861f4a3b8c3470672195a35ac7710d6917b627e85ec974706d42c78ed89743196c27b86569387063c0ca89c2973f0d2404e4b9d9b02050c6e04b6d80f23c8a596c2550b751b6e2798198860b1b6c1828f5e896f00e471f42d18a5a19dc2e085f3096e0b445968b6d033213dc553865696db14b433b85c1093617ca596c2d1034a2ccc19e830d0146065a230c46104c50a861c08378853f0a8414f8196938b271413982711c590b3e16792ae804b0e041cf868d004a148a585c0b30a0527e601d83e113f11e6640287990db90fde33b83f687270e0c1c94845908a1ae23c0c0970f020262182c1cd03b63dc215dc1db140d09ee13d8b2d06022db213dc309060a2c2a0a7c2bb0606032413d814e9737071c0f44b99834e) (q (ReplayFast.packedGroup 6 0x1a600a8499000a1274018849b0096069c03c8189162a01f431580691bb906260028031034e092431581891bb909260028031162901e603c80148313049412485bb026b14d4438406980d2049429a859d012e045a03ec0150932126c002849d00622c5402583fb012e045c46f807d024a201a08bc529034e045c3b8869f0ade1682092c915124614dc46f40798932001424e80310936049458a80790c560fec6f3839b0dcd04960028031034e07ac00280310c5637b46e281cf165a21c203cc499000a1274018849b162a18ac6f6806910123712034c8eb11be1674438401586360c742b7804b0a52001c0d3801504a207a4163820906c602a448682d30cee06740778097022e223c0348b510c3101a62d281a700d24a744e540699e463b2c76c8f311d5a18347994015863615bc05b80430a5200140d38135087a01a41b1855d0a9619dc2bc8635242e01e40ce80330a6a005419c833f04560d1c32e8075079a04944ba8565088e09e435a825d16f2259200ac005006617741b186350a6a012c0d38095002a22d46f6864f06862f4c43782791222097448740798096069c04b822b16a2272c429818880d310f409a831b063a02dc0258529000e00141e1824500662d4403c806905ea04e495c4079887a27d418d856f026a0f0c05b804b048a00140178b511396010c29483d503321394279865d14fa04243c38475048a003c42d84450de6356c4328919119a01e44c14865812a069c03e8ab517723c8a42dc095034e217442d8868888b2f1421c8445131d216e43081b500fa2ad221ec31b0ade012c0d3843d0d26045c2d2819b0b451a4e04b8427033110f618d856f0d3e0f0c2d042478bfa1a4c46b8601118504d618d831d0ade02dc021804b034e270c42c88f1048e219412482090a9619dc2bc885b11d2161421e8135100601d408b91a10daa0ce490b886690cb23c42228247009622e431b88df00f202b437988411ab62194327864d11ca23bc275811b1305219697085fd11ed216e18d856f11e2216402588b9016e010c0d3854b0cee216c46f89f504560d8c03a80970c6a2de40ce887090b723c442c807916f204d42c788eb033a0a6c438431b85fa0662122c1a7012e08ac2ee885b10c9082e2948655134e195a0c4c5e3033a091205bc20b016e15e417e8199031202dc1058579115615c424b849b01560c56002849d0062126c44e418984a62aa4457831b062a0622455c4991155237646e85e2925b10c447ac46f033123760028033012a216c45a88df11e2163c47548b58a6a201a17ec52909e60bf2457c20b016e15e4294825314862e840cc489d8f4e2272455c52905ea2d4a44ec1a703d622bc3158bfa8313082c05b8571034e125c24d849d09320b44584889d168a062244ec0050eb600c41b58aa8816f082c0258529016e15bc12a89bf14860d841b583151742195c455889d0df6066404e8599116311ac35448ab8b3627d244ec5290cae196c5d0804b012a00140d3844705a217845bf82a703322e6c24e849913d224b205bc20b009614a400385270af60c741038365016e13cc27e865d05da32cc09c488f80fa23344348079123102de10585270af60c7405b81990936127424c815d17f121ce90385ae90df23144318079122521965da8d8690b701f45e9891890a701f47918bb91db109160d38933179e091485945dd834e177200ac095000a00cc31a85e325c214d44038bd3121e245442e80150ac9201e5da8d8c8bc7001401981a7100e14d42f190b2900f025445c885911be21c45b647ab8096001c327864d027d012e27f81990e56132c025846d13411cae27f86ef8a52001c0cc82df892e115213dc973132a09ec49a89970a620b7a05dc199093a02ea33dc46d033102ee05e80bb04ae0d9a126c1a7049917ee316819e8ae7296c6f2434996123de205bc31d1551012e1e284ff00960d24594404b8096023c1e28499073613fc002849d0936125c0468bf10a52069c2d486190ae60d9c05980b713961d6c1b582cd02ba2c247d78fb71f2e3dcc7b58fa51f3e0a4c53340b78ae6012c047808d0b5202dc2dd45e585aa3de22b9c04b011e02342d483c50932126c5f88a05020314a430c85a90736069c4e58100878b13fc0cc435596123e12080c1eb138e23dc47188f310e2180489d404b97ee012c0728ab9093a00140198100824b217c5bc8938809704940258317174e19ea092c12525a20cee27f8020824b012c308804b17ee14a4293812503ce125c2b485f5015219b43d5865683cf001401885290a4e069c2fd92430cda0db41b5865703ce1784496404b97ee001427f85290a4e012c036806b06aa0f1401085fb067609542b885bc86772c2419d43c586aa0014025806b00da010c5fb8bf109fe15bc18e8579041208cc1288021000a00c40d38b09060a21dc47188f111ce216424582b508821bba1aac005009601ac0368bf706aa197c2f3857901461caa1aac4ff06aa219401080ab8a52149c055435589fe14a4293896f0cb6066424f849b015717cc141404b81560a0c0558bf709fe077c02585e717fe054605185bc809713fc02580ab12de14a4293865b029a2f9a06dcbff0c1e15ca055c15117ee02ac06d8b0906760b447188f8303f63d7a19dc509053702a450a40db892e119c27f80ab17ee14a429381df17fe02a42f287530c1e) (ReplayFast.packedGroup 6 0x7ce030804d0212012c04e8015034e1c440fe825704b6042c0f98eed1d8209c449c893312522e8c47041f391f222f448c8911121e237c48f818f065a13bc1588301110a356c0ba410b9d862a7c5a0890e80c30134208804b013a0054447811700c22a7c06488bd12320e6c1968b2709fa0bf4034848106261a1412381f30a96080c38881fd0322096c15889ab0215080e025809d153e223c59384fd124e01a445e832d12320dcc15780a9017a042c49180430812180453440618096045c030825d040501860258117009a005403088bd1232244c1968209048e07cc08582af05621c440c84247802a23e411982410b76247a104c91912261044205840904120bf4593839b22350826025888f0c9e28144e541f391f20c04101410b809622f4277818f0c6e1f6c49384fd0bda193c329860f164e249448e8923122a1abc26a843509221e32030c04b022e013400a8bd30656018408588bb046a07cc59088b883e7005402588bb111e18dc12b81fd055e02a416982cd11ae21d40c886b103261254180878325262104914824711b617b432785ff0e622362085cbd30096045c447804d002a069c0428905140a263c08581fd015207cc0f580a91322001c015802712e203bc444853101b2404a0f9c1a711d606d45e790ee82172f4c44781a704ae2dbc4758191036a06a483a406182162312026c04b00c20134502888e821702144af404d8096027476f804d00960274775810b03e622f4488825d121e3adc0869245113d07ce7768ec104e208240f9859106dd0826003838507623b920f9c19f1d82101c3ef81b523ba1bc4742410b90a2244c4af85911dda0dec7604061809a012c04e801500c2042c14d82511dd607cc1048919129209740cf8933036a0b34475429b8096027476f4251809a0184085804b013a005477581f3041223344a4825d1d6e24cc086827f062e22b2104cba5041223544d18909129e247c0c784ef065a0adc17d823506be067c39b829102ed08262c78911040b0974141890e83e72594489858f12bd042e025809d01521784067c9cb1dd5018614d81f3009a01a4025888f164e0e6c08b809d002a149c0d3806104ae07ac0f48027059a064410286850afe2a9405e80211692033c064825d0216257c5c98f84840b012c00a804d00d2223c593806104ae069c0f483630a52196c32b8b7f15a5018608b813500c2080e141819083e70134034804b111e2c9c04e852906da0dac0f983190cb62e6c36d849d16bd07ce026806900962c9c08b801503220a6c1b5836d173604d403040698a5213cc3b9406180c22f4c89b406192262d0412e9094809b012c04e8015000a018403481f313960cf4176836d062201cc05e800500e6027402641f3813a001433680730df60136447804d1c4501a6030806909fa0bf44e583130ada1a12034c0610e0e012c04e8529000e069c0cc84970936127424c80ef073603240348beb0c32080c17683630e22490c0f94203834e0c3418881f396120b52034c46b0bd9018600383b100c201a4025809d1dd6223c0f982fd03320fd424b849d00be126c055835483e702741cd80c91dd6421c18982ed06c61c440c8827123160e248c84191921e24cc04288be80c3012c04e8015000a149c0c881f30d0a15fc33680730df601820f9c04b013a01a40c882ed06c61c4419e80150a521954223866d000a001c03980b71cca03bc23f804d178e18bc37d820483230054002836d062201cc73280bd009902de0ac835480d312642338b3480c3223c0268e28802b14a405b801500c2017403484990321045e4618949010a2442034c01504a600140348203022e1d6c01a836b059a08240f987a70ad107ce294800500d2045c01a875b058e02dc00a805d00c2149c10181a7000e012c07782cd161207cc00782af162e066424482510bf21de4235825585aa3e6c7c98f611e8218347b7425180862c7c4a3887f125213841818d40822f02dc00a805d00c201a410180b3093a29040cc84fb09fa0bf408b856f0b4a272c102c135226d080e054849b0ea61d6c0cc848502b106460cc84f309fa0bf432e830f0cee2cba064caf9153e2462034c1a703d602dc00a80690b2a0e6c030852700ba094c29481910b7627d41b083630aba0ce41a387710a9619dc32e829b242e13cc24f813503322f4424e8b090192324c3e94191816e00540348595022e018402e82031136239c4748191100213f40cc849709361274476813510ee032c1c38f9c832302dc00a805d00d2080c44d81910b2a018412985290a4e15bc2de859b0a96081432a849f0fa5080e00a8595022e089405b805d04a614a40d382510ade16f42cd82fd040619540cc80a9093e12740558b090609094605b801500ba01840d3880109fa066424b849d060a2c241418a4b1019045e0d38117045501a600a825300d202fa0c4cbd30bba01b64758085117101a605b801500ba018402581a7013a13ec0cc84970936127458a8069060a2c240558283101a15bc5254069913623b443b88e711d2032c1c38f7a802b012c00280150936127424c803100d201b40c44249a5a2490a0c4c213012a069c0f58b2d00fb178c09a8bd31dcd01b602580690426025400a8499000a1274018849b162a18ac6f6813500da01e64478d8680db001405b85290ade09542de85990ae2195432b89f100d9)))) (q (q (ReplayFast.packedGroup 6 0x12c0d386370092067403784e509e613f417e80690416079c2d486850672093c2b6819705da089c10082af021201d414d827f12610a6e15d829b02ea1cd439b87c310961a5c4c989ff133d0aee46688d109a627fc1dd84b90f810a6e0c78353066a0cb44c989b3133e255c2198bbb0592125444a427f9196240c4c488e9031e0c0419a8afa80df2c9c02440618ba62c02024c02f00de01241b6827f0b6a1a1417e806084ff01241b6806f005e079c030c0610331079e27d84fd0b4101860258517092e09240304049809212740f38255841606620f3c06f0092079c24e824788f206620f3c02f093a0f240f380a9048a095424342458a520fba106c04b000e13cc12241e7805e08340cb84fb09fa01a4064c3390b51012603780c9000e012c0778049032e082c1068469009201bc06481970096082c00380ef041a018418f85270936001401a8569002a069c96881e717a21cbc2c185bd02520c1431382bb01e6220a106c02f0a520f24243869b1439082e17e831300d1042e18f820a819302a416c40498ad200bc34f836300de14a450e802f0d3e0d8c1b0804b0b0a18dc317804880df00bc2c2804b0a5218dc106806f06c21a7c19b865d093e1e1c024c249009101be2b480050f0e00d4017806f041a0a240d380c911c223cc43b88ed0bde03342e88ae71eea3e9c54e8fa081931e1c0d3830516124b44308924304160dac5f1406f834e0f242378471055501260028035034e2c241828ae711c2239c45c88f7245623b444d8589140e0ea4245818f09e217f426e8a74805f00542948005034e01240378b0f01920d8c1b982c7059200bc17e820b0caa0d9c0cc849f0912126458483050b761c92017c0c906e60d8c02482c9058e0dac00a85270d0a00bc085824684ab19ac58b42519266164c487410b834e08a40258007000a042c04e80bf017a2d7c1b3805f05ea09162858068821700140d3819d09f600d45af819901820fc4235842905820aaa017c0c906d61a141b981a706c608a402482c9058e2c3c03780150096001401782510ada042c0ce84fb062a0662085c095111e272c122810b1d963cc413888e084a303241b980150a4e091e2dd857e840b12ec17640c98092069c102836501920512102c2050092065c19b8069034e066411fc46d042311ac155420989e205da102c049034e0d8455780c988fe0a9a037c529034e2dbc1628b7508b609fc30b83190cad012602484fb000a0054064806f033201cc1028361063e22c4105420580de012427d8005002a03240cc8497049201ca0a4c1a7012208aa037c06f0092067406484fb002a012c0038199092e126c24e80ef05062c247188f7b029227341018387009e2402101c2831262251c5ee8986829327b44544061800e1274077806080df069c037814903d507ce0fd913e829301bc002804909f606740cc849d0062095c57b8b9b06d60572037c04909f60014037807d894a0d9a037c1f3142a012439480c9033a00540258527133a080c04a8149062e0c7c03785830b7201f20a4c0c9009213ec025815b099a0522101c0c9009200542948527034e26b4114857f06c21a143b841f38192012427d804b034e0d8c1b9836b0452056c26680c10293025421740c98092012c00380c90292055c1fa83d316f9052606480070096012427d8199093a03bc24d8497033a001402f803102922f8458a862b08d617bc45f892911c221f406c83b68293012c0d3836306e6283c0a440c9809213ec0cc800700961274077806101920ec41fa40c9802a00140d3806b01920d8c0a480b303d5052627d8529085e24b41e983f10d524a62064c2571731018624b849d000a0a0c58481a706ce11ac18288e3009b09543bc4049809614a400381a7009208ac516809706c20d8c1b28339068e1dc413f80690cba2c9c0cc849f093612741d884cb24862c2402683f50f0a02cc58a830515ce04d450388e0809b066424e8b09000e03bc294849b0c322c9c0d38f7905aa230c4a4892912ae25144a58951128e063c27786ad0ba210ea024c01500960274026810900c203240a488f9117a2464488885d031e0cb42778439047e05d439a8d5b0db202b4024889f048e07cc487830105621e0c6388c6104e231420a4c0c900c2013420881090096027400a8637153e3b040a4820305d208145418933117e24a447d885f031e0cb427782350872260c39a8d5b0db202b40fb819f18b60a2c3c1420585b602747608eed153e0524331800701de0a6a101c09d1d82052454f8109000e04dc104820303e603bc5d48e9e840724ac49988bf040623ea0f9c31715050326030804d08220424025809d002a18dc0f98069164e0e6c064820504223b02102c911040a244a108cb2707360524104819f0cc606d410885f08413230c47e89491286080e27782fb0efd07ce025809d009a104403086630212001c16d82e903e60abc054820904062a0c0778ec104a22a7c776829b8536213c203429b813a2a7c74f8663034e0a4476a838506f50946025809d048f001c07788bd122221ec06c8e9e8413012c04e80611d8207cc05480610096027400a814911f222f448c8911048e248c5a0830109de1ac4169840d10f505260a48a9e8407012c00a890f126622fc49488fb127a063c19684ef046a1ac44c187351ab61d8c3c18309127e085c32785931281) (ReplayFast.packedGroup 6 0x17e42f98679009e069c1668a1a809b0124017849b0a4e14a424b85f90be619e40348075009901a60258049005e145c0ef849b0a4e14a424b85f90be619e40278499093a099c002806906ce0b343ad4069834e07ac034809d04262b5c09a9083033e26046f64069834e07ac4f280c8809f1264002849d034e025c01881eb0c5601e4026d1a104f901260178015009a275c02483c3009e01d4025819900d201bc036888f04b616e2037c1a70165013602486db033212d45cb82fc80930f0c0278075009a012401780150096069c31b819909e613f417e81e7096a069411588df11f222f448c891f111e272c4938153086e17f44248803151616bc2d889150ab614cc48b85dd12461d7401480a90ea6184c4bd85e70c4a02da027c3c30096013c037819909fa01a4056809d067228b2056c1a70456033a037c199009e0134017804b09ca13cc27e82fd00d2082c25a81a525aa16e445e809d1232249c1b2823304b60cd4176885d021210e40ba87350db202b402183f70171013e017804b034e01bc08581990db613f4034804f00da12d40d283390eba093c349822680df01bc085c1e7033101be025810b013a08945ea85850c6e166c0cc84e509e601a410582ed032e0424054806e8217069c0cc806903ce01b4059c33908c5013610980b30096084c1e1809d009a066427984fd096a042c06784fd005e13cc0d2820b000a16e41b2873902ba0832085c02f034a0fca083c27d0bf1032609a8ee681733b047728ee907c6388a026c213009a02ce0cc806d89f613f42d4404d809206640cf80b117a6084c0178015009613ec27984fd00d2069403681b5039a045c6f8804d11760214482404d911e07cc73281a9032202e422d4049805e00540258049009a084c0cc84fb09e613f404e84b5034a015c52b89cb1dd6223c12b80bf00560e6c896913f2242100c4c789050ab60d5a058cbd3210d01ae0fd8ee8809b001c1d8804b009a22f400a88f9009200bc31b819909ca13ec27984fd12320694493833514ae247c4e58241086e1a5c42486d9100601ac393855b122d01ae0d381eb001e082c17e802f07ee010c058885d04ae017c0f483630419013602481a704960814114404987862d44017819909e6069456f402f809a2d44024804d005e0f0c2d44049809a0124017824b01660324035804f033103260268049005e012c27e869f0d360aea059c04904960134017804b0166490c08580c909fa1a7c15d40c98092092c05992430216041c084804d005e1614025863700d606644f881fd0192139427d82fd03ce01d4342856d00dd042e0268049005e01ac0fe80a9058e0912059c255009b01341418049005e00140d38497093a1264584810b0d3e09ec01882570402089c05992d102ad080600a804d0506125c24e82cb0096064c13d800f1612080417b8248859723ec43c80cd120d064e0c7819310e909ee58a8048840300bc085869b00921a7c51a849d09360a0c0258201117e24a449e887d121e0cb406c86b1046a0e62100c00700961274017810b0d36012434f8a3501de013414184971612126424d8489000a17bc01883b108d24b440ab86111616017c14d9221040221fc449888b110e1c6443d4201819a233c4a589731316246c4cc832d01b210d404284db0e59042e0268283092e1274584810b04910136024802f034e0134100849b08e609140a282c703d108060cc804d04f6012401784fb03ce12142d48bb7050e0912026c04d04f6042c024802f0b0a012c0d38637020e0b2c035819909ca13ec27982fd03ce16a434282590672089c2b681e904020bb2085c36102150b2e24b8249009909ee02684fd04f60dac0cc8497049109ee02484fd0332127424c82038eb62c52030c0611602173449e4107815218ba026c529000e0134083865305be2d42083c02f00920134083804f0332126424d82cb034e080c102c36303d1080e024802f009a013c0cc8499020e126c16581a703d2012c1b582048193069c0644107809a0124017804b034e12741698b51020e1a4c54785a301930ce458e404f89f6082c064820c809b013403585290cba195c0348049005e00542238707009d01ae0348198809f001424d846908d611b413d804f07ea2e5c400806a809f069c1558283009e0b644b0404f800a01cc0d382ab0506080c02788fd12162f7447d404f834e0aac1418f7905aa24a4451804f13890b6649a8b43129509ee0d3842b0b5216848d08b90809b001c0258069009200bc00a81a70c6e1a7c34d8a350332122424b849b093a1264077828305960b6402681eb0612167c13d83b108d210aa13dc36b0506149c0038137161610841fa857f0d0a0c0c13d4309834e0124034804b002a00bc34f869b0332126c2938499009a07ac24e8007092e0b2c1418a3501de0b6424481370a5218dc2d283b108aa089c326812f0afa09ec1fa83038406155c42a8f57117e2284086892a809b01a4025802f00921a7c34d8199000e28d424e80ef034e16642cd809d0606013408b43039d1e3a5c7418e951cfa183474042d9805e1a7c00a8529000e065c5f9832085970a0c12b82590a110aee51a800717320b4c0778b270792121a024c28300910a6e35786b1135d09fe0d386270596036413c889111060a541488bbc840301d4084806f8536232c4c4892f0bf901260178585002a)) (q (ReplayFast.packedGroup 6 0x40d2181c38101ea0e2a0e8c1d10a7501ae711806b1d810bfe241819885fb14c4248845c83bb0b0c07d409b892a48a438a809b03ba03f2064c0c912b215043f141838d12060a176c29915aa46ba0ffc61b03fe14f2114c5490fd107ce0f98bef1b7d06fe0df8e5883ff205c3f741bf837e396a0ecc385045106fe0df8a1f1cc5075601f840303cd06fe7268e6104e206fc0ea91b70ed21d9c40986e917be38d423d8e3a83ab06fc7308e4d03aa073c0e48289038a39540ff829503b107fe0df8e611c9a07540e781c9038a395423e8e3c83ab398472681bf03fe0e941388581035e1cfc8e78c6b0fd61d043a1873d102647741c081d505da0e7422f8e3505120e040e3847b08fa0e6c5788e3b05b6149414a86030bae1f7c321865f0cae391a176c38f0bb2176c17f83e50c7e137c339883b0f720fb41e0813283ff09c42c081af0e7a1d043a181d513be397423d86071c7507560ea8291052a39540ecc47b1cad07560ea847d08fe39541498e7883ab38f4721829308f62f5a0dfce4d04e239840ea875903b206fc0e78e2e83b33934730839f03b22b248db41d99c9a398413882891aa606fe0d781bf0e79075672682711cc21e6c3a191f10ede06bc0d881d518d646dc0e781d905f60c8c0ff9225052e30dc61a923885bf011c37a42d9818e0ec215dc01524310aa634d846b05e6199214ec323056e0a7213fc3a1054109ee000852513b229943d882758f362a32133c4ff01ca061a12fc49d0db5090619c8b36804f009c07741e389de05d20b9c4ef02e5020e1f88b048103078c0e1407f870601fc12f80df0e1e1c2c04186c880ff0e0c03f87a518a6021404087ca80ff48041a6807f234908ce292929883cb107c0cc418d8dc61cf20c1c53f03c901160e387f7103a0d941544023870a00fc3f3400180020e14022400184ce09fc000827b004628bc0c682328047000401182df04fe099c862803d03050116120804500020bb41ba9112845b073c16c418d945641f20c1c7e720f901b613789d30de1011613f82330002008c16f8183031a099c18780c5048201b41168fdf1fae0854022422d8002008c16f8183031a099c187822d007a0904036858502c22a8c261422d84820634036818300460b7c0008a21045a09d4119418d80460b7c0c6803d04f7031c181422d8002031c51c418d84ce08cc011818d04de08b415d827b0426070c17e81c68577060c189427b8b0a152c2d685b7127624843ff8b5704f908b61208585004604cc3a086f1039207140e1833f045a0dcc062847b055109d61be80c7205501b601182df00020fec204845921ba085406380c508f609fc829900900da058412f4183831a031c119827f03060aec00083972189060e133827f04ee172c15d8001206a0a0c01182df01ae00f40b081830d7a04cc8ee82748307230413d8183068a071a189c00113790b6616c86f0861f20f44598a25042a073c51183ac80470634011827e861b298c63982fd851207242a94023861a0bf40008023018e099c137910b218a1a2c26889cf22250c3613f8267046606340008a2b145d0c2658986f08607000481a42fd848202d4176c00122190b7e0008ee085b30d6c3a042cb80822c6a15dc001145d09fe00090f884f70a0c46083410305099e0008f7a84ab0a4c0e787ad236d09261498828848b0e142a187e884830004011910a80db0a4403642338002443a114c03f026508365518ee0841709c40f94209802a29e2074c34101d1081627486968403162c34c41678ab6059a0f9c1db035d05b6247816c83cf0e0c1bc41df870a1cea0a8c1511759062615c8b8482a7110c2fb415181ae1542030c45700c10496282876082170cd410440db8b921ea2067c4a10c6103261dc8ae8817313d43e440b7818e2d82059c5051465000e0018d00815b0e0c2c340a58b82182a039c4fd0c3101b614a90e4809b09bc765404984460272017c345067e03ba00ac1a70a4e0014294802f0092145c24b849b093a12642fc804d07f6005410983dd01462ac45f0859f0b3a089c1668b39058a186409a842506ce18ac70c8ddd1bfe02947074069801e004c00b8595162a216200ac02f0a52012424d8527092e17cc33c85f90a2e126424e801504fa245443d8005059a0d9c46f8125002e37b200ac02f0a52012424d8527092e17cc33c85f9002a013e166827c80970ad41618950802b012c024849d0932126c28b8015000a069c1b3806908de11c421182ab00da04d4039804f117221dc47180d91fd9013e0248ded046a126424e849b0096177403c8017009d01e60d382ab10ea09fc43f407380da0124002849d0a2e013424d85270a5200bc24b85f90be600540ef849906ea10942d183f30f56184403980bb01b501be13f88c880db012424d85270a2e14a401784970bf2077c0a8406980920134017851703be012c003806900da16f412d809507624882036c0490936149c294802f092e17cc00385a30c9a1902034c0070092145c02683b10851013e024849b174a012c24e8193005e14a429384970be6126424485cb119225dc4bc888306621634161862312fa209c3278c2705f6256a026c02f0a52012424d8527092e17cc33c85f90a2e1264002849d0096013c0348075009a01b41b389e500de16940c4406f924621ec48a886b11bd01b60258049005e126c2938529092e) (q (ReplayFast.packedGroup 6 0x541428005000e04545568157134226c40a3894301b202f40ce895b09f614a40d38199093602e448991a1037a1d6c0348619035636ba05cc015050a045405e84fb01c6066424b8961093606740028103000e2ab40ab89a11362051c4a180d912b602ec0d381851fea0f7414980b91fbe0e1c4ae418592ce161429485ff0c3216644b2823b04bd051e0818015050a00140038115155a02f40ce895b0926055c4d089b109f6069c38e81850556184c4b689130bfe259c19984f10586051c2c2920f0332211c24b922912c2187c15e85cb13e61f34495414782ae069c15580bd09f624b208ac157049e02ec00a81a7033e0a4408a830f0456083c10a814712220d7c1a282aa861f04540ab824f0176067c14880e3002a0dd403f835e822b02ec00a8114859f19fc489425f888214c43334157817a13ec33d41518a3206ea071c0bd09f6038c215410f826a37b2086d23d081d040e05e80e5893a0f0a05ec0bb002a040c0878157017a105c17280e507a6233408688ad248a24cc1378f8a817b055c0a880bd203202ec58b8173126611e4167417384de3d320abc103002a055c1af810f017605cc75b8403207105ce00a82e52266100c778415788ea054625280bc81cb263408180bd023603944664115861e3bc2081c103021f0f6412f80bc82070c5405e849d16a202f424e8015050a258c4af8007000a04544d884ef034e25b40a88335045646840ab85851286033c4258737021e040a067c015050a258c29480070d2e483c31d85ff0c0225a44b380cf08a9043e06b81a717020cd400a828502e6043c1a44115817a039607289a0817b00541428007000a02f408a83b7076a00bc2d4836712be26c455f83d312c6452489684b3207d0f4e00a84f9099d00be00381a7045600bc1ff4367822a0ed405e83670b52083a1dac015000e2bf438e80ee86cf02ec00a819f07a60b948998ef1076a0d9a1dbc115017a02ec00a800702be03bc18a871d02ae16a40a8820f076e0b941e9d0391d6e2f4c1b343b7833e005482283b5023624721b3c4091231055e0d3822b1702468425f85a082a30054142895f122616a455f8ac2822b02f400a8285000e00140ab8aad022a0c544b14115800e005414289a1000a26c44af8115122602147788eb709663b9208ac4a9000e005414289a1000a26c40d38b81030a250c06c81150176069c7e381511d36100c23d8fc4822b04541a4d2431149055e4d080bd017600540ab824f069206140cf82911292230c08d90391d6e4114201864506be255c23a847b16a906160d381848693093c4d080bb002a067c148834905ca191475b81170e3a16a44938bd3207d0d2612780bb033e0a444d08015034e44cc7789045022e046c15588cd08f6100c1af424f817600547df82e51fed055e4d080bd02ae3a7c18a898d11a201ec436824f010a2472127c1a70456093c35b824c849f46840d38b8101760054142824f097e089c5588896862b00542834157817a00542838156861f0b9475b420f8176005481f82e5229106160a286d482af268400a81a7131a223446880d9129a051438e86d5133e16a4583891c817b0f6425e80bd033104060d383051b4636843288d9e817b0f6425e846d030a12641ea80150a52149c0808465093617e42f980a306321a0c13e8b490ada0b348d080bd0b4a2372080c28307b212f4236818509320f5400a8005034e111c235849b0556083c584815724860fc402f836106da2e0401886a5062a16e4080420f834e0aac14180bb05aa230c49488a7041d032e1ec80bb002a0a140038005034e2ab406582831256111c23589610556033416a8942819702ec00a82850a52001c29381a708ca0e0c4b0849b055617cc4a1861105aa032c45240bb8176084c1f183b709e6111c1b383d3061e027404c86db04be11b40c3836106c61ef413e8348861f0edc1f1836707a602ec00a84f3088e084c0038a9f0b52097c1c186a506c20d8c13e830e86cf0f8c2798447076e0f540ce8199093a11a41b38b150eb60dac166830e86cf00141b3857287532584066892a861f490c1a440bb87c613cc0a680bb002a0a141f189670db60f8c00a84f3050a02ec48981a708d611b45aa82ab12da250c3009106817702ec1f183b70752005400381a709e6111c18783ef07f602e40ce83e503320e0c234846d09360d7c15590ff135a0e7c29a897d128a25e428f860121b50fbe00a83e3076e0f5417a839b06be0f6c1d4830f0fea43fa1f6c601200902ee1f1801509ee02ec5bf8b5481770edc1f183a9002a13dc002830f07da0f54092809d117a40cc76f810d111e227c02f80ba87db005422380b9037a06741f2c91712360e1c48a43e3876e0f76294800716b90f2600a84f5099d0eee0b490fe876f0c8487c83a914be40cc3ca844f0fd107960f2831307b10ea600a9108874b171c5ae4399834e49ba052c1a50a0202921c2c3210d9d0e0e2e38b7f097a11521c0c2e504c50df600a8a86803f095c02d801f01810de67d18fa90cc23e9a1afc35f21f50dbe047803086bf106481b4357800211421a1c29506850d564fe86e114010d4e94c85ed24c90d1624088f48673073c5a5432186722c9419043438dae337219cc46906430e041c1910a8637150c58d42758f6a09d218bc2e51f1507462268b0303a10c563528acc862712f40cc430fa43a) (ReplayFast.packedGroup 6 0x26c10991a50e9a1d0c1c68457162d00ae013809b00d202f40158287163206045d9402b817a026c125802d073a009c0658213033e0044034807501762adc1278291036e21fc3a287d501c60abc05482cd12a224a424a826f01e2023407e802b0e2e037443086d9095a14ea078c0bd001e2c52071c0bd0136092c5cc402d85a600b205ec027033e00440348075017623ac05e80e30b0a13fc45c832701e20a441498b5b0e6e212c27e869911ed03c6013839d0a2e026c109819f0022005447180f1049e0bfc56e835e81e3026c109819f002200540d380d7055606dc240874d24760d7a071c027013600441078a2d177e141407140bd813600440348365044a0d1c10785bb01c5009e593819f01ba032c0e78027002200541cd88e706be0e7c538408d802202ec00a808c804f0c840cc81a7013601a405e821f03d20b4c16682c706d62c54109819f002202ec00a80070932125c1cd890d025e29c41af8a95004e056c1278b090522044c7c08a67137102f604d89a90136069c0818a2d06c60d940f48069017a0044078820e820701a405e8011041e026c42b80f181c6067c06581cf01b9038e47888f70b1623aa06ec0110176005481d82e52279032e00880bb002a032a067c4690799032e20b901881730c6405540b584a2250204dc011016a093c04d867a816b01a404d819900220054294800701960fec05c835f016a125c1e484548197067c05d829101ae0044034809d09ce1c4c0c3820f06822faa05cc19f072202ec14880d7013606640088015000a069c05c8c5303921e8438580dd08d6127424c82ab006a29c44a28b3d09ae2dca05cc29102a1026e03484ff09f60272046c4d71b7500460348015050a02e4008808d0d42033c0cc809b12ca166404e84730e25026e00a82850022026c05c808d0d4201a40678199092e2584244894312260cac2ff80750176001c00285ab0476169421083c912c6067c14881b511ca038c431808f04ae26c4275817701961ccc05482cd2452259c15e892a81c702e403480cf0022023435081990d46027c2398502819f005414280b9011a167c4af859b12ca10dc35980110d42026c4a185ff0b0a01a403a8007000a183c4b382b7019e26c40c784ef065a2c9c4ad81190922206c41287bf1ab61f642098175077212ac2678962819f0054092808d802a0a1404d8943002217fc05c858500d214a4003800512da186435680cf065e02a4489821f044a065c17b80e3011a099c0498863155a257c2d08699176e23945ec82b5109a090c61340e3802a0a144b680cf1226026c29480110c32126c4a1832f0bfe02e42c2806900ea02ec003800513621a4c2788091241e257c4258737033e0a445ad409b802217fc05c858500d201d405d8015050a001c00281a701e20d441ac80e312ce1c74140896d1362033c2788913241e0894423884b24521cdc08580d7054a0a1c16482c511ca2ab4495809b04e60b8a078c015050a03c438e896c81e300442ff80b90b0a01a403a80bb002a0a140038005034e1ab40678913044a038c4b382811362063c2788335241e211c425884124521cdc08580d7054a0abc16482c50f062ab4495826d05c5038e3098010819f1a1c05c82130b5202e40348427033211ac008c015050a004406782811285033e00a8285002208bc4b680b9019e16a403484210792258c2748913011e218c11c819513c2066424483330b461ab42c280bb034e067c149828b036a483c4728847109a2edc12c9229184e259c30f826d03d20b3449540cf802201a4049808d019e19ec3c040cf89fe004600a8285002225b406784fd16a9033e00a8285002225b40038005136202e403480bb1226027404a8421084e16640cd83c915ca1a944b2848912c6250c1b18365047613ac5d480cb802a0a144a18913066202e42c2806900ea02ec003800502ee1ccc39a87150ec6086414581b511ca2f1c91a89b71559004600a828500d2069c06580cf12860aac008809d017201a4213867a8023001c00a8285000a26c40348075034e032c06789430556035c08587330e2a1cdc19a86ad031e02e419f821f054e28d4073836b01520b144728aad12ce24ac24a81dd03121ddc00888ff114a218c02e8206819f001c00a8285000a26c419a84f101721614034807501760a54300810b12ce1cdc24d80a91096066427980ce8197001c00a8285000a26c419a84f10172161403480750176069c907884b0e6e042c06b82ab1752250a05ec0150d4e14745cf40b9802a0a1405e84fd12da13fc27d80b9122628b41b2895f0196162c2dd89648197005414280b9122602f427d84ff145a0cfc4a1836309fa25b4003800513620cd427989630a2e12d4272806900ea02ec0d380cf1016212c1488737021502f60cc8015050a02e448980bb000e00140d38489093a126c24c8aad12ce256c16180e3128611b405e8149179a218c01889b1135a004c0f580d9026a0c1c6d740bd802a001c24e846d0a52125c22a80cb099d02e605c806904260a0405e80e3834e08fa05cc21300d2005414280b9110212741e280bd8786027205cc0f101722adc33d407780ee44c205cc015050a250c05d8ba900d202ec00a8ff11f7e3fdc5d8847b08d63fa43d781e51fd501a600a8285000e00140d3810302ae268408a8aad1362051c4a180d900d208ac16740698206))))) (q (q (q (ReplayFast.packedGroup 6 0xb44c88601132500b600981a7005a01d4042808f044e1824115408d91ae180446d402d86460234008810903c6145401640af92ce18044b6408d92f218044be402d80260e6c0088109011a2244016800f002e2c54479408d8022042430082b70c46225406c802d07463fa203dc193002a001c0088073026e0c7c34085cb1512004c084894910fe25444a189571186252c4a284ed00961ac421a807b0f8e1ccc6ad92290f12188c26c8531011901ee4618013129201d403d8117049a2182013c00701de14a430c8015002201cc09b831f0d02064c00985cb1512067c013894910fe25444a189571296251427686b105c60ca421a881b104a1f6442084d9040202364a3856d129d009e013910680f30184279806e80e70054568406f802200540038139027e0c7c1774061972a0184037808d033201e403940a38b662eaa03cc011000e13dc19e813e80e70d941b183610022001c039833700f101ce00980110a52001c0d38ab700e613cc09f824104fa02742d4805f011e2a7c02682d505260a547e88fe304de02d2026c013013a24a45f581170099023e49389230c02244202fc05f00ed023600a83610d02119400a83610d020d8c5ca85290a4e041a037c01102fe00541b0868106c62e5429485270042041a030c01506c21a045ca806100de066203cc4c1027d01be1b1806f08f24aba037c01506c21a0429485270e8d0186294852709461d1a026c04d1d25017e00984c50021017620089f880670184019893480270f0c23680128067018458085cf132d00c67c3910504de4222009c3c30932004a014c321168d009e1488ff48027004400a8529000e001429381a709f6004c01381990936127424b80350062165405f89e506ca0db41298145014604d40c582ef0bf617e46f6813f0d02026c014857b00de04a2018c027000a13ec0cc849d006a18ac6f68de5033e37146d88a2b1b35009e55c84fb0332009c101402988d2312a013c46b002613ec00a836303161a9458a836b002a125c293849b0a520b342fc8681000e0044015813702ba46841b9800509f600c44d2805f0b0616f42d184690861004e0d38029006613ec0a680270a52186458a8013021e00542cc85bb06ca2aca009cb1501ca009c00982130c56026c047834500ba01bc47388b901b224dc45b406f802e189c06c88c880bb069c44188910c5a21dc29b90df0742439a013c027002601d427d81990912126c24e849700662c54046805d0122026c195806f00f221da037cb1501360044084804b00de23b445c80d902e21ccc38a80f9019a2a9c470406f802e01ba04dcb3d10fd0246048809a811b009c27d8199093600cc58a849d002601d4047862b011a0e4404888e3046e02ba048c1a7035602446eb40af928a2544471815310c1023624d8b15092e12740088529000e11540938101161202e413e405d806613ec0cc8497093a126c01380130426004400a8007012a04fc09b80cf099210a402e86a50b46096c36f8155032d01760038011026e149c58a80150a520d841b2834b0182166402e805f026a09f42fd857f0bf2023433e8ded025203cc313403389f6066424e875b004f13ec0088007000a0dac0158027033212741b7812f0abd009e01380a901ca00cc448887f005622041b18013042613ec00a85290a4e1a9444a81990c02125c44580af059a21f42fc825d0ba245e2057c1a70c5a21dc4bf8de280672c540138033011b069c18288e300fa067a019cb15004e13ec01980a9011a024404dc94512a22f044714091834e06ac3b58dae811b2cf40798bb0806702a41b18529034e00cc0488619013609e459e808d11e5026e0d5869d11c502460548363002a284c5598425026a296c6ff408d8066005435281ab11ee03cc1f6407d967e0a3c5c74069802a0ea40348929128224fc14882930c7a405a034c25d019a252a019c1a71fba375c0798f6e8027004c0cf402d865a036450b848c8027004c27d83fb000a147c0e4807d07f6004c28f8bc3005a2454072887b0066023c45e80d90c4d00ce00b8493056601d442e8443048602bc37b871501f60a446f2402d80260fec0028091033e2f0c28f81c90066039416b869d0522189a009c013033d00ae00a836306d60bba009c013034e00a6155802789f62dfa009c4fb094a13ec0cc80cf1fd200140d3849b004e24444a2887f012200c443089ad03d6004c09a8e0e804f009c048808f10f6036445e4027800a00c40138b150c55009e6fd82911b69004600a8005034e02ec0348011033e026c109802707f60244014824f052200ac5e1835f079a0d1424e82ab006221844a2887f00260232015c19d004d00a6013819d00d2026c013809107f6032c109819f0022005400282c106be147c0e481cd00660232013c09b00220054002802700520e6c1af802b067e00b405e848501ce28d401a808d0746037205ec02b0512004400a802907360d7c04d821315ba067a016c09b00560cfc008801500520e6c1af80cb033e00145578287059200d404680dd039a2fb2015c19f00220054014839b06be009c272809b042601a403a80bb0056093c148894909fa13cc33a895707b22534193864502361f1c83187370802212c102402b88f2009a014c0270196067c0088069017600541ce802b039a0234538802d05120a441278181156e00a404b402d833e) (ReplayFast.packedGroup 6 0xbc3e28eb682ff46bc8244177841203ac80c416f81da47c407391cf20d212bc82640eb81da47c407391cf208212bc819407d841201bc81c901901d6055c820807d0e421d540b7903281d70824075416f84e205ba075d03b208201f4075903282eb100436641718d860572042c08f00fa021414a903282df0a5409a406f80de40a20b6d1ab236a1a6c0dc82130cd216a20b4d1f1139d02a68da80d8813702343c8407784de00c2037d0352072026c03b80a900de40640b4847b02da031459d8b6b207505b62e3903702d7028c0ad4169a07202a4832904f0156036482e91ab08fa1e2c7e54163a38a03920adc06302b50576067827482b736ec0088e4882b3073c0ac4077813601bc80c847b2072023c2e3814500ee2af481d4159873e10045e5804715b5055e2a3903e82ab0c841144005800a0d5a0a9c32107f905461908182829f0c84116414d86420eaa075c32101d50526002874e823f0c8408f4147800a2dda0a2c0050c0904de0028628826b0c84567408b8642022a099c321158904be1908aba825b0c84571412986420da2093c3210829049619092dc82470c84224411b86421c22088c321022104661908a5c822f0c841fc411586422b02089c3210ec9043e190835c82170c840fc41078642048a081c32112a904060028be481fb0c841b840fb800a495207cc32106b503d60028aaa81e70c8436040f186421af2077c3210d9103b619087e881cf0c843f240e586421f7a071c3210fc10376190852281b30c843e840cf86422992004c005001103361908bae81830c848f440bd873e4a0460b879307f61f749558a0a8137026c81a40bb8b8a1a6c154846b07f6147c065821315d5026e81c806f203202ec04d80bd0d3601ec81d81cf01820f7c81b8775182e1d141fd851281830c8482e839f2476148a04dc5c5017e001c04d869b08d6032c5758213207603041d640cb8ace0bcc32a409b800e026a03bc321162601da04dc5c5013640e2060c74d0e8a1e8c8ee91af00ed026e81b903f0a8e026a05fc0050a5502f681e83df207640dc81f8401182d02ee23d806e813700140009041206609c403180270136392205cc32104f502d624a830681630c848328e4b0a860dda057c321158d01be037904281570e7c07f868c80e30f7c03840a98a92150c83540a38742077a046c321026501be037808c813710146dd408d811a40a2048c32106f5023681c9019011a0214047c549208902361499032810b0c848198173080d018e1f086c7258e018a03ec47d1f7d01ee2a1903c80f340f481d8b6b206d01de82d905f0bbe4122037d04300de40648149039206640f481d82930a8601ce0e7804e80df40a41049019208240cc12a903a80d3073402740618ab21e8202fcb0d2565013e19083e8809b0c841f5816280970c8407a8804806b0c843a440338642073418440318642101a017d2b3166206ba016c5c308aa0b44267402b86421f5a013cca117de2b8200ac4650705004e22b81688023001420240078b7e0016002849d033211e40028007002212740cc84ff09e604fc0158158800b0014054849b033211dc31940058026001400885290a4e009c09384f9033200b42fa8014805b004c01384f90332001414184650155009e3958012802b125c0198b091f0d004e0028011002a14a40038527004e04e409f86bf00560c440d082ef0bea0cf419b861901de004c02f86ee8027004c2d4809d034e023c54f804d01460a4c0c880b117a60782013c4f3033211b42798199004e069c1084027800a127c17a84f30332009c00380ef0a4e14a42f982830066004c1cd846b002600545aa914b013a067c016900322c23bfc14c807e805b067c1418293006224a2013c00701de149c29485f3050600cc244829b0026004430c8bdb004e00b40cf914b220a0a4c034887e805b14a430c85270be60a0c00a819f00fa25444a9894312ae24a42e7863d1f71009e1418011034e0b6c0968b09004e010c2f280131292254c4ab894511460c2c27184ed086a207a013cf3f004e0c840cf8f7f1ef200ec0b540278506069c7178e33138a01f4494402194a6449a002c061000a00840cc801508d61a92010c50509ee01ba002c529172a009c30c8013004213fc0cc849d002200b424c800502f200bc2d480d7006a451c2948b95004e186401084ff005a004c0cc8499002212740028179005e035c01a89cb00960f5403b404b802615b45c64035802616a40d3808f153e083401a8293033d00d60098015129221fc4a88957129625145f5843500961ac4276816d070e228c4a3831f151215e42b6868111fa253c2e5823505f90016009839b0a5218640088007000a11540938073033e01e402780350122026c1498a5a80f3004c1cd85290c32004408480150a4e17e4584868100fa0bdc18e894910fe25444ab894b128a24a445188fd086a012c35884ed0ba21be426e816d029e05bc0d483e71f41013e05c804e80e7067c8458ff51f12001458480b904fa0b3401a809101e6073443b402d86760082013c02100c22e54016833b004d00b60768aae804f0054294852706d60b142fc8680804301840398b950022005429480070a4e069c09b831f0d0201e40cc80210bf2009c16282a708e62aba013c015000e00440398137063e1a0424e84990912172c544801301de009c03d80af011a)) (q (ReplayFast.packedGroup 6 0x10441c40bba1fe02ec1128189018e01bc3ca81cf0002035c046874d033d02ee87c8119044a062487e90ff039e0e7c0ac89b52206441c05e82bb07be02ec88041dd8552052208cd0ff044a43ec08c81cb1ef211ec87c82210532441a08cd0ff044a062487e8f790076073c06b814d0232023413b81fb0e9a4414880800703b9089652c8fe5044a43fc0e780130312089c116c06f09960252113c22721f2062487e80411cb200442f48de4844f004c0c48043044e43e401c81df04530f84090422780de051e2658146844b43ec23e8fe4843f38640088e7a83a31d343f881d0842f00045084123839e0534046826904d61d043a687f114c206b41d681bb046a0a3410b875f0245086601d8e60842339840088dec841f082489541cb83963792105c5430239081e50c8216840b151c8894203914e00c20d0c0c700dd014e02980f081eb050414892a9097502560bc80f5026e051c02c80950342025a0f3c03b00cd07961e383c115e9072e0088e5880cf033c3da83e1069e4b1c03341959b62004471f41298e86192a016d1291efe28ac7f54013831200b403780c7002502be01b8e5e80ab00fc01b8e76804f0a4c046819d0e9a1db413592c1234a47840e58385064a0b9c2a382170ec61df2009c02700aa3b840c4802d00de02bc773801325a102be0f280af1dc6388c773803b039e040c2ea40af9dc63a14008847b04de361c1248eee80ab0154013c18903ca009c886803f032a443a013c18902520794013803f03ce09bc0a780af033a080c1c4911c83cf07643a681e70f163e02101c01108f637d2100cf8908f63df2013c1f904de00446f580270492446c23d913083f306247bf41e99a161dea094c1e503d204a401f814f031200b4037910f03f20f84033845725a104a60f281e9031209bc0fc81290e82226489441f99cbe39840e7803f029a0e1413885431cce06fc2e080be8353073c0d48127824e3fb20f4c1e91c61079e0f381f883d306247bf81e903c9079e7bd81e71f0107e67be847d1e7d07a61c48037019e3df40fc847b03d1079676f81e51dbe077c0c4802d00de43fc101847b0401080e88392d108ae082488287fd1ef1080687c81e721f507960ef803f063644020d2cb330bda06920efc18921f900b60d3802c833f0aec0ee41238a721e0a016c123005a077c0c48205008202343a6819f04163a8a0cfc08d0e9a081c3b687410b9208040cf857511323aa40f28ef8833f033c3cd808d0e820b4422b838d00ce0e7c1ed8ef913ae09bc526405583123b92016c12303123b94020802d08fe3a24779819f1e1100b62e4812300820804046874102120624016857511320154747420182ba3c8410081cf04050156020808d101e1d042e4810902ba3c840168f2508be015413b8a551866176c71383db014e29aa016c02d08ca091a105cef30f163c0a103ce7d1d0e1e2c74742059d1a3a9c78c8a2b1ded080e046874102ba1bc477d42019d12057474841e585e23c920efc1231dc611ec76f8ee71d0a0ce477741dda20e4af47f24123824607941c4803d01e646ac08781f903be080423d81dd0f16053c7a141dd83ba403a100c03d01e646ac100878b029e3d1a100c1dd202907e607991ab05264b041228135039e09bc50382091f59077e01e81df08fe07a689d814f1f11077e01e80f323560a4c9608135039e29fa0c5c26f0269048e0f28189031600f40798123225a077c01e8f7f033e44c20c5c18903d2062c88d41e988fa446a0f3c1cf08060e7c0238adb0a3507960c490fd007a17247bc808d0e8243fc0e786dd220a082487c815d2201062e23d8feb031644c20f1c54300e1077e0ef816c83c344342258f7e83bf073c8944123824644a20eec2910235019607a8065026d06f681b8375207d06e632381e6836f41fc1ba9086836b0e845b341ab8b921c7a0d3c00106f906861fd8aee833f09bc0cec2930269066e2e4871f076106662638b1107b106560a78f7a832700e401e8e22832314fc08e40fd874e03f20c7c00d0011044e22f811283170a6408d418986fa00041d841878416076c1d18b70830b0e8c5b4418182d602c203bc29500ed05fe0e78b4b1e9902a605487fa82df07bc50e4157914e00d207cc271006103ae0c190408163033c3d280f1238a0e7c5508384811f09c407c8296810b169c63f8c7280f302343b6406f80f201bc81c808f203201ee81981771e9901e603c807b206901f61cf83cb03ce0ef41e8407ba07201bc80c847b010a01ec05880dd206e2dac536807c810b40640428a93000e03ac0ab903b05520fec366816b87821fd2075c0dd02de0e7c91d408588f640da03eca9b20b901e68219035207201f40428078816303743a1904d20b641940c083df02d60e2c2e18b7320d2004413880b080fb40d403e9019010a01bc81c808f01ba039c3d191cf01d603140bf8181a09a05dc50140eba072023c07391cf01ba1e8c81d80eb02ff05fc8d78fc506be4ad2075c06f206640e404780e7239e40ec0c080ea830703b48f880e7239e12ba0c0d039011e00b422b85551ea20d7c4e8402d88f200b2042c07d2072021480c417784de00d203ec07d2085056e01f838480fb01f42e49039203240d403d903b01ba1d0c0bb86c32546056a0bbca6d0c4101f681a820900de40e403e817702ae406481d9037208240cc1cf827103aa) (q (ReplayFast.packedGroup 6 0x78409c8271003e00d42a29113207e0e043b68703036a37c40088e6513c63e120f0c271003e04ec01a8a4f04e2446482284d10f4a07845a4801107f61fec6fb41e1a23239ac0898f8a838b07140f0821682a304ec0ef8150842f000405f85c3220907860e2817b003e000405f85c3038e08ba0e2c1c5024644120efc28d2205054687d815121f107160e2817a8397453c2a29146838b024c00f8123038a071e8a6854522890716076876f229a410410e8f8681270194264809282f7007c141407b80f605ec87e81c518e60724531828900f62bcc03d817b2101071603d817b027606440f0912a82f7172c00f81c5003e05ec07e80d91026441c884801f22061a2430190fe82f7007c09d827d04e2007c07e803480f701ec897801f02f607162e484c707b2107c1a9417b8276007c0bd910501fa05dc7c3417b835642aa03dc17b042e01ea0c8c1ab214905ee0bd819103be01ea0c8c07b031244340e28a6318e60a240e48553044a06420e2c07b0312015c03d8189221a064609d911b04d203743a1912b1bd6004472f899b225105ee03d818921010416290813b223609a46f5407b80f6007c87e810500f6007c290801f0441041603d809da102007e04e801e8193087417292b5147d01ee11b828300f6032409d822122b62af48b1407b850608dc09d80fd00f6041487d8151957a43fa082c0fd045d01ee07e85c3027601ec88090fb220643fc0c88269039503f6118817a80f708e4133813b00f604141349121223a03f488f410581da1dbc8f8817705160b941328289038a071c0e48213035a0544008810482a337b46f781511be1099e09d806504cd08be11c80c700f605dc1458a3f045e3e1211bc7bb046d07f689481f31bd507e601d8e5883df2a1483f413f85d207f414f81ee816704f4059813e82f3088c0bc41b9874206e42cb417982f233a20afc28521510466172826503f21db40af87b302320122098c257044103a654290fa813b088c531861d0842027409889e101d1007e00f8a72824f049c87e428d8a8a442210cc2192251095e0d089ee81fb076c07e404598e6088c40e804504ae33ba145cf8b02ee44220e1d03b20663d343e78dba82f71b4c89f41059f0607ec7184093820a024c1ec401f8842088c00f8b048273293c01a409982ee3df2049c17b0126185200fc099003e070a082c13f02720c4408282ee850f04fc1bf8138850b1614141c1ab050304ec83f427d835641fa13cc04102e909de06384c9074908be172822e80c301848ff4089806e02220d5c279035609da13cc279210d06960d2816c84f71e943fd427984ee0ec484085470802097c83e427784a609d683e89fb073e420a12fc15321050196032825e84db39340088dc504d30e844fd42678992115424b848709f62f6a128c3a104a1097e264817916f9097696884570ce1019626480651041096e1fd83db15e90286223848709fe04e2044c0a1011203ca096c03b1c99022e8469019025a022a077c03901dd09562a0908484a742342a29086802b0e9400a8312821b0fec086425196ce03720f6c5531f1502ce65980b30cb1059e88a82092221006e0ed83a718f629ec00d853b02ce1d5c0f6424f80760f2a0b4c1690f9d09360bb8e308497090c1c242478a864332070c0e1071d07e602081f8848b00ec72942438076396a0a7c14f225109060cb9080847f0b2c037423ba29a33747c5423982ee3e2211bd07d1ef605dc87c422f8d120eba116c0371c91089e01b8e52834b132c0d2407985ca01e2112c82d1f5501e603c91e0822f045c819422182ee3dfa10ec26f070104be22f812e80130014004409b84de00f4172809a8423270489742078ad60e12100c543222107e617284b30e45058e0b1838c837f08dc19282f90572081a0d4c549223106862a385492291067e2a1868f017d065e2a4908c831700ec01f8e228103065c10e808082370a5408d416d8ad24b420acc1270709053e2a4913c824f152488441238b86051208cc3fb057d032e2e480ca820709dc37440f58082291206fc54b037d035e00088d2816b0adc05a40bd85ca20dc15f40bb852a062a04ac27708be0352016c1771d09009e2a39086802706240169129017a00b405d801301be042426580c71f0209bc013803b042207344dd809505223fb2013c0750c6e0234079802702ea1d0406b40df817a00b405d818900de010404680f30e8205d453f819d01af44ec89b816d036211fc0d440bd805a02ec06b92d1018e115c88e8f8108fa09bc7f680bd052200ec4f5821081af00b405d818900de01047c0826f024e11f488e40bd81de1c2c07886ff25a2115c137819d01aa03d4807847b202900b605e802d03f102f60e780bb002601d40c480df003202f406b822c81bf02f423e802d1ef902f601680bd1e7d035e0208122805b02f405d818901ae00b40e786f10e7a46d419c8b6308fe46bc8be402d8176062401640d78176073c37887410e060ce413780d7017a004c0c4814f008200ec03784cb25a2115c06a8141026e3fd40ca847b03e63fa206bc0bd147e02ec0c480d7018a00b206bc189034202ec020814e817b02ec0c480d7005a02f405d878b0e96473c3a6870d0f460a440e7810314560624020803b00de132c06f815f027e0b6c95a8e31002208046df8d9a817b02ec06b8189005a02ec51581cf0206) (ReplayFast.packedGroup 6 0x4f488f8f7d0282117c4ed8a0d01a9005e00b845f1ef9005e1388c6b08c21db41bc86610e061d0c03689df01a6005c7084081804604ec20c803d0266448a03bc13b223a01dc8858e5d1efa09bc268881116ca447c1cc9123020628dc3b39125043a09dc81b40778276008c8934067946e28344f1406385d20202011c02300bf04ec87d40238502008c000813b1dc6031c0628f7d206e3fa401e80bb15264492011c281076204ec7718f7d0046446a006c04500be035c006804500be062487e8077220610040d5847f1fca018c72c80111bca3de43fc90fe80c743f401d806280bf01142e3871f001a011423f805f14c631cc00f8fe50512072409380671cb200446f28f7921f20e841aa4067808a003400f90fd0b8e00ec03390f880bf003402f8097148e024c72c409780be00ec0068062812743e400882691bc9017e006804500be43f2031c175220501261ed87f4801b011402480d7008a012403b81ab031200340378063008201dc54d87410eda05d45c18f8480c70114024818900ee06ac006806f00c63dfc137910d012600446f589d52251024e5a78e5f022a044c0fd820f225d018e23f807703123fc413c8fea801b0114024807703564b44235800d0412119a006c18900ee015c006801100c501ee8ff83951be20e84889400d81f6132c2e3800d043604fc09e8cb30cb501de11182bb15d61a6c4b5846b0195012602285c70e3e01dc63981c914c60a2400f8045009201ec00885810aa609c404b8e31114e001c0494097a21a44a4897839f000e14844fd407b80f6012404b854900c5025e022804900ee31cc0e48a630512007c886858104e244bc0038104812700ec04681350e8209bc51d8f8280f701ec008807718e607245318289003e011402491331cd600ec04687410eda28ec11d8007228501ee022804908fe01dc7fb8c73039237dc88c83a100f63e2a03bc0930092011403b8257044200442e3824b012e0174126409783ce3992049c09300920ee412b80628127012403b813080f70634378407780be0112031c1771ef609a46cd405f874a016625e8b7e809306ac00f804900b2031c037908d14c60a2408c4059808a012402c8011025a065c2e38e4d00ce41f202cc1ab008a01240cb82230a9e31cc02c907d00be42140f8869107f6097a02fc1ab009231cc0e483df1b8a0e8450486cb1ebd016602282a31fa5012604e81aa808b01240d3813b008a43ec022804900f60164008907b220e396403b8a6318e60df414481c921f243fc1cf820b03fe192202cc045009201ec8838de500b2298c639837d0512072487c83a1014619240ff90fe808b017c63981c914c60a24022813b03dd017e02280490b9201ec09d805f2242151c88580631cba029488e405f8276057a022c0490b9201ec03b8a6318e60a240e480930022011407a805f012e150c2c08271033e02c40b3405f86fa025c2a1908b21063934419907d073e017c54b409781ba03d454d4093809201dc63981c914c60a2411185c900f60ee4022806f0082024c2c08271103a09642d283fb0596067c1c98b89073237ca049c041210602c483e4077809201ec02c801100ee03d40498097226e02c41024097877208fa049c077002203d40ba4077802204ec96884cb01f6051c059849701420ba435d4059809201ec1dc805900de010403b80931be217a410240938772016411f407780f60ee4024805904f201ba02cc3b902764b4426580fb034a015c03b8147026e01640868c0e80ef125c24380a109fe13ec04b805902c90126024813b21f601ec1dc8093018e01bc024804100ed024e024813b21f601ec1dc8093008a01bc020804902b1024e024807b012600440fc80768127012403d91031bca061487f40778772049c0284049812601ec1dc813b0132031c062806f009229448928f7d00ee3fa2024c0c90446298c6398615051207241a0804907f602f40f640c98082054409c876d019208747c4415182ea452209cc0411535026604c8c730392298c144809300f60ee4022806f02720e642a98a31040504e62908553062e0332052c13b0149026603d81a1012604ec04c807b0126068406e87a302ee3e142008f7b00ba1fec71880111b3502960088f7d02d237a2049c07b07720a0c5318289008a01bc20b82650ede0554846404598e6088c07d804502f22fa203dc07b012643f403d80a5012604e40629131225208248978f7f06863faa09cc07b0126029409c815100de04ec898911b2252082489782710c36061c6f580111cbe44347bf875915fe278a0a8c07b014a132c0d2822314c605e402287f704360a1a09cc07b01264202052c07b012643f403d8093014a298c1cc828918e607248408af3225d029609d807b012604c40c84093803e05ec04984c705b20ec42a683d9014a054409c90f920663de40898e5882a3131c1ec83fb0d720f6c06282d9027604e40a891251fd2442c88e8f7d2436040c3b3415182a207847c49043022639a20f0c2710f3e28fc29781c588be03820a8cfe7222e10fc88741398276448c88a88452271024e049801f02a1024e04981c502f6007c1388001027602fc22983d907f613440c187a518a6293a04ac8351fe1024e0e2817b012604e400f81df0276039406e86ff21f643e481981b51bca004472c8f790286025209cc17b038a024c138801f0276)))) (q (q (ReplayFast.packedGroup 6 0x1bc2b58080805b005c01f80550b8e3b840168007017e029c05b80df1dda09c426882970f361c0c742875913c63aea02ac03f002e0154016839900c61c7c2ba845309a20f5c3cd8eed0fda3a12031c035007e015401683990022018c410857507b63bbc7738eed038a3a12031c03f1d6e3bbc7118ee71dda09c40338e84805b017401f84b10059017601f8edf006a0174038808f0996158c09f837300c5023e01a805d00e2023c1be8055007e005c1c8809303ba11dc21540939dca1d5405c8ee8811f1a6c1be80010b920b6426380db01761a540b7407180aa0df42e4803f031201c40a280a701be023c96884571dca3bbc7738eed07c209c4070408f807e01bc2ba8e85052e1c0c4f18eec80e300fc00b805503123b947748b6b1dcd017600b8035007e01c404792d108ae0b643318a910aaa0172047c2d915223c1c7128f01080200ec3664071807e01c4037866301030b2c772405d9e463c6402e8e2680e3005c01f809280c70bac03140559dc200fe01a8017007e015454880710102023c09390fd080627e40a98e6e81034b4422b83bb21f101c65ed882107f60f6c0594055807e01542a58035002e023c04d8081012e0df403890ff019e1e6c1cf875903aa3e4204dc08f007e005c05780cf130a43fa04bc1270795023e87c803f80aa005c1cc808f03b21db43a0803f095e445403e9138811f01541cc8035012e023c00b4097812e00d402a80170732229c26882971536231c01b89851cc22a4481d4097806a015400b80bd006e3dec72d8a910a9a40d4263809680ab015400b80350136020488080cf0f6a028687c81e321f9026e88090f90136002c54882ad015e0df454d80a5081d026e05080c70e3e02bc2e18a9b0135028606480a50141032606d845713ce3962057c03d2065020601e80c9149101c6347839f0d89015600b803501020154057807115361d043b684af034609bc1e5852106fa1a3c03e8faa80e301540578a9b019e1d043b687b5034609bc41680711efd02be01e803f006e01bc5488e5e80ab0154057838480ab00f402a80c9952201ba040c035002e032401e8037010240f45488e62810300f4040800b15220044156871f06fa170c41780ea810300dc04080c705b21324735806d0a82055a064c01701922a6c3b6874117063e0a064c017006a032454d80cf0e821db43cd81a304de229c2e1871f1f0200444cd8e30819302f401e8037206a2a4472d40bd95361d043b681a304de3dea057c201221902861c280371cb1026e3a0809a811f023c54880af15360842047c06f118e0842040c193045900d60408edf0142005c01a8403007e020404740a1810243e201ac017010200d46f290f9014243f2059d0f9182e43fa052d1090a82440204dd1052202129c72c4081814a02cc0408035002e026c6c380bd074227ec1dc83990a2102f678585490179026e96884571b0e3b8474283a10c72026c1e383bd0b2d02f606e87430f460e1477083a10ff60efc1c5409b81da47c407391cf0e0218dc084826f01a21bc401881b104c6075c0e9832305f6026c17340b3810200d405980a481770df42f5842c816700fc2e180c703b21d043b6839917063dec0ae8f82814b020401a8017014a170c0588399221a37ac5fa8268814b02942e19133016302dc05f40a585b23dfc13781fc8113453c2a091408103020400b80891dd9026e62d877a811309c46c381f31dcd020600b8389006a020400b809b1bd6443404491331efe09c4097880481130e44968808908ae04a204ec71b1009026e040912e811318dc13881090e821db40d881af18d646dc11e832305f60acc173800303d1020601a801701020b64264809b0a9a361c77084b101121d0c207409b818e063a044c3a101360e2a040c4c9013a0204044854d01420b646fb8def0a8204345ed408985b20224050c3a117b620841fd83db025502261388391036637dc0018d7d183a00dc08a814d026a2a6c06781f503ee0acc3b68c6b130a0b843a84081813a132416c80810a9a44640449110810309c46f386ab0101027626491151be60f6412d882081370f6c41040818102396a044c5410305020601b8089026a05341098289038100d601a9033006a020476f408f84fe3792040c017006a379487c803d0bd100d601a8eb7006a005c0408ee51b0e1d5407891c5011e3bb477083a110560e647744081806a005c04080931de202641cc84b0813303b43b7821d1d09024e77388451dc1020600b80351b0e3bb41388ee101023bc41c0876d0e86201474240818102064c0a681db1dcd0206053837c806b005c049806f0102043c3cd87b5007a026c04e8099006a37dc1d0882b0732450a04cc03d021e026404ec09d080609ec1cc837d017237ba04ec5e91bd5026e01e910d0806379c1c9910e813344cc04d8f7e8103005c049808100dd024e0498017206a36ec1d0923b0e82070a049c017007a024c2f48017118e1d0488787cf1ef5025e04d91188127379c08789851bd90206463876d0e82229c0d14077877a0a8201ac403057d005e00b8280804713240364017827643ec09d8ee3004604ec00b8a5102b6446a00bc13b1efa005c1cc813b004600d2036c3cf0c8100d6893826f14a600d200bc023027601dc040801707e2208481b4017a24e005c5489036802f448c81b910b0992031c138801705b6) (q (ReplayFast.packedGroup 6 0x43240c4800313ee008c8148027044e02fc7674027805e002a011c003001600e453b80831ca5001e8648003800e009c00980c3006a009c00980071efa008c7bd8027006a000c003800b0a96161404f8f80806b009c009800706ea008a013cf5f000f00d41428007004e094c0c490ac800f00d401e8007048100f603c828500160004041861d160a06dc72683db20fa165c01c84c9203100d601a8001039a004c06f89bb0de22d34148873f239e3fdc7fa803f043a09dc7df4035827643ec01a8001039a43e43cc9104806b048c005402d805a0794000402d805a0002017c3f11041008623f80448017002c0178189001603f41ba8020805f00bc05c8035007a011c02e800105be0fec1d180fd001606d40e84047a1aa1504866403d81fe002a017c1890017015c005802f0dfa0214057400b8016091c00590c8805f01d400b402d874201dc2cb400b8a42004c02a400180a60004003c01303120434840400180a6002c09d800104ae09045288047029d000609d800b00a600b413b802f000201e402e907f21064064041817d00cd0006016800b000e37b405c81490a961a3c13b903b0002004473081131f01001e005802d00a600bc0a4858504ee04ec02380f500da06f42a080071032012440a808d1cba00f404180a680930ee43a0889904e2025a023c1cf073e019c91d91f124021fc40d683ad0a7630ac023402f81fa04240178123038d00be12981df072e11fc04a402d8276002c029802d01fa094c527810903960e7c0e78123038e00bc13881de805b04ec00580530092017403680b901120e7c0e789b5005a02dc04780868093161409d800b0032014c2a580491b8a37a404f8dec809304ec005801900a601c402480b321fe3fb488e913b227a01fc77380830c3a398425484c91f0240ec172811e8167152c2c283b9027602cc7f48097072e048c89140b38b0a027e1cf81cf130a2d9c8f892010fe222640d683ad037614e429d82b1008e0c0411a832b086e21ca024c13b00f241fc8418049160901c62c2813b018a01c404f8079210639345828065073e0f6c06a9018813f021c081867a810f021c81d904302fe40ca043c0c5010e43fc89d913d01763982043c13b0b0a031403881cf010e035c01c8e3106723962043c39f15962a641a6821307f61fcc95585a480e30ee483f911d224a025c19c80c880db294c07a40239f0a15147c5400b80e202f402991191bce00d483e800b018e09dc264802321f2445c30e854d222a09c4059819c80173dec81a80ef0016020c5a483f1018a208c77083fb1fce027c0368161010e03ca077d07d206a396c07791cf043a43e207fc0fd003f007c00b405381fe062407f8053002e007c09d800d149d042689b8545227903fe02980ff0276151c00b800d20fe448487d830d1ef902be00680ae81ff014c03ec13b001a446a029c0ff1baa01f40298ecf0212000428680c70292430c814811b21a504261ba90c700a63b3c862810907b62084814878f00ce432a084c01106ea431c0298ecf218a089c09090ca80a72c1430e842107b6132426384bd1eda40a486a8541219a020c729814301f640a401c8781013e014a07dc61d097a19ea03ed0c9219604ec8638dd5218a024c00580fb2052010403e906e81274324049813b218e431486582291ca503fe867853f219a151c86489f705b2131c814854d1ca600e409d8199218d03ae08480ff070a0ee4020812d01d601ba07fd07d1b8a0e8407f8302819b03648d580cd006206fc8d2410d8b92042408680130e3e41f40f3826c821b18dc08641098a920424086c13b01e9042608480132106060483e41098a9244f40d483b9048204ec2a4912702d601f2082c2dd04d6098a081c41d098903d683f8013224d03c60a983bf0d1903ae063801081c30e8442140df88f219ea062c0c5002102d600391168097001c89d402b84e6117c07281110056058c02586ff073e02d406940db8f2a40ca06bd043007239a206ac03907a103465138e5a819f39ac01c90448197090c88640c98dd63df2061cf8b0a923dfa05fc4c90c3902f60d4910c81772054172876d23c102e689a85412279025e04b90fa816f37dc2a08dee8167396c01b8ee0815f447c2a1911a814b0104840409b969e03d481c4097a1fa0dd48814093848a4322040c18900dd01960618064801b003400b4045808a005a03ccec1027641fc03c818920fa41ec03c908121060e7c28d87a504ba043c0374079a0fa09d403c85c7017e090483d9083016e020480c4079a0fa01e4845408f97b620fc410407984ea024c83d8241012e170c03c407f852601fa03cd089210601e4176857720321b446e2882100220f6c0474097812e01e6846803d00f1025e05890188127005c8374081821e019a038d1130a8a4462036c03d206900fe51e8fea805b3fdc2a08fee802f005c016907a802f00b4760802d007e01b4120801720fa4204201825e80db00b4038882107b6031c264806d20fa0204548808fa11239347af803714a9020600b802d00e220841ed8bdb07f641f457a8dc480e300b480c8017005a01c483e40638d3608ca01fc017005a018c01f4071821e420c033c7a5235d018e0cd801680ab0154840405d84aa423202ac543210900fe1c49080806b44442a09118805b00fc76f8035007e0174016805515223b940c5820680ab) (ReplayFast.packedGroup 6 0xc600281ab001a00c48668005003a4402018c0052269009e00d809f000a40f403a8aed01a644aa00dc01b07d6027c0218027095200e40068067007e1324018403f8122432201cc3eb00f900c6002808113ba042c82240278036009c03380692101006e00d84570099006e1f5866f013e01d43d98031208200e406191052112011c00d40398952132403b912e80630e7c04f80c5095201dc89484c9207500a6002910102e243f200dc3eb0fea00348654005800a006c02f813b218e00a483f402d827603347be4029827644740e78a810175006e002813b008a11fc0184005801a006c00280c100f2006407d8040803741ec002c00521f2002c87f40058036001400c8029007200fc0168a7100c6015405a9114807f170c2e39115016e445a016c02d0f46012490080b1221e44341d6838904262e1c7704039803200e401f82e50016020c81d8ded01a6040410c40478b86011c14980cd00a23e1a023c5c70b86452c0158f88807f018c02a800b009644e2014c00522320014005913c803b00740e780290016083200dc00d2186431401687a3003601048678ecf1646432a00dc00521aa01748e78105005e1f540168743009247c4372854b0b0a00fc6ea801b219500fe016803f0022011c04b8ece808f2c141ed87f5219500fe008803e8027014c8624005800a02a40c4804700dd001602980130152001404040538276011423f800d006300c487d4047814a000a020c041035500f6006801d007a433a020c00d003a433c01e90c4803b013c00c81ab002600740328041052601cc03291372252018489e4041a27644c40449116803b011c02781ab00e201040d5804f00a601c40218049005e47c400e81cf004a1bc47bd401d9f66461400e80c880e30a4c03980cd1f01014e001809b01a2035c06680251f01013e23f8018807b00f401f90c9080200440298dd4807f43240478e52807b006401e8ecf00ca40a404c8f6c807b00f46ea8011044e00e201ec40b00a5006600c800d0061005600a801680630a0403f80198032013c1488031050204ec01f4031809e011c027803d03120064018807b14e201c203dc291099201a40598f7a806300f4069803080d301e430e81aa8063013c01e801903120a44034807b0062033a03dc18900d2004403d406980d2423203dc189052202cc7c580bd010a36ea018c0bd006101a605e9018809f00f401190c5004a432a01ec03d0276431c09d907f0296006201fc0b31ef900f601f804f007a00446ea404f812600fe01e8019007e024414880b30022366a01fc019007e03640438090807f0a4401f8090807b006406e803d002e003c027829101d607340dd874d0f4601ea027d0cf08023db40d587f9219500f600c80c1007a43440538f6d009e431201ec29100d2024200cc0191fd602b401e8db1010a3f9a01ec13b1fd200647f58fd31fce00e40698fbf002212da00ccfe7015a00347ed83b90182023c01e4017802e030400c90c521f23f9c05c8f7a8033037400b80c1010e04ec0718019218e3fa47be826f106200446f4401981c6161400c808d219500660218019052200f679f8033018d006600c80b3190a00f41c4809481c704ec87d90c3011243fa065c13b21f60f7c00887b71bc9021e2e180cb01c6021c72c40e381c6021c72940e3810e38c405c8e3e819704ec862910b0196011a00bc13b002e298c639800d05120724074907e81bb43f406cd0811fd604ec88d800d21920a440598f7e818304ec060906e81ab04ec88f80472199034e01a91b50cd22f6a066c2930165027e40a807480cf00bc8ee81fb07d601340d885d300cd0016002809e8133001404c4015800a0052064c005043d031e0028194818b00143204011800a0042061c00508a9021e0028086808344c402090428183024483f403182e600c203fc13b00fe3df205ec2e500e102ee2b0802e81730a44059409181d64202046c02d0122023205bc29300a102ce1378030815f0a4c01840ad82763fa2055c10f009102a61be852d02d9029e14a8050804f00ec013409f8092143c1d890c8813301243b783b121aa08748374097844e2a6a00fc4cb003d0006000879c812b00040664091800203c2047c001049d00ae000802a8113000405540878002079a042c00104a1020e000826880e70004039407f800205da026c001009900ce000803280d30004034407d80021b1a03bc001069d01d6000840e80e30004092406d80020472033c001020d00c6000803080c70004048405d8002039a02bc00101c5015600080c080a700040544051800203e2027c00108be155413888050f361e5c382876f0fd6106c069826304c2176407b829c809300040764047800202b201fc001040500f6000804e80530004014403980020f2a01ac00101b100be00080e4805b000406e402580020092003cedf000201e400380991de1009e0008050800f005c0d38006803f018c0a4400780020e1400383b10dda3b52005c0011579001e009807880070e14000c01f000e151c1dc800b0002003c001813b14a244841cc911d2246442c00b907f074e298c11181db051220740ff85b515d64492001c01f0006008e09d90c6803f001c016800d004d001e09d80230312007c003402380fa001a00fc00d003e293a003c023000e04ec00190c70002000c0dc90c4804f000c86240238006))) (q (ReplayFast.packedGroup 4 0x398a005c013003e014c00590ca801301e4000c0090022005472680010312003404540018012005472680012101005600a8017003b037c00c40178012007200ac13b221604ec0048e5d002201b488e401180120014731813b223e014c888809f207a0034895803b01a9003605f800c8013005c0048053002a43240088005219a375405190c4802f014c011801580120054008813b002e172c01080250df202bc89240258022005400480170b96008402980250182229c88b82491bcd009600b80110012008401a802b01c2366a010c00521fa017c8808de5014643e200bc00901be003400c80172209007e02980228013003430e8313097a10842648b050012016c2368780802b005400680590c390056010800d000a11fc00a801f0022014c01290d121aa008c83790cd1eda375404e90c4804b00640028fe520f643f487c910101963de2010c47f0b8e006406d802921f10076002910121f2006c72c400d803a003402f401d80320084006813b218e0034027800f82764494016907e801b06ac012800f001a431400e90f8804b443c007c13b004a009c89b800d219606ac017822b1dce085400780111bd9003e00781cd07420ecc0f58ad8805f00940d5803d21fd009e01280271cc1009601881ab16d600340178025219100be0e78775005d) (q (ReplayFast.packedGroup 2 0x3400180570f62007405040018012002c0008005000e3b7c75b8019001e01ac0808e850066361a007c0090006002c0068001009247c476f8019000e3adc9028d870202388c00d8ee0801b017c00c847f001e002a001c0050276447c00080051dd200148808005222200640558003010640f401b8def0202) (ReplayFast.packedGroup 0 0x1a012400e80030002034c08b40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37425 : (runProg 6 (evenMask 217) (s37425,get4 s37425 0) p37425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [28] [16, 32] 1 0 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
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
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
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
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h69 h74 h82 h85 h89 h98 h104 h105 h107 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u43 := (R u107 Z2189 107)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s37425 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3827,(R Z7349 u89 89),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1121,Z4962,Z1121,Z1121⟩,⟨Z1989,(R (R Z5907 u21 21) u85 85),Z1989,Z1989⟩,⟨Z3006,(R Z6834 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z315,Z4078,(R (R (R Z7504 u21 21) u82 82) u85 85),Z315⟩,⟨(R (R Z1356 u74 74) u89 89),Z5173,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u107 Z2232 107),(R (R (R Z6185 u21 21) u74 74) u85 85),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3207 u110 110),(R (R Z7039 u74 74) u82 82),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z613 u74 74),Z4330,(R (R (R Z7638 u21 21) u85 85) u89 89),(R Z613 u74 74)⟩,⟨(R u32 Z1530 32),Z5416,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2435 112),(R (R Z6457 u21 21) u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3417,(R Z7129 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z768,Z4602,(R (R Z7755 u98 98) u116 116),Z768⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5704,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2784 u117 117),(R Z6725 u116 116),(R Z2784 u117 117),(R Z2784 u117 117)⟩,⟨Z3613,(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z180,Z3861,(R Z7403 u82 82),Z180⟩,⟨Z1192,Z5060,Z1192,Z1192⟩,⟨Z2019,(R Z5990 u98 98),Z2019,Z2019⟩,⟨Z3077,Z6886,Z3077,Z3077⟩⟩,⟨⟨Z354,Z4138,(R (R Z7528 u82 82) u98 98),Z354⟩,⟨Z1404,Z5237,Z1404,Z1404⟩,⟨(R u112 Z2280 112),(R Z6240 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3254,(R Z7057 u89 89),Z3254,Z3254⟩⟩,⟨⟨(R Z644 u9 9),Z4407,(R (R Z7656 u21 21) u85 85),(R Z644 u9 9)⟩,⟨Z1570,Z5477,Z1570,Z1570⟩,⟨(R u112 (R (R Z2487 u104 104) u110 110) 112),(R (R Z6488 u21 21) u85 85),(R u112 (R (R Z2487 u104 104) u110 110) 112),(R u112 (R (R Z2487 u104 104) u110 110) 112)⟩,⟨Z3446,(R Z7158 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4709,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1822,Z5734,Z1822,Z1822⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z6755 u74 74),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3647,(R (R Z7254 u74 74) u98 98),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3880,(R (R Z7431 u21 21) u85 85),(R u1 Z212 1)⟩,⟨(R u32 Z1216 32),Z5093,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),(R Z6064 u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3115,(R Z6921 u89 89),Z3115,Z3115⟩⟩,⟨⟨(R Z405 u104 104),Z4203,(R Z7563 u82 82),(R Z405 u104 104)⟩,⟨(R u32 Z1431 32),Z5280,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u105 Z2334 105),(R Z6310 u98 98),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3319,(R (R (R Z7083 u21 21) u82 82) u85 85),Z3319,Z3319⟩⟩,⟨⟨Z671,Z4466,(R (R Z7680 u21 21) u85 85),Z671⟩,⟨(R u96 Z1604 96),Z5538,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u49 Z2686 49),(R Z6564 u98 98),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3495,(R (R Z7177 u74 74) u89 89),Z3495,Z3495⟩⟩,⟨⟨(R Z984 u115 115),Z4763,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1881,Z5784,Z1881,Z1881⟩,⟨(R u113 Z2924 113),(R Z6787 u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3682,(R Z7296 u89 89),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z289,Z4002,(R Z7462 u116 116),Z289⟩,⟨(R (R Z1278 u9 9) u57 57),Z5133,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2159 u41 41),(R Z6127 u89 89),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3163,(R (R (R Z6976 u21 21) u85 85) u116 116),Z3163,Z3163⟩⟩,⟨⟨(R u107 Z542 107),Z4262,(R Z7592 u98 98),(R u107 Z542 107)⟩,⟨Z1479,Z5363,Z1479,Z1479⟩,⟨(R u48 Z2363 48),(R Z6396 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,(R (R (R Z7108 u21 21) u85 85) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z735,Z4526,(R Z7702 u89 89),Z735⟩,⟨(R u96 Z1643 96),Z5623,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2756 u50 50),(R Z6664 u116 116),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3539,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3539,Z3539⟩⟩,⟨⟨Z1015,Z4874,Z1015,Z1015⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨Z2979,Z6815,Z2979,Z2979⟩,⟨Z3767,(R Z7326 u116 116),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3832,(R Z7354 u98 98),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5001,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1993,Z5955,Z1993,Z1993⟩,⟨(R (R (R Z3025 u43 43) u51 51) u57 57),(R (R Z6842 u98 98) u116 116),(R (R (R Z3025 u43 43) u51 51) u57 57),(R (R (R Z3025 u43 43) u51 51) u57 57)⟩⟩,⟨⟨(R Z323 u3 3),Z4090,(R (R (R Z7509 u21 21) u82 82) u85 85),(R Z323 u3 3)⟩,⟨Z1360,Z5186,Z1360,Z1360⟩,⟨Z2242,(R (R Z6190 u74 74) u89 89),Z2242,Z2242⟩,⟨Z3222,(R (R Z7043 u74 74) u98 98),Z3222,Z3222⟩⟩,⟨⟨Z618,Z4354,(R (R (R Z7642 u21 21) u85 85) u89 89),Z618⟩,⟨(R u32 Z1534 32),Z5434,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2457 48),(R (R Z6462 u21 21) u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3424,(R Z7135 u98 98),Z3424,Z3424⟩⟩,⟨⟨Z774,Z4618,Z7774,Z774⟩,⟨(R Z1734 u2 2),Z5712,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨Z2791,(R Z6738 u98 98),Z2791,Z2791⟩,⟨Z3617,(R (R (R Z7236 u21 21) u74 74) u85 85),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z185,Z3866,(R (R Z7411 u21 21) u85 85),Z185⟩,⟨(R Z1196 u85 85),Z5064,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2024 u104 104),(R Z6008 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3088,Z6897,Z3088,Z3088⟩⟩,⟨⟨Z372,Z4150,(R Z7535 u82 82),Z372⟩,⟨(R Z1409 u89 89),Z5253,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2295,(R (R Z6248 u21 21) u85 85),Z2295,Z2295⟩,⟨Z3262,(R Z7062 u116 116),Z3262,Z3262⟩⟩,⟨⟨Z650,Z4422,(R (R (R Z7661 u21 21) u85 85) u116 116),Z650⟩,⟨(R u32 Z1576 32),Z5484,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2519 113),(R (R Z6512 u89 89) u116 116),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,(R Z7162 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z894,Z4715,Z894,Z894⟩,⟨Z1837,Z5746,Z1837,Z1837⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6761 u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z3658,(R Z7264 u74 74),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z261,Z3884,(R Z7435 u89 89),Z261⟩,⟨(R u96 Z1229 96),Z5100,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u107 (R u105 Z2113 105) 107),(R Z6102 u74 74),(R u107 (R u105 Z2113 105) 107),(R u107 (R u105 Z2113 105) 107)⟩,⟨(R Z3131 u57 57),(R (R Z6934 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z471,Z4214,(R (R Z7570 u21 21) u85 85),Z471⟩,⟨(R u96 Z1445 96),Z5303,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u105 Z2339 105),Z6334,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3323,(R (R Z7089 u82 82) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z679,Z4482,(R (R Z7684 u21 21) u85 85),Z679⟩,⟨(R u96 Z1608 96),Z5547,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u49 Z2698 49),(R Z6580 u116 116),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3501,(R (R Z7188 u74 74) u82 82),Z3501,Z3501⟩⟩,⟨⟨Z989,Z4779,Z989,Z989⟩,⟨Z1891,Z5788,Z1891,Z1891⟩,⟨(R u113 (R u105 Z2936 105) 113),(R (R Z6796 u82 82) u98 98),(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩,⟨Z3715,(R Z7301 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z293,Z4018,(R Z7476 u116 116),Z293⟩,⟨Z1309,Z5140,Z1309,Z1309⟩,⟨(R u107 (R u105 Z2217 105) 107),(R Z6146 u116 116),(R u107 (R u105 Z2217 105) 107),(R u107 (R u105 Z2217 105) 107)⟩,⟨Z3167,(R (R Z6980 u21 21) u85 85),Z3167,Z3167⟩⟩,⟨⟨Z550,Z4278,Z7600,Z550⟩,⟨Z1502,Z5371,Z1502,Z1502⟩,⟨(R u48 Z2404 48),(R Z6408 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,(R (R Z7113 u21 21) u85 85),Z3375,Z3375⟩⟩,⟨⟨Z739,Z4546,(R Z7709 u89 89),Z739⟩,⟨(R u96 Z1647 96),Z5634,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2772,Z6682,Z2772,Z2772⟩,⟨Z3555,(R (R Z7210 u74 74) u82 82),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z4910,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1941,Z5864,Z1941,Z1941⟩,⟨Z2988,(R (R Z6820 u21 21) u85 85),Z2988,Z2988⟩,⟨Z3774,(R (R Z7334 u21 21) u85 85),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3849,Z7375,Z158⟩,⟨(R Z1147 u82 82),Z5025,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1999,Z5970,Z1999,Z1999⟩,⟨Z3032,Z6851,Z3032,Z3032⟩⟩,⟨⟨Z336,Z4110,(R (R Z7513 u82 82) u89 89),Z336⟩,⟨Z1374,Z5198,Z1374,Z1374⟩,⟨(R u48 Z2259 48),(R Z6202 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3232,(R Z7048 u74 74),Z3232,Z3232⟩⟩,⟨⟨Z626,Z4374,(R (R (R Z7647 u21 21) u85 85) u98 98),Z626⟩,⟨(R u96 Z1548 96),Z5453,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2466 48),(R (R (R Z6470 u21 21) u85 85) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3432,Z7141,Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4638,Z7812,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨Z2803,Z6745,Z2803,Z2803⟩,⟨Z3632,(R (R Z7240 u74 74) u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3872,Z7421,(R Z189 u67 67)⟩,⟨(R Z1200 u85 85),Z5069,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2028 u104 104),(R Z6036 u74 74),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3101,(R (R (R Z6905 u21 21) u74 74) u85 85),Z3101,Z3101⟩⟩,⟨⟨Z379,Z4170,(R (R Z7552 u82 82) u116 116),Z379⟩,⟨(R u32 Z1414 32),Z5260,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2311,Z6280,Z2311,Z2311⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7066,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z657,Z4434,(R (R Z7665 u21 21) u85 85),Z657⟩,⟨(R u32 Z1580 32),Z5503,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2645,(R Z6532 u89 89),Z2645,Z2645⟩,⟨Z3462,Z7167,Z3462,Z3462⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4725,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5750,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2865,(R (R Z6767 u21 21) u85 85),Z2865,Z2865⟩,⟨Z3665,(R (R Z7280 u74 74) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3931,(R Z7441 u89 89),(R Z268 u2 2)⟩,⟨(R u96 Z1238 96),Z5116,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u107 (R u105 Z2125 105) 107),(R Z6115 u82 82),(R u107 (R u105 Z2125 105) 107),(R u107 (R u105 Z2125 105) 107)⟩,⟨Z3141,(R Z6956 u82 82),Z3141,Z3141⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4234,(R (R Z7575 u21 21) u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1452 96),Z5308,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6354 u21 21) u82 82) u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3327,(R Z7096 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z695,Z4502,(R (R Z7688 u89 89) u98 98),Z695⟩,⟨(R u32 Z1629 32),Z5591,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2742,(R Z6608 u116 116),Z2742,Z2742⟩,⟨Z3510,(R Z7193 u74 74),Z3510,Z3510⟩⟩,⟨⟨Z999,Z4828,Z999,Z999⟩,⟨Z1897,Z5811,Z1897,Z1897⟩,⟨Z2962,(R Z6803 u82 82),Z2962,Z2962⟩,⟨Z3758,(R Z7307 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4042,(R (R Z7490 u82 82) u89 89),(R Z297 u69 69)⟩,⟨Z1316,Z5145,Z1316,Z1316⟩,⟨(R u107 Z2224 107),Z6159,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3181,(R Z6987 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z565,Z4298,(R Z7620 u116 116),Z565⟩,⟨(R Z1516 u85 85),Z5379,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2411 48),Z6444,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,(R (R Z7117 u21 21) u85 85),Z3388,Z3388⟩⟩,⟨⟨Z745,Z4558,(R (R Z7720 u89 89) u116 116),Z745⟩,⟨(R u96 Z1651 96),Z5648,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2776,Z6698,Z2776,Z2776⟩,⟨Z3564,(R (R Z7221 u74 74) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z4919,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1960,Z5868,Z1960,Z1960⟩,⟨Z2992,(R (R Z6825 u21 21) u85 85),Z2992,Z2992⟩,⟨Z3799,(R (R Z7339 u21 21) u85 85),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3856,(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R Z163 u2 2) u3 3)⟩,⟨Z1173,Z5056,Z1173,Z1173⟩,⟨Z2015,(R (R Z5981 u21 21) u85 85),Z2015,Z2015⟩,⟨(R Z3047 u115 115),(R Z6872 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4123,(R (R Z7519 u82 82) u89 89),(R (R Z349 u67 67) u69 69)⟩,⟨Z1380,Z5221,Z1380,Z1380⟩,⟨(R u112 (R u107 Z2273 107) 112),(R Z6224 u74 74),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,⟨Z3236,(R Z7052 u74 74),Z3236,Z3236⟩⟩,⟨⟨Z633,Z4390,(R (R (R Z7651 u21 21) u85 85) u98 98),Z633⟩,⟨(R u96 Z1558 96),Z5463,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2475 112),(R (R Z6478 u21 21) u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3437,(R Z7146 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4666,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u107 Z1796 107),Z5727,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2821,(R Z6751 u74 74),Z2821,Z2821⟩,⟨Z3639,(R (R Z7245 u74 74) u89 89),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3876,(R (R Z7426 u21 21) u85 85),(R u1 Z199 1)⟩,⟨(R u32 Z1209 32),Z5077,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3107,(R Z6914 u74 74),Z3107,Z3107⟩⟩,⟨⟨Z391,Z4190,(R (R Z7556 u82 82) u116 116),Z391⟩,⟨(R u32 Z1424 32),Z5265,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2319,(R Z6294 u82 82),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7072 u98 98),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z666 u69 69),Z4454,(R (R (R Z7675 u21 21) u85 85) u116 116),(R Z666 u69 69)⟩,⟨(R u96 Z1600 96),Z5508,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z6548 u98 98) u116 116),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3467,Z7172,Z3467,Z3467⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4751,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1871,Z5759,Z1871,Z1871⟩,⟨(R Z2890 u104 104),Z6777,(R Z2890 u104 104),(R Z2890 u104 104)⟩,⟨Z3675,(R Z7291 u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z284,Z3986,(R Z7450 u98 98),Z284⟩,⟨(R u96 Z1245 96),Z5122,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2151,(R (R Z6122 u21 21) u85 85),Z2151,Z2151⟩,⟨(R Z3155 u117 117),(R (R (R Z6971 u21 21) u85 85) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z518,Z4246,(R Z7584 u89 89),Z518⟩,⟨Z1463,Z5330,Z1463,Z1463⟩,⟨(R u48 Z2359 48),(R Z6372 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3335,Z7103,Z3335,Z3335⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4511,(R (R Z7694 u89 89) u98 98),(R (R Z720 u74 74) u110 110)⟩,⟨(R u32 Z1636 32),Z5603,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2749,Z6620,Z2749,Z2749⟩,⟨Z3531,(R Z7198 u74 74),Z3531,Z3531⟩⟩,⟨⟨Z1004,Z4863,Z1004,Z1004⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5815,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6808 u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3762,(R (R Z7314 u82 82) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z308,Z4062,(R Z7499 u82 82),Z308⟩,⟨Z1330,Z5160,Z1330,Z1330⟩,⟨(R u107 (R u105 Z2228 105) 107),(R Z6174 u74 74),(R u107 (R u105 Z2228 105) 107),(R u107 (R u105 Z2228 105) 107)⟩,⟨Z3191,Z7007,Z3191,Z3191⟩⟩,⟨⟨Z588,Z4314,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z588⟩,⟨(R u32 Z1520 32),Z5410,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2431 112),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,(R (R Z7122 u89 89) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z761,Z4578,(R Z7730 u89 89),Z761⟩,⟨(R u96 Z1655 96),Z5671,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2780,(R Z6717 u82 82),Z2780,Z2780⟩,⟨Z3589,(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),Z3589,Z3589⟩⟩,⟨⟨Z1113,Z4942,Z1113,Z1113⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),Z5872,(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨Z2996,(R (R Z6829 u89 89) u98 98),Z2996,Z2996⟩,⟨Z3820,(R (R Z7343 u89 89) u98 98),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R Z7350 u89 89),(R u65 Z21 65)⟩,⟨Z1137,Z4964,Z1137,Z1137⟩,⟨Z1990,(R Z5914 u98 98),Z1990,Z1990⟩,⟨(R (R (R Z3020 u43 43) u51 51) u57 57),(R Z6835 u89 89),(R (R (R Z3020 u43 43) u51 51) u57 57),(R (R (R Z3020 u43 43) u51 51) u57 57)⟩⟩,⟨⟨Z316,Z4082,(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),Z316⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5183,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u107 Z2233 107),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3208 u110 110),(R Z7040 u74 74),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z614 u74 74),Z4334,(R (R (R Z7639 u21 21) u85 85) u89 89),(R Z614 u74 74)⟩,⟨(R u32 Z1531 32),Z5417,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2436 112),(R (R Z6458 u21 21) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3418,(R (R Z7131 u98 98) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z771,Z4605,(R (R Z7756 u98 98) u116 116),Z771⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5706,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2785 u117 117),(R Z6731 u74 74),(R Z2785 u117 117),(R Z2785 u117 117)⟩,⟨Z3614,(R (R (R Z7233 u21 21) u74 74) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z181,Z3862,(R (R Z7405 u82 82) u116 116),Z181⟩,⟨Z1193,Z5061,Z1193,Z1193⟩,⟨Z2021,(R Z5992 u98 98),Z2021,Z2021⟩,⟨Z3078,(R (R Z6889 u21 21) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z356,Z4142,(R (R Z7530 u82 82) u98 98),Z356⟩,⟨Z1406,Z5240,Z1406,Z1406⟩,⟨(R u112 Z2281 112),Z6244,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3255,(R Z7058 u98 98),Z3255,Z3255⟩⟩,⟨⟨Z645,Z4410,(R (R Z7657 u21 21) u85 85),Z645⟩,⟨(R u32 Z1573 32),Z5478,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R Z6490 u21 21) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3447,(R Z7159 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4710,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,Z5743,Z1828,Z1828⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z6758 u74 74) u116 116),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z3649,(R Z7260 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z247,Z3881,(R (R Z7432 u21 21) u85 85),Z247⟩,⟨(R u32 Z1218 32),Z5095,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),(R Z6080 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3120,Z6923,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z443 65),Z4206,(R (R (R Z7567 u21 21) u85 85) u89 89),(R u65 Z443 65)⟩,⟨(R u32 Z1432 32),Z5281,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2335,(R Z6312 u98 98),Z2335,Z2335⟩,⟨Z3320,(R (R Z7084 u82 82) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z676,Z4470,(R (R Z7681 u21 21) u85 85),Z676⟩,⟨(R u96 Z1605 96),Z5540,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u49 Z2687 49),(R Z6566 u98 98),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3496,(R Z7179 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4768,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1885,Z5785,Z1885,Z1885⟩,⟨(R u113 (R u105 Z2927 105) 113),(R Z6793 u82 82),(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩,⟨Z3684,(R Z7297 u98 98),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z290,Z4006,Z7467,Z290⟩,⟨(R (R Z1279 u9 9) u57 57),Z5137,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2162,(R Z6130 u98 98),Z2162,Z2162⟩,⟨Z3164,(R (R Z6977 u21 21) u85 85),Z3164,Z3164⟩⟩,⟨⟨Z544,Z4266,(R Z7594 u98 98),Z544⟩,⟨Z1482,Z5368,Z1482,Z1482⟩,⟨(R u48 Z2364 48),(R Z6400 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R (R Z7109 u21 21) u85 85),Z3352,Z3352⟩⟩,⟨⟨Z736,Z4534,(R (R Z7706 u89 89) u116 116),Z736⟩,⟨(R u96 Z1644 96),Z5624,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2757 u50 50),(R Z6668 u116 116),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3540,(R (R (R Z7205 u74 74) u82 82) u98 98),Z3540,Z3540⟩⟩,⟨⟨Z1021,Z4900,Z1021,Z1021⟩,⟨Z1934,Z5848,Z1934,Z1934⟩,⟨Z2983,Z6816,Z2983,Z2983⟩,⟨Z3769,Z7328,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3842,(R (R Z7356 u98 98) u116 116),(R u65 Z62 65)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5002,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1996,Z5956,Z1996,Z1996⟩,⟨Z3026,(R Z6843 u98 98),Z3026,Z3026⟩⟩,⟨⟨(R Z326 u3 3),Z4094,(R (R (R Z7510 u21 21) u82 82) u85 85),(R Z326 u3 3)⟩,⟨Z1362,Z5189,Z1362,Z1362⟩,⟨(R u48 Z2253 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3223,(R Z7044 u74 74),Z3223,Z3223⟩⟩,⟨⟨Z620,Z4358,(R (R (R Z7643 u21 21) u85 85) u98 98),Z620⟩,⟨(R u32 Z1535 32),Z5436,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2458 48),(R (R Z6463 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3427,(R Z7136 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z775,Z4622,Z7791,Z775⟩,⟨(R (R Z1735 u2 2) u50 50),Z5713,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨Z2795,Z6739,Z2795,Z2795⟩,⟨Z3618,(R (R (R Z7237 u21 21) u74 74) u85 85),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z186,Z3868,(R Z7413 u98 98),Z186⟩,⟨(R Z1197 u85 85),Z5065,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R Z2025 u104 104),Z6020,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3094,(R Z6902 u74 74),Z3094,Z3094⟩⟩,⟨⟨Z374,Z4154,(R Z7536 u82 82),Z374⟩,⟨(R Z1410 u89 89),Z5257,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2304,(R Z6250 u89 89),Z2304,Z2304⟩,⟨Z3264,Z7063,Z3264,Z3264⟩⟩,⟨⟨Z651,Z4426,(R (R Z7662 u21 21) u85 85),Z651⟩,⟨(R u32 Z1577 32),Z5486,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R Z6516 u89 89),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117)⟩,⟨Z3455,Z7164,Z3455,Z3455⟩⟩,⟨⟨(R Z904 u2 2),Z4718,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1843,Z5747,Z1843,Z1843⟩,⟨Z2840,(R Z6762 u74 74),Z2840,Z2840⟩,⟨Z3660,(R Z7267 u74 74),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z262,Z3885,(R Z7436 u89 89),Z262⟩,⟨(R u96 Z1232 96),Z5104,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u105 Z2116 105),(R Z6104 u74 74),(R u105 Z2116 105),(R u105 Z2116 105)⟩,⟨Z3132,(R Z6940 u116 116),Z3132,Z3132⟩⟩,⟨⟨Z472,Z4218,(R (R (R Z7572 u21 21) u85 85) u116 116),Z472⟩,⟨(R u96 Z1446 96),Z5304,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u105 Z2340 105),Z6348,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3324,(R Z7091 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z680,Z4486,(R (R Z7685 u21 21) u85 85),Z680⟩,⟨Z1624,Z5550,Z1624,Z1624⟩,⟨Z2734,Z6598,Z2734,Z2734⟩,⟨Z3503,(R Z7189 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z990,Z4789,Z990,Z990⟩,⟨Z1892,Z5792,Z1892,Z1892⟩,⟨Z2946,(R Z6797 u82 82),Z2946,Z2946⟩,⟨Z3733,Z7302,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4022,Z7482,(R Z294 u69 69)⟩,⟨Z1312,Z5141,Z1312,Z1312⟩,⟨(R u107 (R u105 Z2218 105) 107),(R Z6148 u116 116),(R u107 (R u105 Z2218 105) 107),(R u107 (R u105 Z2218 105) 107)⟩,⟨Z3175,(R (R Z6981 u21 21) u85 85),Z3175,Z3175⟩⟩,⟨⟨(R u107 Z554 107),Z4282,Z7602,(R u107 Z554 107)⟩,⟨Z1508,Z5372,Z1508,Z1508⟩,⟨(R u48 Z2405 48),(R Z6410 u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3378,(R (R Z7114 u21 21) u85 85),Z3378,Z3378⟩⟩,⟨⟨Z740,Z4547,(R Z7710 u89 89),Z740⟩,⟨(R u96 Z1648 96),Z5635,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2773,Z6686,Z2773,Z2773⟩,⟨Z3559,(R (R Z7211 u74 74) u82 82),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z4911,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1943,Z5865,Z1943,Z1943⟩,⟨Z2989,(R (R Z6821 u21 21) u85 85),Z2989,Z2989⟩,⟨Z3793,(R (R Z7335 u21 21) u85 85),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3852,(R Z7384 u116 116),Z159⟩,⟨Z1148,Z5027,Z1148,Z1148⟩,⟨Z2001,(R Z5974 u82 82),Z2001,Z2001⟩,⟨(R u107 Z3035 107),(R Z6869 u116 116),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z346,Z4114,(R (R Z7514 u82 82) u89 89),Z346⟩,⟨Z1375,Z5203,Z1375,Z1375⟩,⟨(R u48 Z2260 48),(R (R Z6209 u74 74) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3233,(R Z7049 u74 74),Z3233,Z3233⟩⟩,⟨⟨Z627,Z4378,(R (R (R Z7648 u21 21) u85 85) u98 98),Z627⟩,⟨(R u96 Z1549 96),Z5454,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2468 48),(R (R (R Z6472 u21 21) u85 85) u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3433,Z7142,Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4646,Z7814,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5720,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2807,(R Z6748 u74 74),Z2807,Z2807⟩,⟨Z3633,(R (R (R Z7242 u74 74) u89 89) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3873,(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z190 u67 67)⟩,⟨Z1201,Z5070,Z1201,Z1201⟩,⟨(R u48 Z2032 48),Z6040,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3103 u116 116),(R (R Z6906 u74 74) u89 89),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z380,Z4171,(R (R Z7553 u82 82) u116 116),Z380⟩,⟨(R u32 Z1418 32),Z5261,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2315,Z6284,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7067,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z660,Z4438,(R (R Z7666 u21 21) u85 85),Z660⟩,⟨(R u32 Z1581 32),Z5504,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2646,(R Z6536 u98 98),Z2646,Z2646⟩,⟨Z3463,Z7168,Z3463,Z3463⟩⟩,⟨⟨Z936,Z4726,Z936,Z936⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),Z5751,(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2866,(R Z6768 u89 89),Z2866,Z2866⟩,⟨Z3668,(R (R Z7281 u74 74) u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3974,(R Z7445 u98 98),(R Z269 u2 2)⟩,⟨(R u96 Z1241 96),Z5117,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u105 Z2128 105),(R Z6116 u82 82),(R u105 Z2128 105),(R u105 Z2128 105)⟩,⟨Z3147,(R (R Z6959 u21 21) u85 85),Z3147,Z3147⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4235,(R (R Z7576 u21 21) u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1456 96),Z5309,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2350 48),(R (R (R Z6356 u21 21) u82 82) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3328,Z7098,Z3328,Z3328⟩⟩,⟨⟨Z697,Z4506,(R (R Z7689 u89 89) u98 98),Z697⟩,⟨(R u32 Z1631 32),Z5597,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2743,Z6612,Z2743,Z2743⟩,⟨Z3515,(R Z7194 u74 74),Z3515,Z3515⟩⟩,⟨⟨Z1001,Z4848,Z1001,Z1001⟩,⟨Z1899,Z5812,Z1899,Z1899⟩,⟨Z2965,(R Z6804 u82 82),Z2965,Z2965⟩,⟨Z3759,(R (R (R Z7308 u21 21) u82 82) u85 85),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4050,(R (R Z7491 u82 82) u98 98),(R Z298 u69 69)⟩,⟨Z1317,Z5146,Z1317,Z1317⟩,⟨(R u107 Z2225 107),Z6160,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3182,(R Z6989 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z567,Z4302,(R Z7621 u116 116),Z567⟩,⟨(R (R Z1517 u85 85) u89 89),Z5380,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u112 (R u107 Z2428 107) 112),Z6446,(R u112 (R u107 Z2428 107) 112),(R u112 (R u107 Z2428 107) 112)⟩,⟨Z3392,(R (R Z7118 u89 89) u98 98),Z3392,Z3392⟩⟩,⟨⟨Z747,Z4562,(R Z7724 u89 89),Z747⟩,⟨(R u96 Z1652 96),Z5649,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2777,Z6708,Z2777,Z2777⟩,⟨Z3566,(R Z7223 u74 74),Z3566,Z3566⟩⟩,⟨⟨Z1095,Z4926,Z1095,Z1095⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),Z5869,(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨Z2993,(R (R Z6826 u21 21) u85 85),Z2993,Z2993⟩,⟨Z3800,(R (R Z7340 u21 21) u85 85),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3858,(R (R Z7400 u82 82) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1180,Z5057,Z1180,Z1180⟩,⟨Z2016,(R (R Z5982 u21 21) u85 85),Z2016,Z2016⟩,⟨Z3054,(R Z6873 u116 116),Z3054,Z3054⟩⟩,⟨⟨(R Z351 u67 67),Z4126,(R (R (R Z7525 u82 82) u98 98) u116 116),(R Z351 u67 67)⟩,⟨Z1381,Z5224,Z1381,Z1381⟩,⟨(R u112 (R u107 Z2274 107) 112),(R Z6230 u74 74),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,⟨Z3248,Z7053,Z3248,Z3248⟩⟩,⟨⟨Z634,Z4394,(R (R Z7652 u21 21) u85 85),Z634⟩,⟨(R u96 Z1559 96),Z5464,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2476 112),(R (R Z6480 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3439,Z7147,Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4694,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5728,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2822,(R (R (R Z6752 u21 21) u74 74) u85 85),Z2822,Z2822⟩,⟨Z3641,(R (R Z7246 u74 74) u89 89),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3877,(R (R (R Z7428 u21 21) u85 85) u116 116),(R u1 Z201 1)⟩,⟨(R u32 Z1210 32),Z5078,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3108,(R Z6915 u74 74),Z3108,Z3108⟩⟩,⟨⟨(R Z401 u104 104),Z4194,(R Z7557 u82 82),(R Z401 u104 104)⟩,⟨(R u32 Z1425 32),Z5266,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2320 u41 41),(R (R Z6301 u21 21) u85 85),(R Z2320 u41 41),(R Z2320 u41 41)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7076 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z668 u69 69),Z4455,(R (R (R Z7676 u21 21) u85 85) u116 116),(R Z668 u69 69)⟩,⟨(R u96 Z1601 96),Z5511,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6552 u98 98),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3488,(R (R Z7174 u74 74) u82 82),Z3488,Z3488⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4757,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1873,Z5764,Z1873,Z1873⟩,⟨(R (R Z2891 u104 104) u116 116),(R (R Z6781 u21 21) u85 85),(R (R Z2891 u104 104) u116 116),(R (R Z2891 u104 104) u116 116)⟩,⟨Z3677,(R Z7293 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z286,Z3990,(R Z7455 u116 116),Z286⟩,⟨(R u96 Z1247 96),Z5123,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2154,(R (R Z6123 u21 21) u85 85),Z2154,Z2154⟩,⟨(R Z3156 u117 117),(R (R (R Z6972 u21 21) u85 85) u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u43 43),Z4250,(R Z7586 u89 89),(R (R (R Z534 u3 3) u9 9) u43 43)⟩,⟨Z1466,Z5342,Z1466,Z1466⟩,⟨(R u48 Z2360 48),(R (R Z6380 u82 82) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,Z7104,Z3337,Z3337⟩⟩,⟨⟨(R Z721 u110 110),Z4514,(R Z7697 u89 89),(R Z721 u110 110)⟩,⟨(R u32 Z1638 32),Z5610,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2750,Z6624,Z2750,Z2750⟩,⟨Z3533,(R Z7199 u74 74),Z3533,Z3533⟩⟩,⟨⟨Z1005,Z4865,Z1005,Z1005⟩,⟨Z1924,Z5816,Z1924,Z1924⟩,⟨(R (R Z2971 u50 50) u57 57),Z6809,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3763,(R (R Z7320 u21 21) u85 85),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z309,Z4066,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z309⟩,⟨Z1333,Z5161,Z1333,Z1333⟩,⟨(R u107 (R u105 Z2229 105) 107),(R Z6176 u74 74),(R u107 (R u105 Z2229 105) 107),(R u107 (R u105 Z2229 105) 107)⟩,⟨Z3193,(R Z7025 u116 116),Z3193,Z3193⟩⟩,⟨⟨Z590,Z4318,(R (R (R Z7634 u21 21) u85 85) u89 89),Z590⟩,⟨(R u32 Z1521 32),Z5411,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 (R u107 Z2432 107) 112),(R (R (R Z6453 u21 21) u85 85) u98 98),(R u112 (R u107 Z2432 107) 112),(R u112 (R u107 Z2432 107) 112)⟩,⟨Z3397,(R Z7123 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z764,Z4582,(R Z7733 u98 98),Z764⟩,⟨(R u96 Z1656 96),Z5679,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2781 u117 117),Z6718,(R Z2781 u117 117),(R Z2781 u117 117)⟩,⟨Z3591,(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),Z3591,Z3591⟩⟩,⟨⟨Z1114,Z4945,Z1114,Z1114⟩,⟨Z1977,Z5879,Z1977,Z1977⟩,⟨Z2997,(R Z6830 u89 89),Z2997,Z2997⟩,⟨Z3821,(R Z7345 u89 89),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R Z7351 u89 89),(R u65 Z22 65)⟩,⟨Z1141,Z4981,Z1141,Z1141⟩,⟨Z1991,Z5922,Z1991,Z1991⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6836 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z320,Z4083,(R (R (R Z7507 u21 21) u82 82) u85 85),Z320⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5184,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u107 Z2234 107),(R (R (R Z6187 u21 21) u74 74) u85 85),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3210 u110 110),(R (R (R Z7041 u21 21) u74 74) u85 85),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z616,Z4338,(R (R (R Z7640 u21 21) u85 85) u89 89),Z616⟩,⟨(R u32 Z1532 32),Z5427,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2437 112),(R (R Z6460 u21 21) u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3420,(R Z7132 u98 98),Z3420,Z3420⟩⟩,⟨⟨Z772,Z4607,(R (R Z7757 u98 98) u116 116),Z772⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5707,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2787,(R Z6734 u82 82),Z2787,Z2787⟩,⟨Z3615,(R (R (R Z7234 u21 21) u74 74) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z182,Z3863,(R Z7406 u82 82),Z182⟩,⟨Z1194,Z5062,Z1194,Z1194⟩,⟨Z2022,Z5994,Z2022,Z2022⟩,⟨Z3081,(R Z6891 u98 98),Z3081,Z3081⟩⟩,⟨⟨Z359,Z4146,(R Z7531 u82 82),Z359⟩,⟨(R Z1407 u89 89),Z5242,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2285 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3260,Z7059,Z3260,Z3260⟩⟩,⟨⟨Z647,Z4414,(R (R Z7658 u21 21) u85 85),Z647⟩,⟨(R u32 Z1574 32),Z5479,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2508 113),(R (R Z6492 u21 21) u85 85),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,(R Z7160 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4713,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1830,Z5744,Z1830,Z1830⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z6759 u74 74),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z3651,(R Z7261 u74 74),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z256,Z3882,(R (R Z7433 u21 21) u85 85),Z256⟩,⟨(R u32 Z1219 32),Z5097,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),Z6084,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3121,Z6930,Z3121,Z3121⟩⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4210,(R (R (R Z7568 u21 21) u85 85) u98 98),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u96 Z1440 96),Z5287,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2336,Z6320,Z2336,Z2336⟩,⟨Z3321,(R (R Z7085 u82 82) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z677,Z4474,(R (R Z7682 u21 21) u85 85),Z677⟩,⟨(R u96 Z1606 96),Z5541,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u49 Z2692 49),(R Z6568 u98 98),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3498,(R Z7185 u74 74),Z3498,Z3498⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4773,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1886,Z5786,Z1886,Z1886⟩,⟨(R u113 Z2930 113),(R (R (R Z6794 u21 21) u82 82) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3708,Z7298,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z291,Z4010,(R Z7474 u116 116),Z291⟩,⟨(R (R Z1280 u9 9) u57 57),Z5138,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u105 Z2165 105),(R Z6132 u98 98),(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3165,(R (R Z6978 u21 21) u85 85),Z3165,Z3165⟩⟩,⟨⟨(R u107 Z545 107),Z4270,(R Z7595 u98 98),(R u107 Z545 107)⟩,⟨Z1485,Z5369,Z1485,Z1485⟩,⟨Z2401,(R (R Z6402 u21 21) u85 85),Z2401,Z2401⟩,⟨Z3359,(R (R Z7110 u21 21) u85 85),Z3359,Z3359⟩⟩,⟨⟨Z737,Z4538,(R Z7707 u89 89),Z737⟩,⟨(R u96 Z1645 96),Z5625,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z2759 u50 50),(R Z6670 u116 116),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3542,(R (R Z7206 u74 74) u82 82),Z3542,Z3542⟩⟩,⟨⟨Z1023,Z4903,Z1023,Z1023⟩,⟨Z1936,Z5849,Z1936,Z1936⟩,⟨Z2984,(R (R (R Z6818 u21 21) u85 85) u89 89),Z2984,Z2984⟩,⟨Z3771,(R (R (R Z7332 u21 21) u85 85) u89 89),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3847,Z7362,(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨(R Z1145 u85 85),Z5007,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1997,Z5958,Z1997,Z1997⟩,⟨Z3029,(R Z6847 u98 98),Z3029,Z3029⟩⟩,⟨⟨Z334,Z4102,(R (R (R Z7511 u21 21) u82 82) u85 85),Z334⟩,⟨Z1371,Z5192,Z1371,Z1371⟩,⟨(R u48 Z2254 48),(R (R Z6194 u74 74) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3226,(R Z7045 u74 74),Z3226,Z3226⟩⟩,⟨⟨Z621,Z4362,(R (R (R Z7644 u21 21) u85 85) u98 98),Z621⟩,⟨(R u96 Z1546 96),Z5439,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2461 48),(R (R Z6464 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3428,(R Z7139 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z777,Z4630,Z7808,Z777⟩,⟨(R (R Z1736 u2 2) u50 50),Z5714,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨Z2796,(R Z6742 u116 116),Z2796,Z2796⟩,⟨Z3619,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z187,Z3869,Z7414,Z187⟩,⟨(R Z1198 u85 85),Z5066,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2026 u104 104),Z6028,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R Z3099 u116 116),(R (R Z6903 u74 74) u82 82),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z377,Z4158,(R Z7542 u82 82),Z377⟩,⟨(R Z1412 u89 89),Z5258,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2305,(R Z6252 u89 89),Z2305,Z2305⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7064,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z654,Z4430,(R (R Z7663 u21 21) u85 85),Z654⟩,⟨(R u32 Z1578 32),Z5492,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2553 113),(R Z6524 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3456,Z7165,Z3456,Z3456⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4721,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1844,Z5748,Z1844,Z1844⟩,⟨Z2841,(R Z6765 u82 82),Z2841,Z2841⟩,⟨Z3661,(R (R Z7278 u74 74) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z263,Z3886,(R (R Z7438 u89 89) u116 116),Z263⟩,⟨(R u96 Z1235 96),Z5105,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u107 (R u105 Z2121 105) 107),Z6108,(R u107 (R u105 Z2121 105) 107),(R u107 (R u105 Z2121 105) 107)⟩,⟨Z3134,(R (R (R Z6947 u21 21) u82 82) u85 85),Z3134,Z3134⟩⟩,⟨⟨Z475,Z4222,(R (R Z7573 u21 21) u85 85),Z475⟩,⟨(R u96 Z1450 96),Z5305,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2341,(R Z6352 u82 82),Z2341,Z2341⟩,⟨Z3325,(R Z7092 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z692,Z4494,(R (R Z7686 u21 21) u85 85),Z692⟩,⟨(R u32 Z1627 32),Z5555,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2736,Z6600,Z2736,Z2736⟩,⟨Z3505,(R (R (R Z7190 u21 21) u74 74) u85 85),Z3505,Z3505⟩⟩,⟨⟨Z992,Z4804,Z992,Z992⟩,⟨Z1894,Z5794,Z1894,Z1894⟩,⟨Z2958,(R (R Z6800 u82 82) u116 116),Z2958,Z2958⟩,⟨Z3735,Z7304,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4030,Z7485,(R Z295 u69 69)⟩,⟨Z1314,Z5143,Z1314,Z1314⟩,⟨(R u107 (R u105 Z2219 105) 107),Z6150,(R u107 (R u105 Z2219 105) 107),(R u107 (R u105 Z2219 105) 107)⟩,⟨Z3179,(R Z6984 u89 89),Z3179,Z3179⟩⟩,⟨⟨(R u107 Z557 107),Z4286,Z7608,(R u107 Z557 107)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5375,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2409 48),(R Z6428 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,(R (R Z7115 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z742,Z4550,(R (R Z7718 u89 89) u116 116),Z742⟩,⟨(R u96 Z1649 96),Z5636,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2774,Z6688,Z2774,Z2774⟩,⟨Z3560,(R (R (R Z7215 u21 21) u74 74) u85 85),Z3560,Z3560⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z4912,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1948,Z5866,Z1948,Z1948⟩,⟨Z2990,(R (R (R Z6823 u21 21) u85 85) u116 116),Z2990,Z2990⟩,⟨Z3794,(R (R (R Z7337 u21 21) u85 85) u116 116),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3854,(R Z7386 u116 116),Z160⟩,⟨Z1167,Z5052,Z1167,Z1167⟩,⟨Z2002,(R Z5976 u82 82),Z2002,Z2002⟩,⟨(R u107 Z3037 107),(R Z6870 u116 116),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4118,(R (R (R Z7516 u82 82) u89 89) u116 116),(R (R Z347 u67 67) u69 69)⟩,⟨Z1376,Z5211,Z1376,Z1376⟩,⟨(R u48 Z2261 48),(R (R Z6212 u74 74) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3234,(R Z7050 u74 74),Z3234,Z3234⟩⟩,⟨⟨Z628,Z4382,(R (R (R Z7649 u21 21) u85 85) u98 98),Z628⟩,⟨(R u96 Z1556 96),Z5459,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2471 48),(R (R Z6474 u21 21) u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3434,Z7143,Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4658,(R Z7837 u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u43 43) u51 51),Z5721,(R (R (R Z1789 u3 3) u43 43) u51 51),(R (R (R Z1789 u3 3) u43 43) u51 51)⟩,⟨(R Z2809 u51 51),(R Z6749 u74 74),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z3635,(R (R Z7243 u74 74) u89 89),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3874,(R (R (R Z7424 u21 21) u85 85) u98 98),(R Z191 u67 67)⟩,⟨(R u32 Z1203 32),Z5071,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),Z6049,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3104 u116 116),(R Z6908 u74 74),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z382,Z4178,(R (R Z7554 u82 82) u116 116),Z382⟩,⟨(R u32 Z1419 32),Z5263,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2316 u41 41),Z6288,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7068 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z663,Z4442,(R (R (R Z7673 u21 21) u85 85) u116 116),Z663⟩,⟨(R u32 Z1582 32),Z5505,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2647,(R Z6538 u98 98),Z2647,Z2647⟩,⟨Z3464,Z7170,Z3464,Z3464⟩⟩,⟨⟨Z941,Z4730,Z941,Z941⟩,⟨(R (R Z1869 u104 104) u116 116),Z5752,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2870,Z6770,Z2870,Z2870⟩,⟨Z3670,(R Z7284 u74 74),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3978,(R (R Z7447 u98 98) u116 116),(R Z270 u2 2)⟩,⟨(R u96 Z1242 96),Z5118,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 (R Z2134 u97 97) 105),Z6118,(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,⟨(R Z3152 u117 117),Z6962,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4238,(R (R Z7577 u21 21) u85 85),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1457 96),Z5312,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2351 48),(R (R Z6360 u82 82) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3331,Z7099,Z3331,Z3331⟩⟩,⟨⟨Z705,Z4509,(R (R (R Z7691 u89 89) u98 98) u116 116),Z705⟩,⟨(R u32 Z1632 32),Z5598,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2744,Z6616,Z2744,Z2744⟩,⟨Z3527,(R (R Z7196 u74 74) u116 116),Z3527,Z3527⟩⟩,⟨⟨Z1002,Z4854,Z1002,Z1002⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5813,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6806 u21 21) u85 85),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3760,(R (R Z7309 u82 82) u89 89),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z300,Z4054,(R Z7497 u82 82),Z300⟩,⟨Z1325,Z5147,Z1325,Z1325⟩,⟨(R u107 (R u105 Z2226 105) 107),Z6162,(R u107 (R u105 Z2226 105) 107),(R u107 (R u105 Z2226 105) 107)⟩,⟨Z3184,(R Z6990 u89 89),Z3184,Z3184⟩⟩,⟨⟨Z568,Z4306,Z7627,Z568⟩,⟨(R (R Z1518 u85 85) u89 89),Z5381,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u112 Z2429 112),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,(R Z7119 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z748,Z4570,(R Z7725 u89 89),Z748⟩,⟨(R u96 Z1653 96),Z5652,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2778,Z6712,Z2778,Z2778⟩,⟨Z3572,(R Z7224 u74 74),Z3572,Z3572⟩⟩,⟨⟨Z1107,Z4927,Z1107,Z1107⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z5870,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨Z2994,(R (R Z6827 u21 21) u85 85),Z2994,Z2994⟩,⟨Z3810,(R (R Z7341 u21 21) u85 85),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3859,(R (R Z7401 u82 82) u98 98),(R (R Z165 u2 2) u3 3)⟩,⟨Z1181,Z5058,Z1181,Z1181⟩,⟨Z2017,(R (R Z5983 u21 21) u85 85),Z2017,Z2017⟩,⟨Z3067,Z6877,Z3067,Z3067⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4130,(R (R Z7526 u82 82) u98 98),(R (R Z352 u67 67) u69 69)⟩,⟨Z1385,Z5230,Z1385,Z1385⟩,⟨(R u112 (R u107 Z2275 107) 112),(R Z6232 u74 74),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,⟨Z3251,Z7055,Z3251,Z3251⟩⟩,⟨⟨Z638,Z4402,(R (R (R Z7654 u21 21) u85 85) u116 116),Z638⟩,⟨(R u96 Z1560 96),Z5472,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2482 112),(R (R Z6482 u21 21) u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3443,Z7149,Z3443,Z3443⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4702,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z5731,Z1818,Z1818⟩,⟨Z2823,(R (R Z6753 u74 74) u89 89),Z2823,Z2823⟩,⟨Z3642,(R (R (R Z7251 u74 74) u98 98) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3878,(R (R Z7429 u21 21) u85 85),(R u1 Z205 1)⟩,⟨(R u32 Z1212 32),Z5083,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3109,Z6919,Z3109,Z3109⟩⟩,⟨⟨(R Z403 u104 104),Z4198,(R Z7558 u82 82),(R Z403 u104 104)⟩,⟨(R u32 Z1426 32),Z5267,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u105 Z2332 105),(R (R Z6302 u21 21) u85 85),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3317,Z7079,Z3317,Z3317⟩⟩,⟨⟨(R Z669 u69 69),Z4458,(R (R (R Z7677 u21 21) u85 85) u116 116),(R Z669 u69 69)⟩,⟨(R u96 Z1602 96),Z5534,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6556 u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3489,(R Z7175 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4758,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1874,Z5767,Z1874,Z1874⟩,⟨(R (R Z2892 u104 104) u116 116),(R Z6783 u98 98),(R (R Z2892 u104 104) u116 116),(R (R Z2892 u104 104) u116 116)⟩,⟨Z3679,Z7294,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z287,Z3994,Z7456,Z287⟩,⟨Z1255,Z5127,Z1255,Z1255⟩,⟨Z2155,(R (R Z6124 u21 21) u85 85),Z2155,Z2155⟩,⟨(R Z3157 u117 117),(R (R Z6973 u21 21) u85 85),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u43 43),Z4254,(R Z7589 u98 98),(R (R (R Z536 u3 3) u9 9) u43 43)⟩,⟨Z1473,Z5345,Z1473,Z1473⟩,⟨(R u48 Z2361 48),(R Z6384 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z7105,Z3339,Z3339⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4518,(R (R Z7699 u89 89) u116 116),(R (R Z723 u74 74) u110 110)⟩,⟨(R u32 Z1640 32),Z5618,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2754,Z6628,Z2754,Z2754⟩,⟨Z3534,(R (R Z7202 u74 74) u82 82),Z3534,Z3534⟩⟩,⟨⟨Z1008,Z4866,Z1008,Z1008⟩,⟨Z1929,Z5833,Z1929,Z1929⟩,⟨Z2973,(R Z6812 u116 116),Z2973,Z2973⟩,⟨Z3764,(R Z7321 u89 89),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z310,Z4070,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z310⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5163,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u107 (R u105 Z2230 105) 107),(R (R Z6178 u74 74) u82 82),(R u107 (R u105 Z2230 105) 107),(R u107 (R u105 Z2230 105) 107)⟩,⟨(R Z3205 u110 110),(R Z7037 u74 74),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z591,Z4322,(R (R (R Z7635 u21 21) u85 85) u89 89),Z591⟩,⟨(R u32 Z1522 32),Z5413,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 (R u107 Z2433 107) 112),(R (R (R Z6454 u21 21) u85 85) u98 98),(R u112 (R u107 Z2433 107) 112),(R u112 (R u107 Z2433 107) 112)⟩,⟨Z3399,(R Z7124 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z765,Z4586,(R Z7746 u98 98),Z765⟩,⟨(R u96 Z1657 96),Z5686,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R Z2782 u117 117),(R (R Z6719 u21 21) u85 85),(R Z2782 u117 117),(R Z2782 u117 117)⟩,⟨Z3594,(R (R (R Z7229 u21 21) u74 74) u85 85),Z3594,Z3594⟩⟩,⟨⟨Z1115,Z4956,Z1115,Z1115⟩,⟨Z1978,Z5883,Z1978,Z1978⟩,⟨Z2998,(R Z6831 u89 89),Z2998,Z2998⟩,⟨Z3823,(R (R Z7347 u89 89) u116 116),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3831,(R Z7353 u98 98),(R u65 Z31 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4984,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1992,Z5951,Z1992,Z1992⟩,⟨(R (R (R Z3023 u43 43) u51 51) u57 57),(R Z6837 u89 89),(R (R (R Z3023 u43 43) u51 51) u57 57),(R (R (R Z3023 u43 43) u51 51) u57 57)⟩⟩,⟨⟨(R Z322 u3 3),Z4086,(R (R (R Z7508 u21 21) u82 82) u85 85),(R Z322 u3 3)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5185,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u107 Z2240 107),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3211,(R (R Z7042 u74 74) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R Z617 u74 74),Z4342,(R (R (R Z7641 u21 21) u85 85) u89 89),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5432,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2456 48),(R (R Z6461 u21 21) u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3422,(R Z7133 u98 98),Z3422,Z3422⟩⟩,⟨⟨Z773,Z4610,(R (R Z7758 u98 98) u116 116),Z773⟩,⟨Z1723,Z5709,Z1723,Z1723⟩,⟨Z2789,(R (R Z6736 u21 21) u85 85),Z2789,Z2789⟩,⟨Z3616,(R (R (R Z7235 u21 21) u74 74) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z184,Z3864,(R Z7408 u82 82),Z184⟩,⟨(R Z1195 u85 85),Z5063,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2023,Z5996,Z2023,Z2023⟩,⟨Z3082,(R Z6895 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z366,Z4147,(R (R Z7533 u82 82) u116 116),Z366⟩,⟨(R Z1408 u89 89),Z5247,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3261,Z7060,Z3261,Z3261⟩⟩,⟨⟨Z648,Z4418,(R (R Z7659 u21 21) u85 85),Z648⟩,⟨(R u32 Z1575 32),Z5480,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2510 113),(R (R Z6494 u89 89) u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3452,(R Z7161 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4714,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1834,Z5745,Z1834,Z1834⟩,⟨(R Z2838 u115 115),(R Z6760 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3654,(R Z7262 u74 74),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z257,Z3883,(R (R Z7434 u89 89) u98 98),Z257⟩,⟨(R u32 Z1221 32),Z5098,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u107 (R u105 Z2110 105) 107),Z6090,(R u107 (R u105 Z2110 105) 107),(R u107 (R u105 Z2110 105) 107)⟩,⟨(R Z3130 u57 57),Z6931,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4211,(R (R Z7569 u21 21) u85 85),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1444 96),Z5293,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u105 Z2338 105),(R Z6326 u116 116),(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3322,(R Z7087 u82 82),Z3322,Z3322⟩⟩,⟨⟨Z678,Z4478,(R (R Z7683 u21 21) u85 85),Z678⟩,⟨(R u96 Z1607 96),Z5543,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u49 Z2693 49),Z6572,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3500,(R Z7186 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4774,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1887,Z5787,Z1887,Z1887⟩,⟨(R u113 (R u105 Z2933 105) 113),(R (R Z6795 u82 82) u89 89),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩,⟨Z3710,Z7299,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z292,Z4014,(R Z7475 u116 116),Z292⟩,⟨Z1307,Z5139,Z1307,Z1307⟩,⟨(R (R (R Z2188 u74 74) u98 98) u110 110),Z6134,(R (R (R Z2188 u74 74) u98 98) u110 110),(R (R (R Z2188 u74 74) u98 98) u110 110)⟩,⟨Z3166,(R (R Z6979 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨(R u107 Z548 107),Z4274,(R Z7599 u116 116),(R u107 Z548 107)⟩,⟨(R Z1490 u21 21),Z5370,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2403 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3372,(R (R (R Z7112 u21 21) u85 85) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z738,Z4542,(R Z7708 u89 89),Z738⟩,⟨(R u96 Z1646 96),Z5633,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2771,(R Z6672 u116 116),Z2771,Z2771⟩,⟨Z3553,(R (R (R Z7209 u74 74) u82 82) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R Z1036 u82 82),Z4904,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨Z1937,Z5852,Z1937,Z1937⟩,⟨Z2985,(R (R (R Z6819 u21 21) u85 85) u98 98),Z2985,Z2985⟩,⟨Z3773,(R (R (R Z7333 u21 21) u85 85) u98 98),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3848,(R Z7364 u116 116),Z141⟩,⟨(R (R Z1146 u82 82) u85 85),Z5012,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1998,(R Z5964 u74 74),Z1998,Z1998⟩,⟨(R u107 Z3031 107),(R Z6850 u116 116),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z335,Z4106,(R (R (R Z7512 u82 82) u89 89) u98 98),Z335⟩,⟨Z1372,Z5197,Z1372,Z1372⟩,⟨(R u48 Z2255 48),(R (R Z6196 u74 74) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3229,(R (R Z7047 u74 74) u116 116),Z3229,Z3229⟩⟩,⟨⟨Z622,Z4370,(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),Z622⟩,⟨(R u96 Z1547 96),Z5450,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2462 48),(R (R (R Z6469 u21 21) u85 85) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3430,Z7140,Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4634,Z7811,(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5715,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨Z2797,Z6743,Z2797,Z2797⟩,⟨Z3620,(R (R Z7239 u74 74) u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3871,Z7419,(R Z188 u67 67)⟩,⟨Z1199,Z5068,Z1199,Z1199⟩,⟨(R Z2027 u104 104),(R Z6034 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3100 u116 116),(R Z6904 u74 74),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z378,Z4162,(R Z7543 u82 82),Z378⟩,⟨Z1413,Z5259,Z1413,Z1413⟩,⟨Z2310,(R Z6254 u98 98),Z2310,Z2310⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7065,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z656,Z4431,(R (R Z7664 u21 21) u85 85),Z656⟩,⟨(R u32 Z1579 32),Z5499,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u116 116),(R Z6528 u89 89),(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R (R Z2574 u82 82) u98 98) u116 116)⟩,⟨Z3460,Z7166,Z3460,Z3460⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4722,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z5749,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2864,Z6766,Z2864,Z2864⟩,⟨Z3663,(R (R Z7279 u74 74) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z267,Z3927,(R Z7439 u89 89),Z267⟩,⟨(R u96 Z1236 96),Z5110,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u107 (R u105 Z2122 105) 107),(R Z6114 u82 82),(R u107 (R u105 Z2122 105) 107),(R u107 (R u105 Z2122 105) 107)⟩,⟨Z3135,(R Z6954 u82 82),Z3135,Z3135⟩⟩,⟨⟨Z478,Z4226,(R (R Z7574 u21 21) u85 85),Z478⟩,⟨(R u96 Z1451 96),Z5306,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2345 u110 110),(R (R (R Z6353 u21 21) u82 82) u85 85),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3326,(R (R Z7095 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨Z694,Z4498,(R (R Z7687 u21 21) u85 85),Z694⟩,⟨(R u32 Z1628 32),Z5583,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2738,(R Z6606 u116 116),Z2738,Z2738⟩,⟨Z3506,(R (R Z7191 u74 74) u89 89),Z3506,Z3506⟩⟩,⟨⟨Z993,Z4809,Z993,Z993⟩,⟨Z1896,Z5807,Z1896,Z1896⟩,⟨Z2959,(R Z6802 u82 82),Z2959,Z2959⟩,⟨Z3756,Z7305,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4038,(R (R (R Z7489 u21 21) u82 82) u85 85),(R Z296 u69 69)⟩,⟨Z1315,Z5144,Z1315,Z1315⟩,⟨(R u107 Z2223 107),Z6158,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3180,(R (R Z6986 u89 89) u116 116),Z3180,Z3180⟩⟩,⟨⟨(R Z559 u67 67),Z4294,(R Z7619 u116 116),(R Z559 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5378,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2410 48),Z6440,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,(R (R Z7116 u21 21) u85 85),Z3385,Z3385⟩⟩,⟨⟨Z743,Z4554,(R (R Z7719 u89 89) u116 116),Z743⟩,⟨(R u96 Z1650 96),Z5637,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2775,Z6692,Z2775,Z2775⟩,⟨Z3561,(R (R Z7216 u74 74) u89 89),Z3561,Z3561⟩⟩,⟨⟨(R Z1040 u116 116),Z4916,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1950,Z5867,Z1950,Z1950⟩,⟨Z2991,(R (R Z6824 u21 21) u85 85),Z2991,Z2991⟩,⟨Z3797,(R (R Z7338 u21 21) u85 85),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3855,Z7397,Z161⟩,⟨(R Z1172 u21 21),Z5053,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2014,Z5980,Z2014,Z2014⟩,⟨(R u107 Z3044 107),(R Z6871 u116 116),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4122,(R (R Z7517 u82 82) u89 89),(R (R Z348 u67 67) u69 69)⟩,⟨Z1378,Z5217,Z1378,Z1378⟩,⟨(R u112 (R u107 Z2269 107) 112),(R Z6216 u74 74),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,⟨Z3235,(R Z7051 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z632,Z4386,(R (R (R Z7650 u21 21) u85 85) u98 98),Z632⟩,⟨(R u96 Z1557 96),Z5460,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2473 112),(R (R Z6476 u21 21) u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3436,Z7144,Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4662,Z7845,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u43 43) u51 51),Z5722,(R (R (R Z1791 u3 3) u43 43) u51 51),(R (R (R Z1791 u3 3) u43 43) u51 51)⟩,⟨(R Z2810 u51 51),(R (R Z6750 u74 74) u82 82),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z3637,(R (R Z7244 u74 74) u89 89),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3875,(R (R Z7425 u21 21) u85 85),(R u1 Z195 1)⟩,⟨(R u32 Z1206 32),Z5072,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),Z6051,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3105,(R (R Z6911 u74 74) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z385,Z4182,(R (R Z7555 u82 82) u116 116),Z385⟩,⟨(R u32 Z1420 32),Z5264,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2318 u41 41),Z6290,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7070 u21 21) u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z665 u69 69),Z4450,(R (R (R Z7674 u21 21) u85 85) u116 116),(R Z665 u69 69)⟩,⟨(R u96 Z1599 96),Z5506,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2648,(R Z6540 u98 98),Z2648,Z2648⟩,⟨Z3465,Z7171,Z3465,Z3465⟩⟩,⟨⟨(R Z958 u51 51),Z4741,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),Z5757,(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R (R Z2887 u104 104) u116 116),(R Z6773 u116 116),(R (R Z2887 u104 104) u116 116),(R (R Z2887 u104 104) u116 116)⟩,⟨Z3672,(R Z7288 u74 74),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3982,(R Z7448 u98 98),(R Z272 u2 2)⟩,⟨(R u96 Z1244 96),Z5120,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,(R (R Z6121 u21 21) u85 85),Z2136,Z2136⟩,⟨(R Z3153 u117 117),Z6969,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z512,Z4242,(R (R Z7582 u89 89) u116 116),Z512⟩,⟨(R u96 Z1458 96),Z5323,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2352 48),(R (R Z6362 u82 82) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3333,(R Z7101 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4510,(R (R Z7692 u89 89) u98 98),(R (R Z719 u74 74) u110 110)⟩,⟨(R u32 Z1633 32),Z5601,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2748,Z6618,Z2748,Z2748⟩,⟨Z3528,(R Z7197 u74 74),Z3528,Z3528⟩⟩,⟨⟨Z1003,Z4861,Z1003,Z1003⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5814,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6807 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z3761,(R (R Z7310 u82 82) u98 98),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z302,Z4058,(R Z7498 u82 82),Z302⟩,⟨Z1327,Z5152,Z1327,Z1327⟩,⟨(R u107 (R u105 Z2227 105) 107),(R Z6172 u74 74),(R u107 (R u105 Z2227 105) 107),(R u107 (R u105 Z2227 105) 107)⟩,⟨Z3189,(R Z6993 u98 98),Z3189,Z3189⟩⟩,⟨⟨Z580,Z4310,Z7629,Z580⟩,⟨Z1519,Z5386,Z1519,Z1519⟩,⟨(R u112 Z2430 112),(R (R (R Z6450 u21 21) u85 85) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,(R Z7120 u89 89),Z3394,Z3394⟩⟩,⟨⟨Z749,Z4574,(R Z7729 u89 89),Z749⟩,⟨(R u96 Z1654 96),Z5658,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2779,(R Z6714 u74 74),Z2779,Z2779⟩,⟨Z3579,(R Z7225 u74 74),Z3579,Z3579⟩⟩,⟨⟨Z1112,Z4932,Z1112,Z1112⟩,⟨(R (R Z1974 u104 104) u110 110),Z5871,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2995,(R (R Z6828 u21 21) u85 85),Z2995,Z2995⟩,⟨Z3813,(R (R Z7342 u21 21) u85 85),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨Z179,Z3860,(R Z7402 u82 82),Z179⟩,⟨Z1184,Z5059,Z1184,Z1184⟩,⟨Z2018,(R (R Z5984 u21 21) u85 85),Z2018,Z2018⟩,⟨Z3075,Z6878,Z3075,Z3075⟩⟩,⟨⟨Z353,Z4134,(R (R Z7527 u82 82) u98 98),Z353⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨(R u112 Z2279 112),(R Z6238 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3252,(R (R Z7056 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R Z643 u9 9),Z4406,(R (R Z7655 u21 21) u85 85),(R Z643 u9 9)⟩,⟨(R u96 Z1561 96),Z5473,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2483 112),(R (R Z6484 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3445,Z7151,Z3445,Z3445⟩⟩,⟨⟨Z830,Z4706,Z830,Z830⟩,⟨Z1821,Z5733,Z1821,Z1821⟩,⟨Z2833,(R (R Z6754 u74 74) u98 98),Z2833,Z2833⟩,⟨Z3644,(R (R Z7253 u74 74) u98 98),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3879,(R (R Z7430 u21 21) u85 85),(R u1 Z207 1)⟩,⟨(R u32 Z1215 32),Z5091,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R Z6062 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3114,(R (R Z6920 u21 21) u85 85),Z3114,Z3114⟩⟩,⟨⟨(R Z404 u104 104),Z4202,(R Z7560 u82 82),(R Z404 u104 104)⟩,⟨(R u32 Z1430 32),Z5272,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u105 Z2333 105),(R (R Z6304 u21 21) u85 85),(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3318,(R Z7082 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z670 u69 69),Z4462,(R (R Z7678 u21 21) u85 85),(R Z670 u69 69)⟩,⟨(R u96 Z1603 96),Z5537,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u49 Z2682 49),(R Z6560 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3493,(R (R (R Z7176 u21 21) u74 74) u85 85),Z3493,Z3493⟩⟩,⟨⟨Z967,Z4761,Z967,Z967⟩,⟨Z1875,Z5771,Z1875,Z1875⟩,⟨(R u113 Z2921 113),Z6784,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3680,(R (R Z7295 u21 21) u85 85),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z288,Z3998,Z7458,Z288⟩,⟨(R Z1275 u9 9),Z5128,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2156,(R Z6126 u89 89),Z2156,Z2156⟩,⟨Z3158,(R (R Z6974 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u43 43),Z4258,(R (R Z7591 u98 98) u116 116),(R (R (R Z538 u3 3) u9 9) u43 43)⟩,⟨Z1476,Z5362,Z1476,Z1476⟩,⟨(R u48 Z2362 48),(R Z6392 u82 82),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,(R (R (R Z7107 u21 21) u85 85) u89 89),Z3341,Z3341⟩⟩,⟨⟨Z724,Z4522,(R Z7701 u89 89),Z724⟩,⟨(R u32 Z1642 32),Z5621,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R Z2755 u50 50),(R Z6656 u116 116),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3536,(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),Z3536,Z3536⟩⟩,⟨⟨Z1014,Z4872,Z1014,Z1014⟩,⟨Z1930,Z5834,Z1930,Z1930⟩,⟨Z2978,Z6814,Z2978,Z2978⟩,⟨Z3765,(R Z7322 u98 98),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z314,Z4074,(R (R (R Z7503 u21 21) u82 82) u85 85),Z314⟩,⟨(R (R Z1355 u82 82) u89 89),Z5167,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u107 (R u105 Z2231 105) 107),(R (R Z6180 u74 74) u82 82),(R u107 (R u105 Z2231 105) 107),(R u107 (R u105 Z2231 105) 107)⟩,⟨Z3206,(R Z7038 u74 74),Z3206,Z3206⟩⟩,⟨⟨(R Z612 u74 74),Z4326,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),(R Z612 u74 74)⟩,⟨(R u32 Z1523 32),Z5414,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 (R u107 Z2434 107) 112),(R (R (R Z6456 u21 21) u85 85) u98 98),(R u112 (R u107 Z2434 107) 112),(R u112 (R u107 Z2434 107) 112)⟩,⟨Z3412,(R Z7125 u89 89),Z3412,Z3412⟩⟩,⟨⟨Z766,Z4594,(R (R Z7754 u98 98) u116 116),Z766⟩,⟨(R u96 Z1658 96),Z5692,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2783 u117 117),(R Z6720 u89 89),(R Z2783 u117 117),(R Z2783 u117 117)⟩,⟨Z3595,(R (R (R Z7230 u21 21) u74 74) u85 85),Z3595,Z3595⟩⟩,⟨⟨(R Z1119 u21 21),Z4957,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1988,(R Z5887 u74 74),Z1988,Z1988⟩,⟨Z2999,(R (R Z6833 u89 89) u116 116),Z2999,Z2999⟩,⟨Z3824,(R Z7348 u89 89),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37425 ok37425)
