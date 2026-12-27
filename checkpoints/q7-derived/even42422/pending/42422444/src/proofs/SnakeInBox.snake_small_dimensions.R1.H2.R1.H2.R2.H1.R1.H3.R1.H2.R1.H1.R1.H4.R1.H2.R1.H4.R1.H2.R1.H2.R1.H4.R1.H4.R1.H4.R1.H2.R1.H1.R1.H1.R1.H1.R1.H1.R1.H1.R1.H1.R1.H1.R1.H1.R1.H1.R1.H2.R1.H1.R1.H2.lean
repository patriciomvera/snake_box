import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s26686 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1135023664799907868) (lf 286731) (lf 286731)) (node (lf 31339772796951) (lf 134149948997646) (lf 31339772796951) (lf 31339772796951)) (node (lf 132507057823949) (lf 1071967769371164708) (lf 132507057823949) (lf 132507057823949)) (lf 3162467)) (node (node (lf 82209907429036952849072140) (lf 9127075848) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 311316) (lf 12685058205) (lf 12685058205)) (node (lf 1144050661371822294) (lf 13288226886) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 1134996725959720976)) (node (node (lf 981871590655615122) (lf 1098953083654012936) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 58829979623499) (lf 82468875321366) (lf 58829979623499) (lf 58829979623499)) (node (lf 1056881) (lf 1126010965704917060) (lf 1056881) (lf 1056881)) (lf 810742501865848876)) (node (node (lf 33538124849165) (lf 76969169698828) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646745) (lf 130852219371546) (lf 1646745) (lf 1646745)) (lf 3391789) (lf 981894680869027912))) (node (node (node (lf 1188989886728962057) (lf 981901278274338856) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3825655861) (lf 891790797048430606) (lf 3825655861) (lf 3825655861)) (node (lf 140203907735727) (lf 557094) (lf 140203907735727) (lf 140203907735727)) (lf 3506545)) (node (node (lf 151736094490645) (lf 311329) (lf 151736094490645) (lf 151736094490645)) (node (lf 12819325111) (lf 16375513108) (lf 12819325111) (lf 12819325111)) (node (lf 68727732002875) (lf 15972810834) (lf 68727732002875) (lf 68727732002875)) (lf 756694358065217564)) (node (node (lf 1302559) (lf 129751499767816) (lf 1302559) (lf 1302559)) (node (lf 59928551661581) (lf 909809593067388950) (lf 59928551661581) (lf 59928551661581)) (node (lf 3547567) (lf 111057654399050) (lf 3547567) (lf 3547567)) (lf 918829992434565166)) (node (node (lf 131404458745999) (lf 135249326424076) (lf 131404458745999) (lf 131404458745999)) (node (lf 16779010202) (lf 1125984577425801242) (lf 16779010202) (lf 16779010202)) (lf 3506491) (lf 136353670258808))) (node (node (node (lf 42333143932939) (lf 7379535397975390371892) (lf 42333143932939) (lf 42333143932939)) (node (lf 12416524441) (lf 9003083042754686468110) (lf 12416524441) (lf 12416524441)) (node (lf 2007157) (lf 129749620391974) (lf 2007157) (lf 2007157)) (lf 3187075)) (node (node (lf 963870386419851410) (lf 9076428662987640897544) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548473) (lf 1098987168514752532) (lf 1548473) (lf 1548473)) (node (lf 1135045111048782010) (lf 108856349327410) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 783715955963707422)) (node (node (lf 270361) (lf 1062924286098554888) (lf 270361) (lf 270361)) (node (lf 5436448841) (lf 891795196571336726) (lf 5436448841) (lf 5436448841)) (lf 3326229) (lf 116561320247348)) (node (node (lf 11879702701) (lf 1125977980355641358) (lf 11879702701) (lf 11879702701)) (node (lf 194620672196642) (lf 13556596772) (lf 194620672196642) (lf 194620672196642)) (lf 3162439) (lf 1135043456478969976))) (node (node (node (lf 918828891648401540) (lf 963886880704348214) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1548349) (lf 10334978068) (lf 1548349) (lf 1548349)) (node (lf 9298276040562678857908) (lf 852018) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 734172510832263184)) (node (node (lf 50029859676187) (lf 675614717875765256) (lf 50029859676187) (lf 50029859676187)) (node (lf 179225227747394) (lf 10066624534) (lf 179225227747394) (lf 179225227747394)) (node (lf 69827243729007) (lf 1107996566926999602) (lf 69827243729007) (lf 69827243729007)) (lf 810740302842593320)) (node (node (lf 31338833174565) (lf 1098955282677137420) (lf 31338833174565) (lf 31338833174565)) (node (lf 65426780905495) (lf 1098962979258662938) (lf 65426780905495) (lf 65426780905495)) (lf 3490079) (lf 1144014371850010678)) (node (node (lf 31339638579237) (lf 1071934784022020110) (lf 31339638579237) (lf 31339638579237)) (node (lf 1621361843598065704) (lf 137447141163044) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3195219) (lf 7896044216647034552344)))) (node (node (node (node (lf 1597573) (lf 7379517371482252951582) (lf 1597573) (lf 1597573)) (node (lf 65424633258023) (lf 909805195020877838) (lf 65424633258023) (lf 65424633258023)) (node (lf 139104127393965) (lf 129749620506660) (lf 139104127393965) (lf 139104127393965)) (lf 3309923)) (node (node (lf 97316511015053) (lf 9529729038) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091037) (lf 6979633172) (lf 16980091037) (lf 16980091037)) (node (lf 2039929) (lf 134153707094086) (lf 2039929) (lf 2039929)) (lf 774708756306296856)) (node (node (lf 15944730714125) (lf 74771354402824) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519691929477186) (lf 10066886678) (lf 12175328519691929477186) (lf 12175328519691929477186)) (node (lf 3219847) (lf 135247849734212) (lf 3219847) (lf 3219847)) (lf 116559776604204)) (node (node (lf 130304007577741) (lf 76971317182476) (lf 130304007577741) (lf 130304007577741)) (node (lf 67626206978131) (lf 84666959151130) (lf 67626206978131) (lf 67626206978131)) (lf 3506479) (lf 1144024267454660680))) (node (node (node (lf 900803498022609028) (lf 954862088592195628) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 3825639465) (lf 909805197034340366) (lf 3825639465) (lf 3825639465)) (node (lf 62129856946281) (lf 852006) (lf 62129856946281) (lf 62129856946281)) (lf 3309941)) (node (node (lf 47830836387863) (lf 13557047370) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 108856349179924) (lf 12819292335) (lf 12819292335)) (node (lf 69827243499579) (lf 15838576744) (lf 69827243499579) (lf 69827243499579)) (lf 819744752848519196)) (node (node (lf 86441664369572614550798350) (lf 137448081276936) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13758972044) (lf 1098960780235522070) (lf 13758972044) (lf 13758972044)) (node (lf 3244301) (lf 129749620686930) (lf 3244301) (lf 3244301)) (lf 963877534318641198)) (node (node (lf 130854635823246) (lf 1107962482066341900) (lf 130854635823246) (lf 130854635823246)) (node (lf 8389369947) (lf 311332) (lf 8389369947) (lf 8389369947)) (lf 3408193) (lf 1080981569252753494))) (node (node (node (lf 42334217707533) (lf 954875283268796468) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 82465922400276) (lf 1531963) (lf 1531963)) (node (lf 204517485223988) (lf 108858631045158) (lf 204517485223988) (lf 204517485223988)) (lf 3391869)) (node (node (lf 84626873552489231146975240) (lf 9126969352) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 565315) (lf 129749620506644) (lf 565315) (lf 565315)) (node (lf 114852675792889672658419772) (lf 129749620391986) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 878304192522305566)) (node (node (lf 319523) (lf 1098953083654569992) (lf 319523) (lf 319523)) (node (lf 7583965201) (lf 1107967979624742934) (lf 7583965201) (lf 7583965201)) (lf 3326231) (lf 1116991674574110772)) (node (node (lf 11879686313) (lf 7305586271203111387150) (lf 11879686313) (lf 11879686313)) (node (lf 1990851) (lf 15972810788) (lf 1990851) (lf 1990851)) (lf 3342663) (lf 954855490180153368))) (node (node (node (lf 25840603766799) (lf 963886880972783674) (lf 25840603766799) (lf 25840603766799)) (node (lf 8389107771) (lf 1062934181702746132) (lf 8389107771) (lf 8389107771)) (node (lf 66528440148023) (lf 16509747250) (lf 66528440148023) (lf 66528440148023)) (lf 810737552788455440)) (node (node (lf 32437673615371) (lf 7305604282303086018568) (lf 32437673615371) (lf 32437673615371)) (node (lf 1646665) (lf 909809593067274262) (lf 1646665) (lf 1646665)) (node (lf 115457138711701987074490430) (lf 134148203888690) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 900812295390167080)) (node (node (lf 57727649128485) (lf 675616915422625804) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430036119) (lf 84665751093274) (lf 14430036119) (lf 14430036119)) (lf 3309861) (lf 963872585778118714)) (node (node (lf 64324987412517) (lf 78070828810254) (lf 64324987412517) (lf 64324987412517)) (node (lf 8255299691) (lf 6979878948) (lf 8255299691) (lf 8255299691)) (lf 3342675) (lf 963886878691082264)))) (node (node (node (node (lf 9463472261) (lf 7527082322370501181480) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855638) (lf 1098956382189010958) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135037413527748780) (lf 137447141425188) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3309929)) (node (node (lf 96766755192972) (lf 270356) (lf 96766755192972) (lf 96766755192972)) (node (lf 4228341791) (lf 409620) (lf 4228341791) (lf 4228341791)) (node (lf 13872528070710125199416) (lf 13556842570) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 837759151089598488)) (node (node (lf 85837127663781805736280084) (lf 1071931485487153160) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12175328519691862294538) (lf 10067181590) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 3285391) (lf 134148204068932) (lf 3285391) (lf 3285391)) (lf 1080958479508570156)) (node (node (lf 129754184654988) (lf 9395798028) (lf 129754184654988) (lf 129754184654988)) (node (lf 67626072694859) (lf 1107970178647736346) (lf 67626072694859) (lf 67626072694859)) (lf 3309875) (lf 1117004868713644108))) (node (node (node (lf 1812045835) (lf 954875282731925548) (lf 1812045835) (lf 1812045835)) (node (lf 8120639513) (lf 1062927584633438222) (lf 8120639513) (lf 8120639513)) (node (lf 132507192107185) (lf 16509747238) (lf 132507192107185) (lf 132507192107185)) (lf 3277175)) (node (node (lf 1252047979033067543) (lf 630578715964833800) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 17114325167) (lf 129749620244500) (lf 17114325167) (lf 17114325167)) (node (lf 140204713140443) (lf 16778215528) (lf 140204713140443) (lf 140204713140443)) (lf 963859940924637212)) (node (node (lf 105014032031887) (lf 1107960283043086344) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624729743) (lf 909809593067536406) (lf 13624729743) (lf 13624729743)) (lf 3408145) (lf 1135002774548742190)) (node (node (lf 3288719377) (lf 78067875872782) (lf 3288719377) (lf 3288719377)) (node (lf 8389369885) (lf 5503238180) (lf 8389369885) (lf 8389369885)) (lf 3522881) (lf 1080983768276009050))) (node (node (node (lf 95118293082253) (lf 1135023666410520628) (lf 95118293082253) (lf 95118293082253)) (node (lf 94905178124558541550665754) (lf 891795194289242132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139104933028021) (lf 135247849734182) (lf 139104933028021) (lf 139104933028021)) (lf 3539325)) (node (node (lf 10330428900450345582600) (lf 74773770174472) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1630403) (lf 134148204068884) (lf 1630403) (lf 1630403)) (node (lf 139105067245805) (lf 108857154650162) (lf 139105067245805) (lf 139105067245805)) (lf 963877533244899358)) (node (node (lf 1315079681179164706) (lf 639588117464072204) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1522266157846519874) (lf 10335059994) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3473689) (lf 900819991971561526)) (node (node (lf 16174686377) (lf 84671925010446) (lf 16174686377) (lf 16174686377)) (node (lf 16443613413) (lf 4563812388) (lf 16443613413) (lf 16443613413)) (lf 3195211) (lf 7379508360984463310872))) (node (node (node (lf 96217938927759) (lf 8855419042361449857082) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094009373) (lf 3355738132) (lf 4094009373) (lf 4094009373)) (node (lf 1684415537855774774) (lf 671812) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 918823943845543952)) (node (node (lf 10404369013426501148682) (lf 9224065665972369047560) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 57729259986953) (lf 1071939182068531222) (lf 57729259986953) (lf 57729259986953)) (node (lf 140204310388927) (lf 135247849914418) (lf 140204310388927) (lf 140204310388927)) (lf 116561320149032)) (node (node (lf 89464347826477860678565896) (lf 9395535884) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1761493) (lf 1125984577425555482) (lf 1761493) (lf 1761493)) (lf 3227943) (lf 1116994973108994106)) (node (node (lf 64324987297813) (lf 9529868302) (lf 64324987297813) (lf 64324987297813)) (node (lf 68726792478797) (lf 135247849619492) (lf 68726792478797) (lf 68726792478797)) (lf 3318163) (lf 954857689471877148)))) (node (node (node (node (lf 40133852274697) (lf 8043618178033072422952) (lf 40133852274697) (lf 40133852274697)) (node (lf 135252682408119) (lf 78070829056014) (lf 135252682408119) (lf 135252682408119)) (node (lf 69826438324271) (lf 1099008059235991588) (lf 69826438324271) (lf 69826438324271)) (lf 3342703)) (node (node (lf 10335994003) (lf 3355738145) (lf 10335994003) (lf 10335994003)) (node (lf 8523341879) (lf 671764) (lf 8523341879) (lf 8523341879)) (node (lf 136905708437688) (lf 135253487173706) (lf 136905708437688) (lf 136905708437688)) (lf 963859940656201752)) (node (node (lf 10537353356) (lf 108860778528776) (lf 10537353356) (lf 10537353356)) (node (lf 59928551710789) (lf 135249997512726) (lf 59928551710789) (lf 59928551710789)) (node (lf 3350935) (lf 9076707920249398837318) (lf 3350935) (lf 3350935)) (lf 810743601377476654)) (node (node (lf 61026049777679) (lf 9396092940) (lf 61026049777679) (lf 61026049777679)) (node (lf 104576584825608357357895706) (lf 84669375217690) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3359035) (lf 119860995842138))) (node (node (node (lf 5033385995) (lf 1144030865128407084) (lf 5033385995) (lf 5033385995)) (node (lf 16711622839) (lf 1071934784022577166) (lf 16711622839) (lf 16711622839)) (node (lf 16175169712) (lf 6979731494) (lf 16175169712) (lf 16175169712)) (lf 3449251)) (node (node (lf 118209782210711) (lf 76974940848136) (lf 118209782210711) (lf 118209782210711)) (node (lf 96718788214909369626001440) (lf 129749620391956) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 140204578660539) (lf 135255903092846) (lf 140204578660539) (lf 140204578660539)) (lf 1134996726765027356)) (node (node (lf 104464276209806) (lf 1107960283043233800) (lf 104464276209806) (lf 104464276209806)) (node (lf 13557612686) (lf 1098960780235669526) (lf 13557612686) (lf 13557612686)) (lf 3522833) (lf 837768497676632116)) (node (node (lf 7583703085) (lf 909805195020632078) (lf 7583703085) (lf 7583703085)) (node (lf 8523604055) (lf 137447141064740) (lf 8523604055) (lf 8523604055)) (lf 3227973) (lf 1144034163059310682))) (node (node (node (lf 112711552835717) (lf 7896044233139708969014) (lf 112711552835717) (lf 112711552835717)) (node (lf 104466222637210) (lf 1071939182068416532) (lf 104466222637210) (lf 104466222637210)) (node (lf 9298276040563618513076) (lf 557106) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3506559)) (node (node (lf 12416393353) (lf 675614713446580232) (lf 12416393353) (lf 12416393353)) (node (lf 178125716103234) (lf 84672461881366) (lf 178125716103234) (lf 178125716103234)) (node (lf 139105000128700) (lf 111056177938482) (lf 139105000128700) (lf 139105000128700)) (lf 1144003926154002462)) (node (node (lf 1324087979945549858) (lf 76968230027276) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 65426781003847) (lf 84667898560538) (lf 65426781003847) (lf 65426781003847)) (lf 3391773) (lf 963877534855512118)) (node (node (lf 1378131176279400482) (lf 78069889269774) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 62129453998121) (lf 6979731492) (lf 62129453998121) (lf 62129453998121)) (lf 3342667) (lf 954863186761662488))) (node (node (node (lf 95668115996815) (lf 963886882180743244) (lf 95668115996815) (lf 95668115996815)) (node (lf 12685107373) (lf 6979616788) (lf 12685107373) (lf 12685107373)) (node (lf 140204444672215) (lf 16375513156) (lf 140204444672215) (lf 140204444672215)) (lf 963877532305375248)) (node (node (lf 120407060603027) (lf 891787497707962376) (lf 120407060603027) (lf 120407060603027)) (node (lf 12101532530700077023240) (lf 82466727837718) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 140204243271870) (lf 1108019656671526962) (lf 140204243271870) (lf 140204243271870)) (lf 1116985077504344104)) (node (node (lf 12349415560) (lf 1062926485121433612) (lf 12349415560) (lf 12349415560)) (node (lf 1745097) (lf 111061009776666) (lf 1745097) (lf 1745097)) (lf 3424553) (lf 918844288233209928)) (node (node (lf 16376070325) (lf 9530130446) (lf 16376070325) (lf 16376070325)) (node (lf 68727060930605) (lf 1098987168514752548) (lf 68727060930605) (lf 68727060930605)) (lf 3473761) (lf 954863187030097948))))) (node (node (node (node (node (lf 141841429446666) (lf 1144030864054665244) (lf 141841429446666) (lf 141841429446666)) (node (lf 34638307680295) (lf 135249460641806) (lf 34638307680295) (lf 34638307680295)) (node (lf 139104396091597) (lf 1098989367538040868) (lf 139104396091597) (lf 139104396091597)) (lf 3195235)) (node (node (lf 82209907429036952849072136) (lf 9127862280) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091061) (lf 3355754516) (lf 16980091061) (lf 16980091061)) (node (lf 1144050661371822262) (lf 13288407110) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 734172511369134104)) (node (node (lf 981886983818403986) (lf 1107960283042971656) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 50032947060747) (lf 82470351716374) (lf 50032947060747) (lf 50032947060747)) (node (lf 3162371) (lf 6979993668) (lf 3162371) (lf 3162371)) (lf 819749701120606252)) (node (node (lf 59927477723173) (lf 76970377658380) (lf 59927477723173) (lf 59927477723173)) (node (lf 2039961) (lf 134150754304026) (lf 2039961) (lf 2039961)) (lf 3457325) (lf 1080973872671359048))) (node (node (node (lf 92919001391241) (lf 1144030864859971624) (lf 92919001391241) (lf 92919001391241)) (node (lf 3825655849) (lf 8781541969884674048014) (lf 3825655849) (lf 3825655849)) (node (lf 16175194287) (lf 13288128550) (lf 16175194287) (lf 16175194287)) (lf 3539313)) (node (node (lf 151736094523413) (lf 1056806) (lf 151736094523413) (lf 151736094523413)) (node (lf 12819325103) (lf 16509747220) (lf 12819325103) (lf 12819325103)) (node (lf 68727731871803) (lf 16375513170) (lf 68727731871803) (lf 68727731871803)) (lf 878294296783290396)) (node (node (lf 17044242358287) (lf 130851011411976) (lf 17044242358287) (lf 17044242358287)) (node (lf 100344827939109294114947084) (lf 82468875419670) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 3178761) (lf 1071967769371230282) (lf 3178761) (lf 3178761)) (lf 116559910821934)) (node (node (lf 104465417232526) (lf 137448349712396) (lf 104465417232526) (lf 104465417232526)) (node (lf 137453651968154) (lf 891797395594592282) (lf 137453651968154) (lf 137453651968154)) (lf 3522875) (lf 138552693514364))) (node (node (node (lf 42334217674763) (lf 7896044232040197341236) (lf 42334217674763) (lf 42334217674763)) (node (lf 16711622825) (lf 9076897040647423164430) (lf 16711622825) (lf 16711622825)) (node (lf 68727597867061) (lf 134148203773990) (lf 68727597867061) (lf 68727597867061)) (lf 3219847)) (node (node (lf 1253401) (lf 78074452492296) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 1107994367903711252) (lf 1548465) (lf 1548465)) (node (lf 1144052310303523002) (lf 111055641018418) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 810737553727979550)) (node (node (lf 270353) (lf 1071931485487513608) (lf 270353) (lf 270353)) (node (lf 5436448785) (lf 9076689879462610255894) (lf 5436448785) (lf 5436448785)) (lf 3211543) (lf 963869287243235380)) (node (node (lf 11879702697) (lf 675618011981463566) (lf 11879702697) (lf 11879702697)) (node (lf 1990885) (lf 671780) (lf 1990885) (lf 1990885)) (lf 3211591) (lf 1144050655733727352))) (node (node (node (lf 918828892453707908) (lf 1144030865799495734) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 4094124085) (lf 84665750994964) (lf 4094124085) (lf 4094124085)) (node (lf 2023543) (lf 15838576690) (lf 2023543) (lf 2023543)) (lf 756694357259911184)) (node (node (lf 32437539397643) (lf 9002686722688942260232) (lf 32437539397643) (lf 32437539397643)) (node (lf 1468220762355195970) (lf 82466727821334) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 115457138711704186634747966) (lf 6979993650) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 878300894658461736)) (node (node (lf 22542605918217) (lf 1107962482066096140) (lf 22542605918217) (lf 22542605918217)) (node (lf 12618104422856248672278) (lf 1107970178647621658) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178789) (lf 900822190994817082)) (node (node (lf 33538661834789) (lf 9529769998) (lf 33538661834789) (lf 33538661834789)) (node (lf 7449976939) (lf 108856349327396) (lf 7449976939) (lf 7449976939)) (lf 3227987) (lf 9371783742546483036184)))) (node (node (node (node (lf 1335443) (lf 7896107270340352737310) (lf 1335443) (lf 1335443)) (node (lf 65424633258007) (lf 78070828908558) (lf 65424633258007) (lf 65424633258007)) (node (lf 1135039063399366860) (lf 130849266352164) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3342691)) (node (node (lf 97316511015049) (lf 9530515470) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564735) (lf 130849265991700) (lf 1564735) (lf 1564735)) (node (lf 66528440393833) (lf 135253218738246) (lf 66528440393833) (lf 66528440393833)) (lf 783715955561054232)) (node (node (lf 33537051025429) (lf 891787497707978760) (lf 33537051025429) (lf 33537051025429)) (node (lf 12175256454401242972170) (lf 108861718052886) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 3227907) (lf 137447141425220) (lf 3227907) (lf 3227907)) (lf 116561320181804)) (node (node (lf 130304812884109) (lf 1062926485121449996) (lf 130304812884109) (lf 130304812884109)) (node (lf 51133398212635) (lf 891797393312727066) (lf 51133398212635) (lf 51133398212635)) (lf 3162419) (lf 116561924087884))) (node (node (node (lf 900812294115631236) (lf 954863188103839788) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825639449) (lf 8707773007988211138574) (lf 3825639449) (lf 3825639449)) (node (lf 111225898279995991998988336) (lf 15838576678) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3342709)) (node (node (lf 47832447000599) (lf 671777) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 111055640870932) (lf 12819292319) (lf 12819292319)) (node (lf 67627146502203) (lf 15972810856) (lf 67627146502203) (lf 67627146502203)) (lf 900809546141335580)) (node (node (lf 86441664369572614550765582) (lf 891787497708077064) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 129756131049612) (lf 1107967979624480790) (lf 129756131049612) (lf 129756131049612)) (node (lf 3211535) (lf 130849266532434) (lf 3211535) (lf 3211535)) (lf 981880387217866798)) (node (node (lf 1450033) (lf 1125976880844259340) (lf 1450033) (lf 1450033)) (node (lf 6241869853) (lf 3355754532) (lf 6241869853) (lf 6241869853)) (lf 3440961) (lf 1117010366271782998))) (node (node (node (lf 42334217805837) (lf 7896125296833490157620) (lf 42334217805837) (lf 42334217805837)) (node (lf 67624059232307) (lf 10066509844) (lf 67624059232307) (lf 67624059232307)) (node (lf 139104933028083) (lf 1107994367903711270) (lf 139104933028083) (lf 139104933028083)) (lf 3416479)) (node (node (lf 10330320810210796666888) (lf 74770146295816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 581699) (lf 134148203888660) (lf 581699) (lf 581699)) (node (lf 114852675792889672658288700) (lf 134148203774002) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 900809546275553310)) (node (node (lf 417827) (lf 1107960283043528712) (lf 417827) (lf 417827)) (node (lf 1522266157846519874) (lf 1107967979624923158) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3375385) (lf 1135006073083625524)) (node (node (lf 11879686289) (lf 7453160223793056235534) (lf 11879686289) (lf 11879686289)) (node (lf 1990819) (lf 16375513124) (lf 1990819) (lf 1990819)) (lf 3457353) (lf 9371702677753190219800))) (node (node (node (lf 25840603750411) (lf 981901279482298426) (lf 25840603750411) (lf 25840603750411)) (node (lf 4094074925) (lf 1071941381091704852) (lf 4094074925) (lf 4094074925)) (node (lf 69826975031351) (lf 16778215474) (lf 69826975031351) (lf 69826975031351)) (lf 819744752043212816)) (node (node (lf 50029859659787) (lf 7453178234893030866952) (lf 50029859659787) (lf 50029859659787)) (node (lf 44535120453701) (lf 82468875304982) (lf 44535120453701) (lf 44535120453701)) (node (lf 140204578889967) (lf 135247849734194) (lf 140204578889967) (lf 140204578889967)) (lf 900827139132686376)) (node (node (lf 57728185999397) (lf 9076473701182937939980) (lf 57728185999397) (lf 57728185999397)) (node (lf 16577650839) (lf 909811792090546202) (lf 16577650839) (lf 16577650839)) (lf 3326245) (lf 981886984287633466)) (node (node (lf 64324987412501) (lf 78072305205262) (lf 64324987412501) (lf 64324987412501)) (node (lf 7449960523) (lf 129749620391972) (lf 7449960523) (lf 7449960523)) (lf 3359063) (lf 1144030863786229784)))) (node (node (node (node (lf 9396355205) (lf 954862088323760168) (lf 9396355205) (lf 9396355205)) (node (lf 135802102669463) (lf 1107963581577969678) (lf 135802102669463) (lf 135802102669463)) (node (lf 1957999) (lf 129749620686884) (lf 1957999) (lf 1957999)) (lf 3342697)) (node (node (lf 96766755192968) (lf 1056788) (lf 96766755192968) (lf 96766755192968)) (node (lf 8523341883) (lf 557076) (lf 8523341883) (lf 8523341883)) (node (lf 16712130805) (lf 129755928952906) (lf 16712130805) (lf 16712130805)) (lf 878304192119652376)) (node (node (lf 85837127663781805736280076) (lf 1107960283042988040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14698520779) (lf 129752439291926) (lf 14698520779) (lf 14698520779)) (node (lf 3293443) (lf 137447141605444) (lf 3293443) (lf 3293443)) (lf 1116987276527599660)) (node (node (lf 129754989961356) (lf 108861046964236) (lf 129754989961356) (lf 129754989961356)) (node (lf 50033349713947) (lf 891797393312874522) (lf 50033349713947) (lf 50033349713947)) (lf 3326259) (lf 1135019267223158860))) (node (node (node (lf 5033271307) (lf 963886880033259564) (lf 5033271307) (lf 5033271307)) (node (lf 12416639157) (lf 1071934784022396942) (lf 12416639157) (lf 12416639157)) (node (lf 16175186156) (lf 16778215462) (lf 16175186156) (lf 16175186156)) (lf 3309943)) (node (node (lf 1252047979033116695) (lf 5534653800828964536328) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325151) (lf 134148203626516) (lf 17114325151) (lf 17114325151)) (node (lf 140204713140411) (lf 130857722298476) (lf 140204713140411) (lf 140204713140411)) (lf 981874339434151964)) (node (node (lf 105014031999119) (lf 74772294172680) (lf 105014031999119) (lf 105014031999119)) (node (lf 16040681615) (lf 82470351962134) (lf 16040681615) (lf 16040681615)) (lf 3440913) (lf 1144009973803499566)) (node (node (lf 7583703087) (lf 9529622542) (lf 7583703087) (lf 7583703087)) (node (lf 6376087639) (lf 130849265991716) (lf 6376087639) (lf 6376087639)) (lf 3547567) (lf 1080983770423492698))) (node (node (node (lf 112710479126669) (lf 1144030865665278004) (lf 112710479126669) (lf 112710479126669)) (node (lf 11585104751533025091610) (lf 82468875190292) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 136905641074869) (lf 137447141425190) (lf 136905641074869) (lf 136905641074869)) (lf 3359103)) (node (node (lf 101715094462601) (lf 1098953083653881864) (lf 101715094462601) (lf 101715094462601)) (node (lf 1663171) (lf 1099008059235991572) (lf 1663171) (lf 1663171)) (node (lf 139105067245757) (lf 108858631045170) (lf 139105067245757) (lf 139105067245757)) (lf 981874339568369694)) (node (node (lf 1315079681447600162) (lf 9002650696090946486284) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1999061) (lf 84665751076890) (lf 1999061) (lf 1999061)) (lf 3490073) (lf 918834390481076278)) (node (node (lf 16174686353) (lf 693632412504244238) (lf 16174686353) (lf 16174686353)) (node (lf 16376496357) (lf 108856349179940) (lf 16376496357) (lf 16376496357)) (lf 3244363) (lf 954862087250018328))) (node (node (node (lf 10671497359) (lf 8855355999663247949896) (lf 10671497359) (lf 10671497359)) (node (lf 8389107757) (lf 4563697684) (lf 8389107757) (lf 8389107757)) (node (lf 140204444672243) (lf 852036) (lf 140204444672243) (lf 140204444672243)) (lf 116559172468752)) (node (node (lf 87421711769747) (lf 9127100424) (lf 87421711769747) (lf 87421711769747)) (node (lf 57729796874309) (lf 1098960780235407382) (lf 57729796874309) (lf 57729796874309)) (node (lf 140204511772910) (lf 1099008059235991602) (lf 140204511772910) (lf 140204511772910)) (lf 963862690173468712)) (node (node (lf 101166882300040) (lf 76969169682444) (lf 101166882300040) (lf 101166882300040)) (node (lf 1761481) (lf 10335174682) (lf 1761481) (lf 1761481)) (lf 3260711) (lf 1135009371618508858)) (node (node (lf 93089501971846011145191444) (lf 9530015758) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 68726792478765) (lf 137447141310500) (lf 68726792478765) (lf 68726792478765)) (lf 3375457) (lf 6862999529118679597084)))) (node (node (node (node (lf 40134926016521) (lf 954873083440201768) (lf 40134926016521) (lf 40134926016521)) (node (lf 135252279746710) (lf 1098956382189158414) (lf 135252279746710) (lf 135252279746710)) (node (lf 1648379043718709294) (lf 1099009158747635748) (lf 1648379043718709294) (lf 1648379043718709294)) (lf 3375473)) (node (node (lf 29139004497941) (lf 8657453092) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243487) (lf 851988) (lf 4228243487) (lf 4228243487)) (node (lf 2056315) (lf 137452510462026) (lf 2056315) (lf 2056315)) (lf 1080953530968047640)) (node (node (lf 12617752730) (lf 111059801817096) (lf 12617752730) (lf 12617752730)) (node (lf 42336231399437) (lf 137449020801046) (lf 42336231399437) (lf 42336231399437)) (node (lf 3449251) (lf 108858631143494) (lf 3449251) (lf 3449251)) (lf 819750800632234030)) (node (node (lf 11142328850567662002190) (lf 129751768203276) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 138003407790235) (lf 1062934181703090202) (lf 138003407790235) (lf 138003407790235)) (lf 3391803) (lf 119860996104282))) (node (node (node (lf 9814001127880497659915) (lf 6863008549512073887796) (lf 9814001127880497659915) (lf 9814001127880497659915)) (node (lf 12416622761) (lf 1098956382189453326) (lf 12416622761) (lf 12416622761)) (node (lf 16577896691) (lf 134148203626534) (lf 16577896691) (lf 16577896691)) (lf 3473785)) (node (node (lf 819742003801809042) (lf 630578717978099720) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564861) (lf 135247849619476) (lf 1564861) (lf 1564861)) (node (lf 1144052860663513306) (lf 137454926381166) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 1144003926019784732)) (node (node (lf 104464276177038) (lf 891787499989942280) (lf 104464276177038) (lf 104464276177038)) (node (lf 15973564558) (lf 1107967979624628246) (lf 15973564558) (lf 15973564558)) (lf 3178773) (lf 900818892459933748)) (node (node (lf 3288670225) (lf 78070828662798) (lf 3288670225) (lf 3288670225)) (node (lf 6376054815) (lf 409636) (lf 6376054815) (lf 6376054815)) (lf 3260741) (lf 1117024659922944112))) (node (node (node (lf 112711552966797) (lf 954873084379725878) (lf 112711552966797) (lf 112711552966797)) (node (lf 137451705696443) (lf 1098960780235292692) (lf 137451705696443) (lf 137451705696443)) (node (lf 9298276040563618382004) (lf 13288128562) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3539327)) (node (node (lf 101165338640520) (lf 82472499068936) (lf 101165338640520) (lf 101165338640520)) (node (lf 178125984538690) (lf 693636809342795798) (lf 178125984538690) (lf 178125984538690)) (node (lf 139105000063164) (lf 111057654333490) (lf 139105000063164) (lf 139105000063164)) (lf 774711505823563816)) (node (node (lf 1324087980348203042) (lf 9395404812) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 47834326425623) (lf 84669374955546) (lf 47834326425623) (lf 47834326425623)) (lf 3490077) (lf 981884785264377910)) (node (node (lf 1378133375302656034) (lf 909805195020763150) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 66527500509225) (lf 129749620244516) (lf 66527500509225) (lf 66527500509225)) (lf 3391821) (lf 7896026202248525037592))) (node (node (node (lf 1187857) (lf 1135023668021133388) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 129749620129812) (lf 12685107357) (lf 12685107357)) (node (lf 140204444672183) (lf 16509747268) (lf 140204444672183) (lf 140204444672183)) (lf 981874338628845584)) (node (node (lf 120409073885339) (lf 74772293910536) (lf 120409073885339) (lf 120409073885339)) (node (lf 13490512009) (lf 82467935797270) (lf 13490512009) (lf 13490512009)) (node (lf 1056895) (lf 1126035154961088562) (lf 1056895) (lf 1056895)) (lf 1134999476013858856)) (node (node (lf 101166882300040) (lf 1098955282677268492) (lf 101166882300040) (lf 101166882300040)) (node (lf 2040021) (lf 10335436826) (lf 2040021) (lf 2040021)) (lf 3457321) (lf 116561655652424)) (node (node (lf 16376103093) (lf 9530310670) (lf 16376103093) (lf 16376103093)) (node (lf 62129722466349) (lf 1107994367903711268) (lf 62129722466349) (lf 62129722466349)) (lf 3490145) (lf 954865386053386268))))) (node (node (node (node (node (lf 1204357) (lf 6862999530218191224862) (lf 1204357) (lf 1204357)) (node (lf 34638307680279) (lf 137448483930126) (lf 34638307680279) (lf 34638307680279)) (node (lf 139104396091565) (lf 1126010965704917028) (lf 139104396091565) (lf 139104396091565)) (lf 3228003)) (node (node (lf 82209907429036952849055752) (lf 76968364351500) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12684992669) (lf 4563714068) (lf 12684992669) (lf 12684992669)) (node (lf 1117028513516011702) (lf 129755660517446) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 734173610880778264)) (node (node (lf 981886983952621714) (lf 9127116808) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 58829040082955) (lf 1107967979624382486) (lf 58829040082955) (lf 58829040082955)) (node (lf 3187075) (lf 129749620506692) (lf 3187075) (lf 3187075)) (lf 900814494413422636)) (node (node (lf 59926403915789) (lf 891789696731234316) (lf 59926403915789) (lf 59926403915789)) (node (lf 1117010369560772760) (lf 135250265948186) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 3359023) (lf 1117002669690388552))) (node (node (node (lf 110512261177481) (lf 9372062974519473537064) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655833) (lf 9076689875064563744782) (lf 3825655833) (lf 3825655833)) (node (lf 17114718383) (lf 13556596774) (lf 17114718383) (lf 17114718383)) (lf 3178869)) (node (node (lf 1237015) (lf 557089) (lf 1237015) (lf 1237015)) (node (lf 12819325087) (lf 16778215444) (lf 12819325087) (lf 12819325087)) (node (lf 69827243630683) (lf 16509747282) (lf 69827243630683) (lf 69827243630683)) (lf 774708756574732316)) (node (node (lf 86440483642843358226989070) (lf 134149546344456) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 130305886871693) (lf 82470351814678) (lf 130305886871693) (lf 130305886871693)) (node (lf 3211529) (lf 1107996566927065162) (lf 3211529) (lf 3211529)) (lf 116561320198190)) (node (node (lf 130854635831471) (lf 76971317280780) (lf 130854635831471) (lf 130854635831471)) (node (lf 137453651968154) (lf 9076707896060143026202) (lf 137453651968154) (lf 137453651968154)) (lf 3350935) (lf 139652205142142))) (node (node (node (lf 24740957921293) (lf 8043618184630142189620) (lf 24740957921293) (lf 24740957921293)) (node (lf 16711622809) (lf 693636807732150292) (lf 16711622809) (lf 16711622809)) (node (lf 204517485248629) (lf 135247849619494) (lf 204517485248629) (lf 204517485248629)) (lf 3244411)) (node (node (lf 13745439023113) (lf 74769206771720) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515697) (lf 111056177938452) (lf 1515697) (lf 1515697)) (node (lf 2072701) (lf 5503483954) (lf 2072701) (lf 2072701)) (lf 819744752982736926)) (node (node (lf 1335331) (lf 1062924286098735112) (lf 1335331) (lf 1335331)) (node (lf 7583965257) (lf 9224263832052555104278) (lf 7583965257) (lf 7583965257)) (lf 3277079) (lf 981883685752750132)) (node (node (lf 11879702673) (lf 82472901722126) (lf 11879702673) (lf 11879702673)) (node (lf 1876163) (lf 852004) (lf 1876163) (lf 1876163)) (lf 3260743) (lf 954848893110288408))) (node (node (node (lf 1171471) (lf 8043744286519220420662) (lf 1171471) (lf 1171471)) (node (lf 4094124077) (lf 84666958954516) (lf 4094124077) (lf 4094124077)) (node (lf 69827109511255) (lf 15972810802) (lf 69827109511255) (lf 69827109511255)) (lf 774708755769425936)) (node (node (lf 50029725442059) (lf 9076473698983914684424) (lf 50029725442059) (lf 50029725442059)) (node (lf 179226167271490) (lf 82467935780886) (lf 179226167271490) (lf 179226167271490)) (node (lf 115457138711704186634616894) (lf 129749620506674) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 819747502097350696)) (node (node (lf 57727112241189) (lf 82472767504396) (lf 57727112241189) (lf 57727112241189)) (node (lf 12618104422856248573974) (lf 1125984577425539098) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3195173) (lf 918836589504331834)) (node (node (lf 33538661834773) (lf 78068681326606) (lf 33538661834773) (lf 33538661834773)) (node (lf 8255283307) (lf 111055641018404) (lf 8255283307) (lf 8255283307)) (lf 3277139) (lf 954873082366459928)))) (node (node (node (node (lf 1597587) (lf 7527055300772736909352) (lf 1597587) (lf 1597587)) (node (lf 65425170161703) (lf 78072305303566) (lf 65425170161703) (lf 65425170161703)) (node (lf 1135039063399366828) (lf 134148203888676) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3178857)) (node (node (lf 97316510998665) (lf 1062927584633036814) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341815) (lf 134148203528212) (lf 4228341815) (lf 4228341815)) (node (lf 13872528070710259515448) (lf 137452242026566) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 810737553325326360)) (node (node (lf 85835946946058649289785356) (lf 74772293926920) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175328511995280900106) (lf 111060741341206) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 3252619) (lf 129749620686916) (lf 3252619) (lf 3252619)) (lf 963864889196724268)) (node (node (lf 103365905588364) (lf 1107962482066243596) (lf 103365905588364) (lf 103365905588364)) (node (lf 52232909905995) (lf 84669375070234) (lf 52232909905995) (lf 52232909905995)) (lf 3195187) (lf 981896879892283468))) (node (node (node (lf 900812294652502148) (lf 7527172396562072010796) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825541145) (lf 9076707889463073259534) (lf 3825541145) (lf 3825541145)) (node (lf 111225898279995991730552880) (lf 15972810790) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3211639)) (node (node (lf 47832447049751) (lf 135247849472033) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325175) (lf 5503336468) (lf 17114325175) (lf 17114325175)) (node (lf 13946306040904549089338) (lf 16375513192) (lf 13946306040904549089338) (lf 13946306040904549089338)) (lf 918823944650850332)) (node (node (lf 87421577519247) (lf 74773770420232) (lf 87421577519247) (lf 87421577519247)) (node (lf 15839371404) (lf 1125982378402398230) (lf 15839371404) (lf 15839371404)) (node (lf 3244303) (lf 134148204068946) (lf 3244303) (lf 3244303)) (lf 1080959579020197934)) (node (node (lf 3288719405) (lf 7453376395475658784780) (lf 3288719405) (lf 3288719405)) (node (lf 8389369933) (lf 4563714084) (lf 8389369933) (lf 8389369933)) (lf 3473729) (lf 1135024764781297750))) (node (node (node (lf 9887797121271134789642) (lf 963886880570130484) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 34638576115739) (lf 82466727706644) (lf 34638576115739) (lf 34638576115739)) (node (lf 139104933028069) (lf 111056177938470) (lf 139104933028069) (lf 139104933028069)) (lf 3473789)) (node (node (lf 10330428900450345598996) (lf 74771354255368) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 614467) (lf 129749620686868) (lf 614467) (lf 614467)) (node (lf 114852675792889672121417788) (lf 137447141310514) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 116559172583454)) (node (node (lf 29140078370853) (lf 1125974681821446152) (lf 29140078370853) (lf 29140078370853)) (node (lf 185823237136450) (lf 9076897045045469675542) (lf 185823237136450) (lf 185823237136450)) (lf 3408153) (lf 1144013272338382900)) (node (node (lf 16174686381) (lf 9076473702282449567758) (lf 16174686381) (lf 16174686381)) (node (lf 1597603) (lf 16509747236) (lf 1597603) (lf 1597603)) (lf 3539273) (lf 954857689203441688))) (node (node (node (lf 1215997189231337482) (lf 1144030866067931194) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 4094074909) (lf 2550431764) (lf 4094074909) (lf 4094074909)) (node (lf 1684415537923154006) (lf 13288128580) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 837759150552727568)) (node (node (lf 50031738740763) (lf 693629116385280008) (lf 50031738740763) (lf 50031738740763)) (node (lf 57729259987013) (lf 82470351699990) (lf 57729259987013) (lf 57729259987013)) (node (lf 140204578889919) (lf 137447141425202) (lf 140204578889919) (lf 140204578889919)) (lf 918826693899681832)) (node (node (lf 57727112224777) (lf 84671790792716) (lf 57727112224777) (lf 57727112224777)) (node (lf 135804116066455) (lf 84667898576922) (lf 135804116066455) (lf 135804116066455)) (lf 3162407) (lf 981891933633462330)) (node (node (lf 64325255864357) (lf 1098956382188912654) (lf 64325255864357) (lf 64325255864357)) (node (lf 8255266891) (lf 130849266237476) (lf 8255266891) (lf 8255266891)) (lf 3490135) (lf 6641539521041959993372)))) (node (node (node (node (lf 1122313) (lf 8043591156435308150824) (lf 1122313) (lf 1122313)) (node (lf 135802505322647) (lf 891790796243107854) (lf 135802505322647) (lf 135802505322647)) (node (lf 62129856929839) (lf 130849266532388) (lf 62129856929839) (lf 62129856929839)) (lf 3244399)) (node (node (lf 96766755176584) (lf 10067386390) (lf 96766755176584) (lf 96766755176584)) (node (lf 4228309039) (lf 13288128532) (lf 4228309039) (lf 4228309039)) (node (lf 16712130745) (lf 130855440597066) (lf 16712130745) (lf 16712130745)) (lf 900809545872900120)) (node (node (lf 85837127663781805736230924) (lf 9127215112) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119860459299010) (lf 130851950936086) (lf 119860459299010) (lf 119860459299010)) (node (lf 3318163) (lf 1126035154961088580) (lf 3318163) (lf 3318163)) (lf 1135001675037114412)) (node (node (lf 1433647) (lf 111060070252556) (lf 1433647) (lf 1433647)) (node (lf 67626072694811) (lf 909811792090791962) (lf 67626072694811) (lf 67626072694811)) (lf 3391797) (lf 117661972586582))) (node (node (node (lf 1812062219) (lf 981901278542774316) (lf 1812062219) (lf 1812062219)) (node (lf 12416639145) (lf 1098956382189273102) (lf 12416639145) (lf 12416639145)) (node (lf 132507124990128) (lf 111055640870950) (lf 132507124990128) (lf 132507124990128)) (lf 3408249)) (node (node (lf 87421443301523) (lf 630578717038575624) (lf 87421443301523) (lf 87421443301523)) (node (lf 9371806279240076607646) (lf 135247849472020) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 139105067229403) (lf 137454792163436) (lf 139105067229403) (lf 139105067229403)) (lf 1080953531236483100)) (node (node (lf 87421510402190) (lf 74773770567688) (lf 87421510402190) (lf 87421510402190)) (node (lf 16040648847) (lf 1062931982679834646) (lf 16040648847) (lf 16040648847)) (lf 3457297) (lf 819754099167117364)) (node (node (lf 3288703017) (lf 78068681179150) (lf 3288703017) (lf 3288703017)) (node (lf 8523604059) (lf 134148203528228) (lf 8523604059) (lf 8523604059)) (lf 3178821) (lf 1117012565295038554))) (node (node (node (lf 112711552868493) (lf 8043744285419708792884) (lf 112711552868493) (lf 112711552868493)) (node (lf 138001394393243) (lf 82470351585300) (lf 138001394393243) (lf 138001394393243)) (node (lf 139104664330421) (lf 130849266532390) (lf 139104664330421) (lf 139104664330421)) (lf 3383707)) (node (node (lf 10268893321) (lf 1107960283042840584) (lf 10268893321) (lf 10268893321)) (node (lf 1459208065542299714) (lf 1126030756914511892) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 139105067180221) (lf 1098987168514752562) (lf 139105067180221) (lf 139105067180221)) (lf 1080953531370700830)) (node (node (lf 30239724216359) (lf 675616911396077580) (lf 30239724216359) (lf 30239724216359)) (node (lf 1761367) (lf 84666959036442) (lf 1761367) (lf 1761367)) (lf 3522841) (lf 116560447692854)) (node (node (lf 8855234388183685070992) (lf 9529753614) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66528037642313) (lf 111055640870948) (lf 66528037642313) (lf 66528037642313)) (lf 3260747) (lf 7896017195049270280216))) (node (node (node (lf 11745239183) (lf 9298077857433082495048) (lf 11745239183) (lf 11745239183)) (node (lf 8389107741) (lf 108856349065236) (lf 8389107741) (lf 8389107741)) (node (lf 136905775538391) (lf 15838576708) (lf 136905775538391) (lf 136905775538391)) (lf 116561319952400)) (node (node (lf 102815008792731) (lf 74770146426888) (lf 102815008792731) (lf 102815008792731)) (node (lf 44535120437257) (lf 1107967979624366102) (lf 44535120437257) (lf 44535120437257)) (node (lf 140204511772862) (lf 1099009158747635762) (lf 140204511772862) (lf 140204511772862)) (lf 981877088682983464)) (node (node (lf 12349472937) (lf 76970377641996) (lf 12349472937) (lf 12349472937)) (node (lf 2040023) (lf 10335322138) (lf 2040023) (lf 2040023)) (lf 3309863) (lf 1144016570873266234)) (node (node (lf 12617973941) (lf 108861181181966) (lf 12617973941) (lf 12617973941)) (node (lf 59930564993069) (lf 108857154650148) (lf 59930564993069) (lf 59930564993069)) (lf 3408225) (lf 954862087518453788)))) (node (node (node (node (lf 40134926082057) (lf 954875282463490088) (lf 40134926082057) (lf 40134926082057)) (node (lf 135252682399894) (lf 1107963581578117134) (lf 135252682399894) (lf 135252682399894)) (node (lf 1648386740300103726) (lf 1126034055449444388) (lf 1648386740300103726) (lf 1648386740300103726)) (lf 3457393)) (node (node (lf 1243022086335823893) (lf 4563697697) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8523341871) (lf 15838576660) (lf 8523341871) (lf 8523341871)) (node (lf 69827377979451) (lf 852050) (lf 69827377979451) (lf 69827377979451)) (lf 1116982327987077144)) (node (node (lf 103364630364300) (lf 9127477256) (lf 103364630364300) (lf 103364630364300)) (node (lf 59928551710733) (lf 82467935895574) (lf 59928551710733) (lf 59928551710733)) (node (lf 3482023) (lf 1107994367903809606) (lf 3482023) (lf 3482023)) (lf 837765199141748782)) (node (node (lf 91277957943850287122137102) (lf 130851279847436) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16779010250) (lf 1071941381092048922) (lf 16779010250) (lf 16779010250)) (lf 3440955) (lf 131955623747696))) (node (node (node (lf 1155085) (lf 7379517383576880857140) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 1107963581578412046) (lf 12416622745) (lf 12416622745)) (node (lf 16846332147) (lf 5503483942) (lf 16846332147) (lf 16846332147)) (lf 3506553)) (node (node (lf 963857191877664914) (lf 630578721601978376) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1564857) (lf 137447141310484) (lf 1564857) (lf 1564857)) (node (lf 1144052860663513274) (lf 137455329034356) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 756694358199435294)) (node (node (lf 270367) (lf 9076689871766028861448) (lf 270367) (lf 270367)) (node (lf 15973531790) (lf 7453376400973216923670) (lf 15973531790) (lf 15973531790)) (lf 3277077) (lf 918833290969448500)) (node (node (lf 7583703081) (lf 1098956382188765198) (lf 7583703081) (lf 7583703081)) (node (lf 8523603999) (lf 557092) (lf 8523603999) (lf 8523603999)) (lf 3293509) (lf 1135039058432458864))) (node (node (node (lf 774704907479523460) (lf 7896107283534492270646) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 137451571470490) (lf 1107967979624251412) (lf 137451571470490) (lf 137451571470490)) (node (lf 9150688575524852891828) (lf 13556596786) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 117658683621443)) (node (node (lf 1269787) (lf 675614714251886600) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 9076491721079005593622) (lf 1630279) (lf 1630279)) (node (lf 139104597409980) (lf 1062960569982206002) (lf 139104597409980) (lf 139104597409980)) (lf 878296496611885096)) (node (node (lf 1384489) (lf 76969169551372) (lf 1384489) (lf 1384489)) (node (lf 65426781003799) (lf 1062934181702828058) (lf 65426781003799) (lf 65426781003799)) (lf 3359007) (lf 1080963977066709046)) (node (node (lf 1378133375436873762) (lf 78070828793870) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1621361844068098088) (lf 134148203626532) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3457357) (lf 9371765728147973521432))) (node (node (node (lf 9346855575561) (lf 1144030867275890764) (lf 9346855575561) (lf 9346855575561)) (node (lf 16980091067) (lf 134148203511828) (lf 16980091067) (lf 16980091067)) (node (lf 136905775308983) (lf 16778215492) (lf 136905775308983) (lf 136905775308983)) (lf 981891930814890000)) (node (node (lf 120409073901723) (lf 74773770305544) (lf 120409073901723) (lf 120409073901723)) (node (lf 13490503816) (lf 891795194289373206) (lf 13490503816) (lf 13490503816)) (node (lf 1056893) (lf 1107994367903711300) (lf 1056893) (lf 1056893)) (lf 1144006675268616232)) (node (node (lf 1417261) (lf 1107962482066227212) (lf 1417261) (lf 1417261)) (node (lf 1745049) (lf 10335617050) (lf 1745049) (lf 1745049)) (lf 3522857) (lf 116561655914568)) (node (node (lf 1499191) (lf 129751902421006) (lf 1499191) (lf 1499191)) (node (lf 68726792233005) (lf 111056177938468) (lf 68726792233005) (lf 68726792233005)) (lf 3514795) (lf 954875281658183708))))) (node (node (node (node (node (lf 1335429) (lf 8043591150937750011934) (lf 1335429) (lf 1335429)) (node (lf 30239992635415) (lf 78069889384462) (lf 30239992635415) (lf 30239992635415)) (node (lf 132507057627309) (lf 6979993636) (lf 132507057627309) (lf 132507057627309)) (lf 3260771)) (node (node (lf 79724190736521) (lf 76974471299084) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980091053) (lf 5503238164) (lf 16980091053) (lf 16980091053)) (node (lf 1144050111280234678) (lf 130855172161606) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 756694357796782104)) (node (node (lf 1286173) (lf 74770146443272) (lf 1286173) (lf 1286173)) (node (lf 58829979607051) (lf 10066739222) (lf 58829979607051) (lf 58829979607051)) (node (lf 3195139) (lf 130849266352196) (lf 3195139) (lf 3195139)) (lf 918828892922937388)) (node (node (lf 11068532865974057410572) (lf 909804095509151756) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1794139) (lf 137449289236506) (lf 1794139) (lf 1794139)) (lf 3457327) (lf 1135017068199903304))) (node (node (node (lf 756688309946753156) (lf 7379481350381815316524) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 8120639543) (lf 909805195557945358) (lf 8120639543) (lf 8120639543)) (node (lf 139654084812974) (lf 671782) (lf 139654084812974) (lf 139654084812974)) (lf 3277173)) (node (node (lf 30238650343447) (lf 13556596769) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325179) (lf 4563812372) (lf 17114325179) (lf 17114325179)) (node (lf 69827243630651) (lf 16778215506) (lf 69827243630651) (lf 69827243630651)) (lf 810737553593761820)) (node (node (lf 86441664369572614550798358) (lf 135249057988616) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15839371466) (lf 1062931982679687190) (lf 15839371466) (lf 15839371466)) (node (lf 3457291) (lf 1126010965705162826) (lf 3457291) (lf 3457291)) (lf 963865988708352046)) (node (node (lf 130853696299150) (lf 1098955282677383180) (lf 130853696299150) (lf 130853696299150)) (node (lf 6241869901) (lf 1062934181703385114) (lf 6241869901) (lf 6241869901)) (lf 3375425) (lf 981902377450422358))) (node (node (node (lf 42333143965709) (lf 954873084245508148) (lf 42333143965709) (lf 42333143965709)) (node (lf 9150418326558640242840) (lf 82465788182548) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 204517216788532) (lf 108857154650150) (lf 204517216788532) (lf 204517216788532)) (lf 3375485)) (node (node (lf 31337759301653) (lf 74769340989448) (lf 31337759301653) (lf 31337759301653)) (node (lf 104466222612656) (lf 6979993620) (lf 104466222612656) (lf 104466222612656)) (node (lf 114852675792889672658419804) (lf 6979878962) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 837759151492251678)) (node (node (lf 303139) (lf 1071931485487693832) (lf 303139) (lf 303139)) (node (lf 5436416017) (lf 9076707893861119770646) (lf 5436416017) (lf 5436416017)) (lf 3293463) (lf 1080962877555081268)) (node (node (lf 16174686383) (lf 675618013994729486) (lf 16174686383) (lf 16174686383)) (node (lf 1876131) (lf 15838576676) (lf 1876131) (lf 1876131)) (lf 3293511) (lf 954849992621932568))) (node (node (node (lf 25839664226315) (lf 7896125300132025040954) (lf 25839664226315) (lf 25839664226315)) (node (lf 4094124061) (lf 84669374873620) (lf 4094124061) (lf 4094124061)) (node (lf 69827109511223) (lf 16375513138) (lf 69827109511223) (lf 69827109511223)) (lf 783715955024183312)) (node (node (lf 50031738724379) (lf 84671522357256) (lf 50031738724379) (lf 50031738724379)) (node (lf 117661167575234) (lf 891795194289356822) (lf 117661167575234) (lf 117661167575234)) (node (lf 115457138711704186097745982) (lf 130849266352178) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 837761900606865448)) (node (node (lf 57727112241161) (lf 7305586270103599759372) (lf 57727112241161) (lf 57727112241161)) (node (lf 16577650887) (lf 10335076378) (lf 16577650887) (lf 16577650887)) (lf 3260709) (lf 116560716128314)) (node (node (lf 29140480991253) (lf 78069889286158) (lf 29140480991253) (lf 29140480991253)) (node (lf 7315742795) (lf 5503483940) (lf 7315742795) (lf 7315742795)) (lf 3293523) (lf 954875281389748248)))) (node (node (node (node (lf 106663500726404) (lf 7379508369780556333096) (lf 106663500726404) (lf 106663500726404)) (node (lf 65424633159703) (lf 1071934784022134798) (lf 65424633159703) (lf 65424633159703)) (node (lf 1080994217999302828) (lf 135247849734180) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3211625)) (node (node (lf 79724123619464) (lf 1062927586042937358) (lf 79724123619464) (lf 79724123619464)) (node (lf 4228341807) (lf 135247849373716) (lf 4228341807) (lf 4228341807)) (node (lf 13872528070710259417144) (lf 13556662346) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 819744752580083736)) (node (node (lf 85837127537679366701088780) (lf 74773770321928) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233316286277107722) (lf 10067001366) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 3260675) (lf 130849266532420) (lf 3260675) (lf 3260675)) (lf 981879287706239020)) (node (node (lf 129754989985965) (lf 9395650572) (lf 129754989985965) (lf 129754989985965)) (node (lf 52232909905947) (lf 1062934181702942746) (lf 52232909905947) (lf 52232909905947)) (lf 3277107) (lf 1080976071694614604))) (node (node (node (lf 1006739467) (lf 954873083708637228) (lf 1006739467) (lf 1006739467)) (node (lf 8120639529) (lf 78072305565710) (lf 8120639529) (lf 8120639529)) (node (lf 111225898279994892218925104) (lf 16375513126) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3252619)) (node (node (lf 1252030385236410391) (lf 1108019656671526945) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819226783) (lf 6979731476) (lf 12819226783) (lf 12819226783)) (node (lf 140204713140467) (lf 16509747304) (lf 140204713140467) (lf 140204713140467)) (lf 116559172567068)) (node (node (lf 105014032031895) (lf 1098953083654127624) (lf 105014032031895) (lf 105014032031895)) (node (lf 16040681671) (lf 891795194289618966) (lf 16040681671) (lf 16040681671)) (node (lf 3375377) (lf 135247849914450) (lf 3375377) (lf 3375377)) (lf 1116988376039227438)) (node (node (lf 3288719401) (lf 78067741655054) (lf 3288719401) (lf 3288719401)) (node (lf 6241755165) (lf 111055640772644) (lf 6241755165) (lf 6241755165)) (lf 3506497) (lf 1144031964036055126))) (node (node (node (lf 112709673787525) (lf 1080980470881976372) (lf 112709673787525) (lf 112709673787525)) (node (lf 67623924949019) (lf 82467935666196) (lf 67623924949019) (lf 67623924949019)) (node (lf 139104933028053) (lf 1126010965704917030) (lf 139104933028053) (lf 139104933028053)) (lf 3506557)) (node (node (lf 10330428900450345598984) (lf 891787497707831304) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 680003) (lf 130849266532372) (lf 680003) (lf 680003)) (node (lf 114852675792886373586534460) (lf 909835981346619442) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 963859941058854942)) (node (node (lf 1315075283132653602) (lf 78074720927756) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 185823505571906) (lf 9224480004834669281302) (lf 185823505571906) (lf 185823505571906)) (lf 3424537) (lf 837769597188259894)) (node (node (lf 11879653521) (lf 693632410490978318) (lf 11879653521) (lf 11879653521)) (node (lf 133056209371298) (lf 16778215460) (lf 133056209371298) (lf 133056209371298)) (lf 3162443) (lf 6862999526919656341528))) (node (node (node (lf 1215997190170861578) (lf 8043744288718243676218) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 8389107765) (lf 294932) (lf 8389107765) (lf 8389107765)) (node (lf 1684412239320891446) (lf 13556596804) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 900809545336029200)) (node (node (lf 50031738707979) (lf 9076491713382424199176) (lf 50031738707979) (lf 50031738707979)) (node (lf 40136939708425) (lf 1062931982679572502) (lf 40136939708425) (lf 40136939708425)) (node (lf 140204578824383) (lf 134148204068914) (lf 140204578824383) (lf 140204578824383)) (lf 116559508168744)) (node (node (lf 89464347826477860678582280) (lf 693631312992616460) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 135254360244374) (lf 1107970178647638042) (lf 135254360244374) (lf 135254360244374)) (lf 3211559) (lf 1080966176089964602)) (node (node (lf 64325524299813) (lf 1107963581577871374) (lf 64325524299813) (lf 64325524299813)) (node (lf 1941613) (lf 134148203773988) (lf 1941613) (lf 1941613)) (lf 3391835) (lf 954855490448588828)))) (node (node (node (node (lf 22541666230281) (lf 6863008542915004121128) (lf 22541666230281) (lf 22541666230281)) (node (lf 104465954168982) (lf 909805195021025294) (lf 104465954168982) (lf 104465954168982)) (node (lf 69826572574767) (lf 135247849914404) (lf 69826572574767) (lf 69826572574767)) (lf 3285391)) (node (node (lf 10403111059) (lf 1056804) (lf 10403111059) (lf 10403111059)) (node (lf 4228309023) (lf 13556596756) (lf 4228309023) (lf 4228309023)) (node (lf 16712114361) (lf 134153975529546) (lf 16712114361) (lf 16712114361)) (lf 116559172534296)) (node (node (lf 103914386186381) (lf 9127362568) (lf 103914386186381) (lf 103914386186381)) (node (lf 1679437) (lf 134150485868566) (lf 1679437) (lf 1679437)) (node (lf 3326211) (lf 909835981883523142) (lf 3326211) (lf 3326211)) (lf 1144008874291871788)) (node (node (lf 61026184060967) (lf 9395912716) (lf 61026184060967) (lf 61026184060967)) (node (lf 67626072629275) (lf 84667898822682) (lf 67626072629275) (lf 67626072629275)) (lf 3424567) (lf 117661972848726))) (node (node (node (lf 5033287691) (lf 1135023665873649708) (lf 5033287691) (lf 5033287691)) (node (lf 12416639129) (lf 1107963581578231822) (lf 12416639129) (lf 12416639129)) (node (lf 16175186096) (lf 5503336486) (lf 16175186096) (lf 16175186096)) (lf 3424633)) (node (node (lf 100615985504407) (lf 630578717172793352) (lf 100615985504407) (lf 100615985504407)) (node (lf 1056825) (lf 5503483924) (lf 1056825) (lf 1056825)) (node (lf 139105067229371) (lf 134156391448686) (lf 139105067229371) (lf 139105067229371)) (lf 1116982328255512604)) (node (node (lf 104464276209814) (lf 1062924286098440200) (lf 104464276209814) (lf 104464276209814)) (node (lf 15973564614) (lf 1071939182068793366) (lf 15973564614) (lf 15973564614)) (lf 3490065) (lf 878301994975412276)) (node (node (lf 3288702993) (lf 78069889138702) (lf 3288702993) (lf 3288702993)) (node (lf 6376087583) (lf 135247849373732) (lf 6376087583) (lf 6376087583)) (lf 3195205) (lf 1135026963804553306))) (node (node (node (lf 112710479093893) (lf 954865387798216758) (lf 112710479093893) (lf 112710479093893)) (node (lf 138001528610971) (lf 1062931982679457812) (lf 138001528610971) (lf 138001528610971)) (node (lf 9298276040563618513108) (lf 135247849914406) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3441023)) (node (node (lf 12416393367) (lf 675614713312362504) (lf 12416393367) (lf 12416393367)) (node (lf 1459208065542299714) (lf 693636808537489430) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 1139548161054703804) (lf 1107994367903711282) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1116982328389730334)) (node (node (lf 1324083581899038754) (lf 693631310173995020) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 52232641470535) (lf 909811792090529818) (lf 52232641470535) (lf 52232641470535)) (lf 3277083) (lf 963870386754863158)) (node (node (lf 32439284441139) (lf 78068681310222) (lf 32439284441139) (lf 32439284441139)) (node (lf 66528037642281) (lf 5503336484) (lf 66528037642281) (lf 66528037642281)) (lf 3293515) (lf 9371756720948718764056))) (node (node (node (lf 11745353871) (lf 963886881912307784) (lf 11745353871) (lf 11745353871)) (node (lf 12685107381) (lf 5503221780) (lf 12685107381) (lf 12685107381)) (node (lf 136905775538359) (lf 15972810820) (lf 136905775538359) (lf 136905775538359)) (lf 963859940119330832)) (node (node (lf 120407194837147) (lf 74771354386440) (lf 120407194837147) (lf 120407194837147)) (node (lf 57729259970569) (lf 10066640918) (lf 57729259970569) (lf 57729259970569)) (node (lf 140204511707326) (lf 1126030756914511922) (lf 140204511707326) (lf 140204511707326)) (lf 1080956280485314600)) (node (node (lf 11812544648) (lf 76972793561100) (lf 11812544648) (lf 11812544648)) (node (lf 1761433) (lf 108861986488346) (lf 1761433) (lf 1761433)) (lf 3326247) (lf 918844286085726280)) (node (node (lf 134153036562613) (lf 111060204470286) (lf 134153036562613) (lf 134153036562613)) (node (lf 68727060930637) (lf 108858631045156) (lf 68727060930637) (lf 68727060930637)) (lf 3440993) (lf 8043591149838238384156)))) (node (node (node (node (lf 1188989886728896521) (lf 963886879764824104) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1515577) (lf 1125977980356034574) (lf 1515577) (lf 1515577)) (node (lf 17114734831) (lf 409638) (lf 17114734831) (lf 17114734831)) (lf 3482023)) (node (node (lf 151734483877909) (lf 135247849357345) (lf 151734483877909) (lf 151734483877909)) (node (lf 8523341855) (lf 15972810772) (lf 8523341855) (lf 8523341855)) (node (lf 68727732002907) (lf 15838576722) (lf 68727732002907) (lf 68727732002907)) (lf 1134996726496591896)) (node (node (lf 12617752716) (lf 9127657480) (lf 12617752716) (lf 12617752716)) (node (lf 59929625468997) (lf 891795194289471510) (lf 59929625468997) (lf 59929625468997)) (node (lf 3514795) (lf 1071965570348154950) (lf 3514795) (lf 3514795)) (lf 900815593925050414)) (node (node (lf 131403519221903) (lf 134149814779916) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698496154) (lf 1098962979258925082) (lf 14698496154) (lf 14698496154)) (lf 3473723) (lf 131955624009840))) (node (node (node (lf 24740957888523) (lf 954863188640710708) (lf 24740957888523) (lf 24740957888523)) (node (lf 16711622837) (lf 9076861011850404134926) (lf 16711622837) (lf 16711622837)) (node (lf 16846348531) (lf 6979878950) (lf 16846348531) (lf 16846348531)) (lf 3539321)) (node (node (lf 963870386017198226) (lf 8707493781512778776584) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1564849) (lf 108857154650132) (lf 1564849) (lf 1564849)) (node (lf 1144052860663316666) (lf 137455463252086) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 878294296917508126)) (node (node (lf 270365) (lf 74773770682376) (lf 270365) (lf 270365)) (node (lf 130855441318030) (lf 891795195094941718) (lf 130855441318030) (lf 130855441318030)) (lf 3293461) (lf 116560313475124)) (node (node (lf 7583703057) (lf 1107963581577723918) (lf 7583703057) (lf 7583703057)) (node (lf 12987084340327048937504) (lf 13288128548) (lf 12987084340327048937504) (lf 12987084340327048937504)) (lf 3342661) (lf 1144046257687216240))) (node (node (node (lf 918820095555379332) (lf 954875283403014198) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 137451705688218) (lf 1125982378402168852) (lf 137451705688218) (lf 137451705688218)) (node (lf 9298262528114529304756) (lf 671794) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 734170311808974864)) (node (node (lf 32437673631771) (lf 7305586267904576503816) (lf 32437673631771) (lf 32437673631771)) (node (lf 1468220762355195970) (lf 82465922514966) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2089087) (lf 1098989367538040882) (lf 2089087) (lf 2089087)) (lf 783718705078321192)) (node (node (lf 26940786663461) (lf 76970377510924) (lf 26940786663461) (lf 26940786663461)) (node (lf 65427317907527) (lf 1071941381091786778) (lf 65427317907527) (lf 65427317907527)) (lf 3408159) (lf 1116992774085738550)) (node (node (lf 1482805) (lf 78072305188878) (lf 1482805) (lf 1482805)) (node (lf 1621357445551554600) (lf 135247849472036) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3162451) (lf 954865385784950808))) (node (node (node (lf 82208726765350394861289480) (lf 630578723279699976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685058221) (lf 137447141048340) (lf 12685058221) (lf 12685058221)) (node (lf 140204310192311) (lf 111063962566726) (lf 140204310192311) (lf 140204310192311)) (lf 1116982327450206224)) (node (node (lf 837756402579759250) (lf 1071931485487136776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1663051) (lf 909809593067290646) (lf 1663051) (lf 1663051)) (node (lf 1056889) (lf 111056177938500) (lf 1056889) (lf 1056889)) (lf 783720904101576748)) (node (node (lf 59926672416805) (lf 9395552268) (lf 59926672416805) (lf 59926672416805)) (node (lf 2040009) (lf 129752707727386) (lf 2040009) (lf 2040009)) (lf 3375405) (lf 963880282359513160)) (node (node (lf 31339772796967) (lf 130851414065166) (lf 31339772796967) (lf 31339772796967)) (node (lf 139104396091621) (lf 111057654333476) (lf 139104396091621) (lf 139104396091621)) (lf 3539297) (lf 963886878959517724))))))
set_option maxRecDepth 524288 in
private def p26686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32a066c141019903260a080c8819f050406744cb89fa132a263c4fd098d133627e84cc861b0b34186430f859a0c3a185c2cd06150c26166830886230b34188442b8a0210aa2d1c5b30b4516962fe85ec8ac317f42b040038b4a000a2c9c5a50b2515262d285488a8316942a045478be2151a29fc5f10a7d00ee30f803a8bbb187c2ee45878c3e161a2c1c61f0b05165e31c85968bdf192c2f745db8c96176a2cdc64b0b3517e630b86268aaf185c2ab453d8c2e14f2294c62f0a5117de321860e8a4b190c29245f58c8218922d7c6410c190f0630483c0877f17e41df45ad8bee0efa293c5f5077d0ae62d782b88a2f16b415c403b8a4e00ea001c51700050d36167834c824f04f40934129827a04a2092c13d0249020e0a180829abb052c6ae41db8296076a0acc14902b1055e0a4815685cb0b2c172412b827a04aa32ac3e90ca910be1a2842e9b8b050c6f54d318a02374a2ffc1471b8916ae2808d3085cf0b44173431585a60c522bcc16f057216ac31c85788b630ae41df85ff0b61169e2d382b89bf30ae42d985b09bbb021c0304d6d829235b26c1c3ed07ca324a32ac3e3196906a616583591b05069e0d382bf035115de16585768b0b19542c24ddb9a7a15922bbc1490aed35c60a58d709b070e446c144ad87d213842564dc78022375a6c7c1471b1d3656245846e8c63185c3184153828e054a0eec14b03b9170e32185c305c30b2c1704d8f82a6158e1e08dc70ac536360a38dda9af70b2c6c68d329a770b2c6c78d328c2b18bc30a46459a6a16da301c6031af512b62568d3b0c8935660a58d589a9b052c6ee4d45812e04b40604d3f859635122b7c56f02b1182e30583c08c0b18146a6487582923652439c3c11a7e0b82416c875105a0fe4439442f8a0206f41ec842e9bef0a0408f4df5839602426f9c1d3012510b6280842c9be309d42664def8aba152a554c0a9019917360f481f1155115de2bb81588a7314e42d985cc9bdb188429bc5fd0a6d37ae0df83490101133e0be8062822b0ec408a855b099d193e0a08231019a3744248455b8c9e17f42ad4de988760f3a16ac2c9028e0b522f5c3d7045e17ac21740d1827e03442ac81109b9b09d41d884cb1b9a12326f3c13f013603322bdc61f0af537860a08de09bcb0ae406785ab0a9f18e42a745fb8bf60ae228dc51b0571378e0a080d1010a153c31c85329ba318f42a9c5fd0aa5045613a81148a6b110c6e8451d8a3a14d22aec6550ab9378606885590229377e238858d0c5b190c3164ddd849e35626edc2db1b96054216fc2df1bb334fc1e04d378b6a0b6a300c601078118761e08d37061915662ac864b0a99172e28e861c88c318ec30f85ca88b711841e1845a8afb004400745218a4215f26ebc097001d37566a785c09ba706fc1a4842e9ba309bc2674dcf84ea0ec424884cf1b9b18d4324c64b0c910b5616a85bf0ad6054a6e5c5690b7b17c42de45558a4215526e4c2d70b6b0f042da8dc78c8218022f2c2cd006e0c321a8c3510a1f000c2f286170a1d362e09681008a47190429145778aee362c1714dc583e2054a6e1c1c902e5370615c848f0a37146c2d54dad9b5a04522f9c3bf0be613926dfc3bf1b3217ce32985f29b7b09ec6ddc2a1058d36e616282bd034536de21e83ce9303082c10789809b6b0c4c19c45a98b520ae26d9c4290835369e6d382b89b630b440074daf884e0cf2547c207151d209621f84808bff14842ff463789f613fc412451b8a3618da6d6c3bf0ab2192c2fa4da19b4204322fdc5a90b03192c2c041f3851a07ca28fc51f0bf60efa6d5cbfb06b6303a6d4c22108d60ae46cc8da78b4e194e32a8652980b0c4c1cf45438c86150a2cacc11072630120f9c2630442075c15c81f30b2a192c2d44da5887e0f3a6d1c27f03ed36862ad82b90a3e16ba6cfc5d30bc536762b8852d8c5e14b2274c4fb077213a26cdc4eb090d166632a85989b3313ec2744d978c9615622f5c2b90c3a187c2d645e78caa17aa28ac5e7089214543144d958ade055a6c9c603078136462b985458c2e15126c7c58f05c1171e2f885c68a3314642bb4d8d8aee0b946c5c5190b91142628482cb0b860b926c4c2cf1b0514ae321852a8b1f171c2f885748a23163c2888d878a1e000a6c2c2cf06b2360e17283511b03170c32185e08ba718bc2e94d7f85b614162da85050a07140c0014d7d8b6a19042c54d65829235926bdc3e3078115ae28c856a869f0b3c1a74d799a9e177a6a3c0031a8e054a29dc6410a75056e0a4815a9aef08241ac8d709aeb17c42f3460787820d3c3038d738c2e17922b7c3c10ade190c3014d71859e0d440ee8d6f8bce17c42c8415b8332056a6b6c16502b135ae0a482091ab30f046ac81dc9ad304240514d679a6a16326b2c20903b9358e30383c09ac3162c6afc6410ac535760f481da9a6f34dc2e94d5b8782076c6acc6071aaf185c2c74d539aa60c422ebc5f10bad35561668319061d143618785d30a1a142e28580029aa734ec2e94d518b9e353e32085b49a9b0b341e04d4b82b635066a0856e9a930f0430485138a2a144c0014d478ac61904281404d821201326a2c2e51a87170c6a0c5090a0f141c0014d3f8c0634f632185c29a77143469cc605078134de31786049a6b190c2b74d338292056a0ecc14b03b10d2e167834a9a630d140de83d90859) (q (ReplayFast.packedGroup 6 0x44a270c4e108e13d3e19283149b3f367c1874dc1846237027a6c3e71a913ade1de8eb68997132c2484f4b8a3a145a7a4cf41115b1724170450f8a1e0d3a16fc2cb05da0b7a44fc8ad03d2227a714c0911c52024a7a3c05b023d3d160e580949e8700d40014f418292000a79fc1470bfe07c41e083f387e6112279ec27f03e93a1621d8e849e7710fc2614f39887a13442604f379b0e14f46ab80a31e6b039c0ed43118bb20c426c5c0051b153b9e77382d89e67115c11f845e9c1f0f8c3004db38a7a159a2dac2c90b6934e669c86151b65181e167860682530a441298e0f02513cc61248e689e5f069403c4d819b020d2a75fc1e71d7d3cb61ad82071b413cae1f48d628b1f163c1704f2983ce076a793c3bd053e04a2792c51103b9064e16485128323064416181929e470dcc016442d837e0d242164f2185a20b4c20f83369e3f0f241e2845708ba0a0c11d82c69e3b01a414d812a9e370b4416983389e3308c42464f17872a0d3a78ac37906e20b9a789c34d1e2335e416c4f0f855a11fc27c4f0d8b7a1842785c523003d3c261ad834c9e0f0acc09c4f0585de397a781c3211cc53c062218b289dff0ac472d4efd855a13d270dc5410145334e17b82d6998f334c1778cc68b3f17042d78e1a8b07160c2cf4efb828e052c5dd4ef989063bde1ba84869de70e447794ef585da0b62779c3111b3f367c1a54ef184f603ec08d4eef855602e409d457f8b0a15fa776c5410bd13bae77382da9dd30c5c16d4ee79af20d3a772c35b1b113b8e21181c7086d3b8617683df05c2171c3084edf81660b942a485c88a4b13ac2404021800a34f42928d3505c600840ac83551dbb030c0fe80be9aa70b346a94edb9a6a34f4171846902b138f60a482071c793b6604380111bba3b5e02f828502353b5603a84269da70a3411085a89da30ec402583fd0226156c2664ecf855a11fc27a4ecd850e102426d425f86e60e0405f425d80c6017c0e5809283f7097415d825e83f307ec16081f89d97004406a8eac9d930d647004ec7805e144a762c2db0b7a18a2761c449069e3b066ba86289d7f054c75ecda9069d372e16c8dcb02a13aee1648d489d731bec37b83f90db517ce1de829f0be53ade14f84e68b6b16d416d4eb585a20f3a759cd930bee386a758c65309cd3abe1e584bb01fa12f2756c08700513aae1818d488b6b051c2da463b8462123c2e5c42d0b9618ea2b7c1490add3aa60b381569d4f0b343034ea5863218bc1874ea38366105c1a4842d1bda020a750c20703b13a7e164860a9bbb00446ee45398a720be22b1c1470ac53a766af81508ac7110c2b181509d370e4c1a745d38ba600e41884e999ac63a5e6ab81d89d2b0b3c1a785df1ae6353c6b183f505b5087610e82d89d2735cc1a74de38032378a2e1c5c30bc93a461f1819910e93a3e08f80fe9d1b08246bd4e8b82ca055a744c1f102a139a673481da8c27055c28c86129d0f0b342864e8587a20f3a700ce0105c93a0e2e382e09d030c5c16b4e7f8b22077273ec19902ad39ee01a85129cf335d42de834b1cef38bc16c4e758b6a0b62739c6f70dfa105c36f4e7182960f02737c391069539b6189839c9cd701e419d4e699ade0d3a733c5651a6a056271ecd4102b1174669a8e3c8b87170c2e84e6586b6190a731c2ed1cbd39866ea82e09cbf0b8472ece210b8137261768dc89cb7109427c4e59855e04e272bc2a91cab08dc10c4e539aea0d2a728c35905c9393e32485a89c9b08240ac4e4b854a0962724c20f02b1391e10581dc8917122c1f04e45887a11542604e4384120762720c1cd086938fe31885729c7b07f40ac4e3b85de23b271ccb2505da2c7270bc35d1c2d38de1ac82e29b4f369c2734e358ba60c3a282c2cd0a0a193a719c387069d38c61a68e2f85d20d541734e2d86aa0b926becd7d03b538ae26184bb04fa1372714c011005908766e5814e8437087415e821a9c4f0bb416b4e2584163562711c20911b938866a782d69c3f0d342f185d30619387628282d68c0b0c342e986049c3710a41ef4e198416383270bc20f016518e617382e90c7138560b1814e9bb337641724e13841e34ca708c5610571383e2b085a08c3b0b3418c861c8c4f35cc3134e0d83d20762705c2191c1308dc05e446f88de0f6c0ac4e0785da0b8a702c087005523a617b88e89c07122c223464b8c960f02700cd81069937fe2898dfd8b2207626fdc12d00f137ae12a8dea9be307ac0ec4deb84ae0b1a6e9c289023d132e31a86490995373e1ac835d15cd37360b6814e9b5b0e4c17383550622367c3134da99aea15a26bbc1e71aed36860f5834d1ade07626bbc1d91ac2054a6a8c62d08dd161e2c3851695530b3c001464f86320b6a325cd750699190e1a68d7905b519061688dd68c730c34317cd5105ad189e1c9834a8c4b0a646d445eb837a17aa30fc13f1b59185e09f8da08c1f13f46e64115827e0452306c4fd1b9d18260a48d768bfb13fc32745f182822aa22f6c4fd1be114d627f85348b6708d410b42db85920b6a248c4ff0921123e27f848e822704fc0894111827e0442086c13f0219043e09f810e89cb13ec27244e789f6139a271c4fb09c501fe0a1807e85b30b2416c42d785920b5a246c4ff0919132627e84c8829f051c0a742e385960b8a0a8c14702a102160a180848103050c04040cb8282) (ReplayFast.packedGroup 6 0x180c566407b82fa01ec0304f69864a0f4a7b3c315070e0d3c2ef853b1abe3c2600281f11ee508761ad821c81cb03940514ee985ca36242e083871a9e3ba271ac2ed06bd16e671a85b89db710a47704ed785da375616c8dd505c70d6c1714eab8a121592753cd8905ca0e1c2e083151a9e0c5c7134e97807a065c4f94e7781b60e040154e618236017271fc03913a138c62de8d751bb738c416c4dd984fe063a6cac2f702da372a6b7cf0905de3c42521c9f707ce27f2520cddb05c121166b7834c900f0bbc6e548058592223c45647f38562120a3f6c27d04b1168e3f985a30fda039c40345a381da168a3f9c7f3108a03844024a3f85f60b9a51ec27b023528ee0ec80ab014128d627584ba946716fc16c45118a22076a518c3e3078128460e28092937b3e744de81e7142128b60a88f671f3a2842515c15114533a5c2b3418b820e018a0c4c18b03120b1a511c5df141f357c6a785f502a2283616c83db088d27be50689ed869e0bb478849eb8b2227862de8d7513bb0b6c7ba834e93b713ac24149b187260c3a445c1e9069a14542ef8d5f1a9e054c1fe82da8af30a342bc48899df63e4a2e8c2c9078216f42e88606841b3b5c03041ed85de0b620cbc20d13c605240cb8889111628cc51a8a2707d607b2445c88b136126fe1748faf05cd222e4ff888b137305244dac2c90782192c2de8e76936326c44458eab13ed26c65208a2314723e3c0f48a0e91170fac4fb488982920b244f089dd13b60fac2edc3c10c1616f475382db06062aa20f7c56902a1065e4f189d5032e27e20f6c2c91ac60f0430585f90b7a15ac16c85db088e05441ed8a2e832f28040a4820d1eee27fc1f189fd1e9e0e1c1a785e10bbe34d46af89fb111622240b28e8b02a205640a78197052a07b40f7888d8bf6061a2edc1f1137517461c38ee88aff05942ed420d8ba227542bf820d111a27d2447c039000522364468a03111e28041aa82e705d20b642db85f713f60594245488f86aa27b417382e905b216ec2fc888e911b22344d88a01136a28bc0b289bb03e23a247ca8e02936b051c325834d0bbe17d47d68a29137207c470149b193da27a41a685df0bea223e4f589b11c0522365168a37028e3eb432545db841e056471f8d948aff08347bd42eb870e0c52106c9d50ba2083210ec3871b1108364f782eb0bb6083451d816505da0b642db85f71db508361f7841313f605941768f8f1f4e08747b481ef041a15fa2edca43147a26fc7c7435f9cc20b62175ca0114563e6c51b82eb06be28c21f8c3c7078a15f21afc5db0b7a0b6c1af81f107e1176e16485690c523cfc4dd435f85b60fc40f489b485d70bfc0a382c91ac60f042da85f90b7a3d9416c835f05d63e747d08449111e22341d685da94573dfc51f83591bb23ec45158fad828e0b247d6834c9f633e944fb4dd986b2051c1648dd8947f28b47d28a3e9eff3b241648a3f1efe3ec42de82db07e226fe0f889be9f6315a43148f3f137d27be4f78ec913d126c60f889b09ecb171c17245d19eca27544fc89e313ee3ec44fd8165028e0b2475583ed07ea281416d8d9b0ba216da755c147059216d475586069f63051c1648355069a177c6a782db07ea192a7d7c3550c953eb62ef8d4f07ea0b6a286c393007214327d5c2db06060d3a750c1e91d413ea601c85029f4f0bb4745864505b13e961f383190b693e8e1038e9887e707a47d083f105b616fc2dd856b0bf20fcc0a94fa1828e0b246b1860b0b6a17e42b5844907fa054a7cfcf410c153e760f889b29f37051c4fb8f9313f93e661838eea87eb0c04182850e87e30fd41f881531f2f11247cac5f90acd3e4e1648d3787ce0c6469b4f9187220fb43034f659eca27e27c7c16505da372a7c6c35503fa12242424f659eca3dea7bfcefb1eed3d967b28f7e9f1707f46cd4f6589d63e2c1c389d513e238041a783550bd2366c2c981fd1eca07627c5cf4f1f153dfe4ea8f7f062a0e1c1a785e11a7a0b8417689fa9dd33ba418a4f8b878638aa7c4c2ef02c6372a7c3c24f072a35c27c2c1e91f013e0e1ad8e009f03093c1ca8e689eff0c5c19285b51efb28141f289fc9ef70cbc4fa4f798bd23c5a7bbc6070b6a3dd61c3831706293dce05185ff020e133a2bfc1ad0afd3a660a58e989a730f8c69c464b859e192a70ec2c91c3936b601c8dac8c4b13ec3124de5828237926e0c1411b810d460a583508be704f42f94eb387c63aca2f5c4ff0bd53d6e1468f5a9ee3052c7a14ed384c63b4a7afc1470a25045613a81149b1b0b246c64615837e18527a0c2cb1e81379e1158de69da309cc7684ead80223ab2215c4511ebd05e61a4842a82ef05e416281769b3710fc6cd4525887e14922f6c3b10bd916ce15485b29e8f0a147a34f6f856613d27b6c2b302753b6e1768edb07c13dae17b82d89ed30bb42c7815889b70a1c26d4f6782a23d960f481e713793d8e0cc8d7a9ec30afc16282168c2b0d240408ded085515c630a85709ebf0a0c26c4f5d8382068a25bc27d096e13622bfc19b0afe061a7adc2630442145a7acc1c31eaf0aa40d14f55858a0b0c0fa4f538462123a7a8c065067905ee00a817a9cb70db41734de5846237923fbc3ff079d176e29385db064519466b4853b0a05168e06f87f68a2b07a428a834c897f130425f843f1cb5156e2d18650885706fc21541138ab6))) (q (q (ReplayFast.packedGroup 6 0x302e10e80971816327272fce671cb9184e21481670c260f7a688c3e31a9101ee2b58e5c803f344403d821d18e20f4410e8e5f003e0c5c71385bd1df60b2c6508f950781397e16e833c9cbb079c0a84e3383ce35c610381631cce05426adc23303e9332601a8d4880f70b74664833300f535365a98c709a23087464e4ccb862e398a664ccc9043a2f0a664c21d199232744568c591526079c77d8b751c7215a468848ad9df60bb44568b7a9993025c64e8c7118172d4c28c8c5f161e299c61348ad8c0622b25a9c2ed115917161f28d4c8a4713042428d14843b087416e8ccb1ae2148c2e28bea8a4735c46ad8b5318163bec04b821d05ba38cc2918cc89ae335c46adc21d177a087462c8b5307a2332c77d821d0596079c6098c730c1615ac688c15102ca3082665c21d177a34446ad8b53043a3974664ccc91b02332a72ecc0b16a6344410e80971ab638cc77d82dd0a473974291832518e939760f382cb006a3cda71cc2cb1cf538ce5cd8b9f1b030c947b34d7187de0f4a6adc21d07a231d4688c21d177a087462c82cb043a302c04b8b531a2231cc5a981e7043a30840b281510aca3aac69a835506b205647c58c7a9a233bec62c81e718fa136c5ba4d0d82ca05422e2c3251ea217125d3c359174d341e1ac82091a0b2eac0ac4d039a220f446864c139dda31d2605c21d161208746398bbd143215d462c8c0794ce30825d5cf650ae9299e0b28a66974f390c284c5090b192d4e10e8a92928b021c013460385963d0a2cfc08700b9143e17689c7070e180c18a421d843a0b742cf8945062a0e1c77382ed0a1e0b2c5768bd9012e2d6c1a78f710bd1250e69e8ee88a1f3a9c16e859f128a250c28782cb028e0c541c3834f1ece17a40018b17006a025c5c14943928a0b742cf814705960c541c3821d128600d40018acf8bd238cc18a49439dce0bb44a1450f87a2251456782dd0b3e0c541c38ee705da08740a382cb1622025c5a980350a1d2d4e0a38b8d174e3a5475f4acf828e0b742cf82cb159e00d42838d3d05c20bb454d4a63949a025c5314acf928a0c540a382cb043a250c17682e10b8e0f441e08a1b14af025c5304a1b94ae0f9450d421d928a087418a4a6b872a0f943034a67840e056252fc2ed1cba0b8a4a2c60305da0bbc174831705ba167c1658a6b14be299c54d894505b623842df80971ee223b2533c2ed1df60b2c71c809714ce2e32566c5c905c929ae30182ed1df60c5c16e859f0596297c576809716b6299e01a8d7e94bf0c5c732490d921a2d4a52cc2090aed29561b58524948b025c52b4a1b948a0e6c52f49c786b636041714945800a079c50a82db02ba16fc0168541018602824a1ca55012e299a499ca59012e29aa2cfc52300f6167c1998325062e24cc72f8efb05de0bb4749894492670ccc18b89331cbd250661583e3185924de1f18c649267021c1928317000a0ba4176802b02ba3b2c4998a15159e2b3452a49339d4e38e22cfc523062e01ec2cf8d5b1cbd243604b8ae28b3f0ccc2cf8603862e397a2cfc32505963bec17482ed182630541f18ecb07822864576452380f60ccc2e2893707a2007c5f389c71266340c683859f1a09007e1e88a1b138e0ccc77d8005121a0bbc17085c11a7a148c6af860302da007a301c2cb1a56180c694490d866625044a1893f1db605944864a1b87a20ccc4e38a1a95732f640b38baa9437302c47d8c07181210a47708167176124de2e289b718e23a5c48e48739a9e07b22e2c07b066617141e88d71138e3bec4398e9d1d7a3434664893702da286c55c4ebd85963da274ec91705e231ca439c2cb11ee2fb45f58be907c621ca6b8c5c507a201ec18a8efb138e35c418a83871d3a03e44f689449d3b0c541c380f9062a0e1c19989ed1d25231e0b288c69d273a744a34d71870e35c24e3c087138d17164db85c48b3f0bc40b6859f05c1286e17081e71435171618a83871d7a3a4c2e24f6985c234f46c98eed87c631da749cc791ece2a4a2e2ceed05c23a4c2e24eed91ee0bc45f44ebd862a0e1c7738315070e35c417782ed11a23d9c4924e9d87c63dda74bc2ef06bd35c61a785df1a9e0b646adc2ef13df0bb447e40f985de3b9a03dc0f913e9007e00f807b1b99116e2f08d710a8603a405940f988b627bc0028315138e024c12e82c301f2046a50dce9d0b81116e22d89ef862e277e4f98e6313f5136e12783e51ab5116e4fc8315070e26dc1e889df08b627bc4f9445b800a03541be80d9070602641cd80f900c63cf426d845a93df0c541c3800513de286c0be8063020e26cc6c6c34f03ce3bb40514a1b870e001450d815d005a0ba47734a1b9d7a053a4e3c005138e08324efc9d913da277a50cc5c71dd126de74b89b7010e3da44e34a1583ce3632503c1f11f61271e002831501f2017a4dbc03d142a3a5c04b803d1432065c5038a1b136e271c1ad8da1040e279a74bcfb71d2d28560cb8a14943300f40cb8a189e6f000c79b85e9069d3ede7b48ed89f6b0c642dc864e9f673d7c0f74da99b523a227d8c0a11b663a227d7c56b1d113eb617782e09f4f00e46a9487385e221ca7d0c3930072143a7cec18f1cc13e6e73b80269f2b0f8c64f4571984e3e2448e441b883615c47454f7f838a0b1a7bdc3e90c0d3dce1f18c869dd30d6c1724ea786b63ba2566c2cf028e0d6c1728ea71a7a) (ReplayFast.packedGroup 6 0x81c611832f146230b266dc35d0c95330e01a8d10986f081c0ad4c0d866227fa604c24f19192e3e075834a94c72a6c54b8efb14c52e3615684f694c7298c1988b27059234e44d9819915012c9e1978a9e94c7007c54a49b1864e3b62286c03907260f9c6aa42df807226c200fc2df0a1a2f5c604850d05be007c5ea890d17a230345ec450d8a1a298c16f8ce507a233a46718cc5155a07c47c78c3694c730242868a62955735cc74d4a63828e0b7c00f82cb14c6330c7d08b1c94c7051c16f801f14c62aac1e88b271c6a0b7c1658fa117192c9e66d8cdf03e23e3c61a4aab85be2c9c04b8b8f05be007c66e82cb1f41298e16f801f15562abc77a85bb1ae63a6c5314c099a523e0c71a82df19c52fae1e88ce492870e7c261450d8a1a0b7c00f8bd507ce250c486803917ae0e4c7da8bd0862300e4301831097130a9409b450d803e0b7c4a1850d19862fac58ecb1d012e2e22286cc0906320f9c6a182df0a1a317a6a1c2df16b514360a382cb0a192e3659280971719250e4a18d2985be31624a1cc0912860b7c62f4c0985be007c62e4beb828e2faa20dc4290835250e32789430b6d2ce65ac809715d50b7e16f8b39177928661658a1907812d8604b8b6096ab2b9404b8b549673350c0a582cb1a523e846044b35966a0f4459c4dd596362c546cd8b189b932c3404b8b7894af295c5254c0998120b7c621cb09012e2dd2620cc4107a2310a534ca6918e92e7e5cf83d1173535e628084ff07b9353606e809885c70b8c6494d4385be31c269bc3e3192930266048d370bfe0b7c6104d3785be31ca694c2df003e31ba604c2df15252fbe574809716ad191e0a58e74833b16140ce409d827e050404e455b9ea6374406742df97de0b7c2ad8c091a5234dc32380e4900b2f1c1e88bca8c8f0bb40a582cb03d60b642df85bb0b7a15042c985f90782028c0ec81db08920fb413a85ed051a191c2cc880504a534de16f81e71a52156c7c78c269a53156c64e4c078a82164c4abc0a301c6076a2adce350ab60b7c0a582cb180e2f1469b8d2912ad34de7968c28980f301c656c3d1195934a604b8fa116f9301e5f78ca88ab70b7c5f7814b003e0b2c60382ed05b216fc2dd85bd0a82164c6b985f907820d3c69483d1192e07ac05181d903b6112413a828d0956039c2f6855b04a534a65f7801f19250b7e16f8a9897ff34a41e88d2c85bf052c54d8bff05be2ffc525809714c2303677a8d791d350b8e1e88c9685bf0bb41ad89c705c60c1c16f42e38596350c171462786b6189a5f7c14b17de30245f5c03917d517961658f710bb21792604c01f17fe301c5e081e71f1e3092603c01f19212ffe00f8a9697df052c00f82cb180e2fbc69b8b5697df025c603814b003e0b2c5ff82ed17de2ff46ea8ae897ff301c0a5801f1f262ffa603c14b003e30245be8c0716f1302660482ed012e052c00f8c07161a37546474c09803e3e946484c0785962fbe1f383191b912fae1658f4c95932fac1e88bee81cb30341e88c08803f039400f8bc292cb2b2c1e88ac8803f2594072801f161e025c5bd80311c4e051c16580031a9917fe53381650adb15b46af8e5c803f039400f8c708ae316440f3804183b2081c613401f8ae2007c603814701ca0b2c020856919c62d4c2a080030bfe2ab2020c1470a7e16f42898aad03e20102603c57101ca389c6058c268083028c02082da803f15c400f8e65180e302c4bf4e65803e26624b2c0e5003e265a2b8ce270ae225940728c5e92cb15d40728a671946007c1e8896501ca2a62713c0e5193936361e8899e92cb079c4b24d6189d6130a589c6290ad23cfa072cb1301ca3162679c1f119e5301e00f898e8ca300c40a381f10ca12d6e583809716e52c4e0728acf9c6a3182532c031000517fe0f885ff007f00fc05149778a76162a4b0c1cf012103964b080e51779258607289771c6a0b2c7c18aed012e2d6c018896092ef039471a801f12ed25860a586239afe000c2d5c317159d14866b081da85ab079c4b0416f8b5604260b785210c45039616a81091aea14fc0a5801f059629940f3851301ca0d3a534c3d118f129960a582cb13da256a52fc1e903ce2a82084c5910596042452f81e703b6079c0a58f3701c603bc6c64a5f803e256c54980311e8229165a98a9a94370fcc55041098c5216442b4801f1502079c72e896502a6076c0ec88a1114625fc11183ef07a209940da824f049a042461785a90892363432483a9099927b6018851292cb15a40a98955985606144bf42d585aa0f444aa896518f231cc5ba80971612302c610496583ce3e0c4ab809716fa3e3c5b3495783ce2c447c78af692ab295c7c18a4a85ab0b5418a83871dca25544ab8b7d13da2dd24abc01f012e301c584896506422c4a4aac2d5062a0e1c00f8ee5153625544ab8a651e0629a24aac14b003e0b2c04b8a451436293c4aa83c10642389a16ac01f062e297c0f38c0716fa25b45ba82d516fd301e0f3801f012e39946038b0912ca2c4c16ac2ed030a0b52603c35b1432190c2ba8c0694bf2a6c5308317012e292c52f8a929c4f16f450c8e27149d39966398e651621302e75089b79ace299a456c37906fa3ab210ec59103b5007e00f821d18e1007e10e801f18bd15c61768e82803f007c16e88ad136e08746518bc303d215c2456c21d1786087460588ad1939)) (q (ReplayFast.packedGroup 6 0x16e6072801f1906039400f85b9121a079c64085d3157e283c2ef8e9b18fd27160f58bf88b73039400f85b9121a32042e9c9e1184615a42e949bf8b1617d4701490d803e03945df45b9921a00e41f383190b72039456245b9872616e2486c01f01ca31fa171c0e505c6007c58545fb85923e82072c5fb01ca243401a8bea921b24340728c5e935f3dac55485be92cb15ac66f490d9b0224324abc14702ca2592486c0e505c624340728bd71df60b244ab8fa117a9255e0728bd71df60cc473389d68bf703941718b5a85d73bec7a140e585c6039452b80e505d617ec66f856b1cba255c04b8b7d02ca2d9a4abc2e316220bac2fd8cdf0ad63974171816515ed17ee07285fb05c62c3a2fdc09716f50bae1758cdf1c62164c31485fb03d637c4223848903fa0394171895715da025c5be49578c5203941718e0315c2025c5b183c306da1212402c2b1084a13da2fdc2eb01ca0b8c5748805135e0b8c2fd83e7063236b401b8957012e2d424abcb15066a2712402c2eb137e20122fdc5fb012e255a574c3d116c22bca4d7caef012e2d724abcb57065e2d7a2fdcaf115d10bae07282e3167103960a582eb007234a40728a9885bf0f9c18c82de88c33c1c24340e585d6039423081e712ae327450782c902963ea2230c0e508c20f441f78b7f158e337c2b58c2f0ba7059472e40e581ca255c5e140e588c20fbc1758039029634a4072446185d6118417580dd059217ec5bf8cdf1ee2174a230c46112ae327a230c1eb00720f9c18c84610c9e16e42df80e71c3517ee175803902961412175cc0d1afe388469b82c90bf63dc417545fb9afe388469b83310bf60b244d74e218bf62a5a606c5fb181a2a726bfc5fb153114460a581eb059214422fdcc0d1afe337c2a0856b0b26255c4028ac703ce397404e8d690146054c0ed816502d605a4085824d830e093445185fa92af052c16481eb12ad35fe6068c8f16fe07ac5e18d7f141e32726bfc33102960b244fc80350a0534de2f485bf069e39941a64c0d9a6e35fc1978cdf05923dc432383e3181937fe0a981db0146039c74a4d7f9a6e0cc40a582c9065e32841f1860b1ee227e269bcc8f19be0b247b8864707de34dc19a8a42935f3dc44d749579e6e38c466f85910a82255a578c32f15e134ae16481491afd34861038dfe941b16342c8858b1a6a16f42fa8a0d02b1339e1078ab48ae3081c792446183d635f432742f9891e118417c42e38ae20b8c5e1441b87c6106a5f5cbeb17fd15c61718c5f0ae20b8c7108ea10b1a34d45338c9c99bb0fac3054cd9865e3282656c0c501412ffe01c8c5c97d70cc44f84ac7995a32a2186c3190619187601c861c83170c5c0c54abf99ba32124b2cd411cf9178e18c83e7007218122b8c2e318be38842b885ff1ce915c61718e2112ca178c18c801f157e2b1c0f3820705c600140ec85710b16151c2de8d5f05ae3974174815d02c60b9c1aa80b1018600b449f496597fe25942ff8bea8bc70b8c00f8ce70bc6334466c83311415178e6738e2105c6007c55f85e303ce388410382e303b2163469a8a671a420cc45174ce79c420b8c164801f1a56334466c8ce3065e05947488ce69a570b8c00f8207157e39d40f381d90b1a34d461b8a671a420cbc6954e7585c62a6255fcabf0bfe346a2ebc16d0ad23972186c5d706192dfe5bf8c9e99d30e6c7a74beb97d633a2710c2e3184d2dfe1e88ca2958b007c64045e3958a0cc44dd42e39df60b8c1648b7f199e178c1e04b7f9df62dfa70fc9e3066a30b25bfc2e305922dfc6bf4d81828e34a61648e1e92a7065c4a94ccf8b7a35d47d54b7f80060fd430545b98b720b6a2f1c3f51f31174e5bf89fd07260cd41a78cb307d6174c2f14a63828e3aea518cefb000528b61648efb1c3d213e1f583c088030e6c18a42e3999e298c2008bc1199e298c17184018662275451882eb86620f444f08a010c5215a478a81f9137a28b42238d29141e0f5c2ef884f069e10041754d29866227ea518c331146227f2531cccf14c62f04171ca3119be317417185931d423092531cccf14c63bec69482c919be38845a8832f00062f2401789710ba23d3c1f4839b179d34a65188bc694c7333c0a382c919be0cbc2a08003005e28c44f08d2900ca0f444f08a631cea263c6c08a909ceb27842c885691d422a044bf83251e11298e2ba8cb714c6319a694c5751966318c61b8c2a999f007c6678c7e99bb0f446444ccf803e316c5188ccf07a2337400f8bbf003e27842c88d28999f007c6424a3194620f9c73a8e7b1a6e3a4c19a89f6946322245188e75003e333c74ecefb13693a4e5188e751d033bec7408c5c9cf728c473d4e81806e141273ace75146239ec19789369cf7007c62d4e759df626d400f8f77177d399e1648f4319bd39961aa838705ce0c541748e809c4300d41648f430b5716ac6bf4e1f8006337a518c14b1f2628c22abc2c91afd03c62ab80f09b5b387c1aa863885bf0b7c6d685cf05d23882713c0370c0928ee32182db0b7e15042c98a3a9aab35d43194d4386ce28fa694cea11845337600f8c8894c7280461b8c2e9463298c5188cdd1781337e2f485bf1bb533765318a31003e324463f8e310ad239740b28c24946328c466e832f137e2f2266eca31003e2efa4dfc3e30c8f052c16489bf0c8d28c60a582c9003e079c4f0859103b2) (ReplayFast.packedGroup 6 0x2bbc4d94b7f94ae052c07283930a220fb4552810b154207a473c85911c852dbe1ae88451c312d8e22f837b08b12d7e016802916bb073c0ba4b1386ba082c0a58d8706a215146ab80b301da391a04ec4db013a2a040528ba90ba6286a57fc10b140109361f48b7e821700340058db6813b2a040008b8d1752079c66f85410ad6164c6b4809d0146028472e815303b607640858225036a09322d5c14b059200d47b885aa95df00d45354ad589a2117a545c20902b529ae6a0815a9467136c5514a2785be387a270c39109c235541a54647818a02c230ecb6b012e2bfa288c3931f4d136e00580e5001a187428884db1b4a0cbc4eb461d944e1446005800d01ca136c6d2861d0a22191c66f83cf065e164c21d8a3303ce07641038a3a946728cc1f48bb316ba306a51dcc3307d230b24c3c3e91251136e26d80e5001a002c4c384db144f144430e82c91786079c7d18c26930f0f3c21f893289b7187428880e5001a002c32383cf087e10ec26d8987144e2eba26dccdf0b260fb451981e709b60762519cc1d16ba2ee24c3c1e719be28ec2a0856b062e028c0a9804b130d289e5ae8c029437079c0ec859319bd275e65383e9194127065fe83ed182126e601c8035144d24ce64783ed194d187630e8a988bf7052c2fd486b99360fa464a46319b0632d22b8c14b0ae11876323861d07d20fb45938a968c3b002c072800d16be0f3a2e8c1e71f011446072800d0016174404b861d079e10fc21d835316f6329c127863106622a6465189f9006a1442318c3a5049e07ec647839710d518762e88e5b05d20394006800b079e10fc21d861d066224cc31889b9197a07ac66f82d90a82164c2dd80a303b635cc073834e93730b244e08f71146524ce04b814b136a24cc5c181eb19be0b642c985bb03b635cc2fc834f094611224dac097170d18761a98097074a26d430e8395049e07ec435461d8c3a326a4dac097170e2de41c88ee68ba32c3c6a68937136a2c6c4dc814b0ba126e61f48b6e9267174419783e9126526d60a58b1b136a0fb46e4493781ca00340058da48c630e54773461d9e223a6a2f1c393189d0c261f48b1a85bf00dc001414783963762020c51b091900062f1832f05be317c2f182df00820c24000814701ca0b24006800b136a29ac1f18cf7079e278421e8b1319e9178e16f8001028e01042f18c5c8ba72bdc1058c3089b7081c61942df85be0c24020800103ce051c07282c9001a002c19785d3184e32841f18e9909b6082431845d38002010418481e7028e337c2a0856b0b2637fa16fc5d3008200040a382df191e275c30e42df8002010418481e705be337c64c8c250b26390a2e9c00100820c2406e809906da18e40f380e5001a002c6478f811b4a326a020c041126e317a2d2c20b0ba501060008309126e1694164832f028e32841f1804115dd24de2d289b9065e24da4dcc30919be164c2b58541065e000400281e703b2054c051817d030a041c4dc8a3b040e0c5c031897e93732d8c4dc8b8c8bab081c1058c508b4b286c62f8a1b0b4a0c2400082c903ce17545458d2307c63e8c6264a8b94362a2c2d24945800a2512514ca291cb92a2e1f383090002051c16480418082182a2eaca1b191e286c2ea8a8a8083079c2c9804095170cd44fc4a1b8b4a286c5458335126f00040a3893713692a2e5458e8114112a2e2ea89f094370c2400081e714760c5c190831919be261e0f380050a8215ac2c980a302a60764083817d040e018c4c345a58002051c7c98dc886cb16941b2430986122a42318cca71b4a32922eac31907ce00040a38e2686130c2454c45cf971e385a2e2c03502462f546c344ad993610f464b43098612286c00080e5001a002c16484ad04120fcc2e283cf0c622a82256c309143600040a380e5001a002c16485cf095a0f3c2ea8631887a2a922e7c30905be2a5c1978a8a82530d7410481471ad6182c1e08d631d3235242a485191aea18c40f18e171c260d2c23883b700d612a40944309943600041848a5706ba222c55043098016039400683cf143600040a382c9087a295c105835d06120f8c6b1863109c22a92184c00b01ca00341e7843d0612286c52b835d041600040a382c9061a2b541f28e250782358c6ba8631069612a4238430d865e2a5a184ca1b14ae0d74000814705920f9c18485cf071a0f041868037028e182c2c985490416391c74c80b303c604a250dcaa30016039400683cf0876175650d80008b9f0e44184c31907ce0c22078c395049e00d409180f11b0d0c2618485cf0baa353c6b982d71c5e0d2a5fcc457050607d22aac5550cb52fae5c8809716552f562a280b2895b0e542564b7f9ac618c42704001978600041978b7f17912e3657b809716cd11861b68460800300045e18bc107ce0c646d6803717920cd44ea464f96a2025c570400187c62f0c1648bc10632193c2de8dad0002213a5bfc3e31d392dbe1978b639702025c58a4b6187ca32ea5afc43f15492d761038cdf0b2637c24dcc3e313712ce6156821695e312145c6848095df2dec574c097161d2b1601b89f8957f05246644aa980723aea4ebc3e7191d18e61f38638921b0f9c64d4639863200e431c45d395ba081c5b745b9849e2f3a256c24f09590b8e1038d4a81cb007c17180e515290b8e00f80e50b720b8c04b8b768b73007c2dc80e518b5)))) (q (q (ReplayFast.packedGroup 6 0xd9c2498f1509021214063845c8ba3308c64185458bfe2a52078c2c90a8a03c461982c90ba203c60788cb102ca38f401a8331140903c6103824f01e207742c683311a6a299c4fd4545991a093c611845b840e07744db8c8281d70b241ad820701d6081c1ad814b1b0e0d442a2857081d7116c0758ede81e3052c07846098662278a186c35d02960c3458985911c8e182407785430bc20d2a304ce1701d22c4a2d5c14b1a4116760f48447069a3e340ec4515865e069c65b8c2f1402048c0cc86c0860f27ac75040e385a6003a063c233167100161a0861e800700144da8b5b0a2a052c4da8005000618242d580c701c62e32063c0c70c3a0d641a685e90b26390c0f38bee81c7038c2ed83071e8112960f38f8e8007129400289b50b562fac0018ec9180512962528005136a2e32252c609000a26d43278515094a00144da849b03ce27747c485410ad6164c05180a11cba07640ed8267045a080c12980cf0a9e1672304c005136a307228acbd5000b129428a800501ca00340058da51d9231a228ac005180d062e0f58e02821710f45194005894a042c00280e5001a002c6d28e0106b22f32085cc0d000b001408581e703161294072800d0016145430483590c860d3478985df05d20bbc29d8a0c8c13369461845158216079c0c5815302fa14540a584a501ca003400582c91f123e8479b80350062246c4fb89951b4a377464c831706b2190a002c4a500060394006800b18460014304418b8ad2159c29f8d751aae028c79a834e800b145408581e70296000c00282091c8635dc2c8859302fa14fc2de80e31ad2028c16d818b13591456085814b1771042e5c78c4f06b2042c1648baf152d042e53784a501ca0034005810b1b6e2a82085cb8f189e0d64085888b1539042e25280e502162e3c627835901ca2774321856b062e2a840f4851502a613144f04c4f894a0394006800b1b4a2a8a4f0c17d082126d67c18003136a316a2edc2c90bb526d6252800301ca003400585ab171e322c1ae820b1b4236dc64445458a8a03b4059445b86b6116c1a5493783be35a2304cda5191516ae49b84a48b3316641294307860e0c1477544a58b5612944da84a516363e0c304457785da05942bb46098c1212962d584a513c22d6a601cb8b012e2c7a04fc13f0282027a4f0c9e1094a16ac77d8f911b9127864f085ab094a193a4f0cc4f18063bec16481e713ba27842a0856b0b26076c1e084ab069e177c6a782db05b20ba41778a0c989f12942d58c1d80062ddc04b8b0a98370dc424240af827a0504057464b9df6192a252c4a51f06301a608c3ed18b9301e0018c5a941b0c5c00281e71cba054c05080a302ba05f402580c3020e018c01688b8894b3e0c77d8003141a322c105835d094a336a506cc03141a301a606c003177d301e0018c22941b000c072800d0016301c6f48207191207ac5068df0980f000c6414c038b562f5652b8f83171d129625285e10bd218b42c98471094e0772252c35d069612ac2528ddf03b916ae2d58aa518d63bec1648fa119362f3c5dcc2c903ce27746038f3693bb16fc2f489dc975f00e41c983508c13000c64645ab97720fa41f686090b560e5477d8c5d18ca0d3c2f483330c0627c2304c609175218242e8c5d1150118262d58395049e18245d780e5001a002c5ea8de917992f562d58395049e18245d7800d001617445dc83e515463a1454e4bb9872a181e77d8606975f16ac77d8baf17722f547c081eb14dd29961648a6497ab0e54164834f1f4217a464b8603066628025dcc3951df62ee43038f8107d207ac54f4bb9872a3dec65b4baf8ba23e145504ba587ca32122d5c395069e35cc77d800305922ebc0018395069e35cc77d82c9174a000c1998c5b0b5627d25d7cb7f1ac52e964f68d62971f000c54a4b838726326a5bfcc8d16df0fb463f49ed991a0fa464344e189a2102a186c30d0a250b7e1ae84e081c70b242f485bf0c160d3c18082da8007038c04e89ed18ba0b7c0528d4d0002318c19889f118ca3bec1648b7319be000c017898f1e9e0e1c1cd834f18d635cc7954b63839e024a4f6c09d05be27b474e44e1841e138216fc09d05be0cbc62e42df813a3bec1648cdf066a0b7c4f840e3813a038c66f8b631df60b2462e83311e8627c25b1c09d16b52bfe15f84f893db0fac63244db87da2c6a071c09d1df60b247d08b5a813b27b4071809d09b632941048bc303ce07642c58d5f1cba059464e4a3389a22d8a4f6c09d184d079616489ec82530fac65040e3813a2a62063cb47012e2e9204ec129013a136c16480e3014a081c04c80dd018e286c5e640c7840e052c1ae834d0bc217a42a18d350c5a164c0018e170162384c0ac84711c86391c09e8291018e01ac0d784fb1e4e079470840e382960b2451981e719be15042c980a31c86076c00180e315df2c6404b8b8494670394006800b179a08241e7864f19be164c6b28df1179610f42dc45cf83ea08fc22b430d86ba0c322e2c235043112b615984f8861b151c6ba85ce825329bc04e814b01ca0b24006800b061a081c519835d16de04a45898f870b8a00e41e784ad06622bfc5024129861a29bc5198b6f06ba0274103814b01ca0b240948aa1152e042c1978aa5049a2a7a094caa10252042c1f68aa4861b29bc04e814b059228cc1048a5716fe0c3454f8a970662) (q (ReplayFast.packedGroup 6 0x1e2187c4430c190c0e13182290b4d05a60398134822b05a40a840e781ce045453583871142228c60f8ba918423c545408c2718460d3c73485df0bd214ec6af8d4f0b260284051815302a20b640ec822504ce06d417682ef0af1045628783cb00160f1c08a845708ba0a0c0fa8233047a309c1818485017e174a181c3cb078e143c08a845d08ae0a0c0fa823b047a001c1b98f23120a308461482f70ef50456287800b06ea124c5898114828b00cc18d830e822b174c61340e7950205146198ba9183e079c1818351062a309428780e70492391479c873d18560c6461040e781ce14fc2c88ba91e52307a073cba9183e079c05180e70a42143c1818ba9183e079c0838351022a11540a98ba9000e0f1c0be80630822255208ac14518662ea460f81e7022a0d4418a8c250a1e0f2c00383c708b21cf42688c2b063a133a073c107089e002c12480e7111505165d48c1f03ce051429e8d570146114c0ed414586a20c5461283ed059a05146b1444f9842113c619850f06062ea460f8a8103ce1d1422a83510f1a0c5461283c7063230ac208817d04fe3cf40a982bd0ad2096c29f876b0146114e08389c6889f143c1818ba9183e2a040f387451c8a09247348c26860704541a88315184a143c1e583c708ae3084613844f063230ac2688c3307221e6208ac3510a1e307c08a82e918420c0c0ef845108a61e343c982d70ae235f2229c303047e143c2288351078e308418a8c25063230ac79e841086070f2c1818c2706a20f1c6108315184a143c60f8ba908be114c18c8c2b09a230cc1c88a9c88a70c0c227c3510f150c0e1a8850f183e2ea422983030b3a1cf2181c50f08a6113c5408351062a309460f8ba903ce1d143a58571184e0e441c981db0b22162c29f8d5f01463b440a94115984e0c0c1aa834d06a20c546128115072230cc23c8c3106060d5424482cd0a1e0f2c0a285e11ae618b46b1846d07ce137c22d8c2a822b307c18183551752001c1a883c718420c54612850f08820d2c3c687810bbe0c6c18c8d5f0f3225fc615844f08a610443db874502fa079c0a7811502ba1acc028802b0cf6006c482447986060d541a88c21062a30941668145185211e41a587810bd235d4176884f144e308a23cc50f060611e41a88c21062a30941e58145072230cc25d84d11f2630aa181c35118420c54612814505ce308c61482ed0f021ddc18183011d750d4618b857b184e27ac2e98c29001628cc05f825f01aa0b9c1a88c22946729ac60f81fd14660762589c497070602fc05e8ac78556086254ec59d0e8927ae2bd83cb0a1e124c2428c1f03fa29ac4f581d894d7307c2ce8ba893d716442de831713d528ce2c885bd13d528ae13b8d5a941b116424282811ab527ae16d8c208ba72bdc60f8c310436174c1ae875693c307ec12d82a50201271e60f800b0492093c445c10316cd188e13b81f48b3b079c540457b98420c5c613857386aa190a2b8c2490796131425184c1186515261278c328a8b07e439a450f83f2307c5d48c2f03d20d4c39f44cf82a6133c4bf4351975205dc48282f102da1ba2183cc77033230820b8c72d0dfe0fe43984149829200bc53540b183323192057c0af0a1e0b240a48623015e02c41978545177d02c60578171181602c20eec331177d05c616480af040e16740a48171177e2ddc6448a670ae634d46ab8d9303ba27b47b9824907363ce46424171859202bc2ce814906a20cc4183860b0a922d444ea857102e115261648149015e182c1f183e90a910c1e28c8a67060d152610381650bfe28ac5508aa5153a077c085c3d102150d460578bc90bfe2a7a058c0b1177d05c6017897081630cc41838cde815f0d44445835b040e16740018acd0a9214642c980b1016602bc699815903b207741168121053606bc1248263112e2d4428b81050af60e1c0b882ef138d0c1e28c830691170d6c103859d00062b342a48593016607640ee812103ce09247728387111526de0ec81e71191065e01e81968c4b0ee431249af829226ba4dac2cd19b9213e166884e911f0b3444749ad85963d222f9c4fb0be5254e1698da4822b13f408a464f806e38fa30fc0111c0915c61f183e9178e33a45e74543805e28021a8cbc50c9e187c6148207065e27ec655815b0a32337a0a5c207029615c428383510492150c1c380b30242222e0828a608c3f308c103861f13b9193e1988bbf0662308c4ee82070662187e2c981d903ce2a52075c0c71dae03aa2cec0c70a1e03ae06380eb1851031e063859c8bf713ac1cf8f3a8b3b17ec2ce8c248ba309e412c459d99222f042ff8a9688b7134425d42e382960b8a186c1e7158507961e88db681e300d44fa40c7818e03c40f283310c3a0b245898c3083cb308c078c0c705920c346578bcd0bfe2a8a063c0f1018e2ea2078c0f1018e0b24198832f03ca052c2838d35060f275461b8bc883cb00d44ea40f1977e031e16480c701e20cc40f2832f13c63dc42f4862b006a0f0c0a582c91b0e355c2ce8c2f07a230b46888c2a83cb0cc4183832f0592052c22d8a6702ca15d469a8e3d03ca364c01a895313fe0f441f189fc88b72b1c4fd8cc3195503c661182c908b6320c53381650aea38f46ba80ef069d031e07885d1018e145230ec03513c5145619882c913c63dc44ee40c785a6369406e80a5066204d421f83070a2a) (ReplayFast.packedGroup 6 0x384e0aa871891f3331c47c865e91af235c0058007048608e4122849506ea0dfc1bd80bf005a36ec70788fb0d2e0314547c20b151d383e48988f491cb24c471188e49c0b06f40da87109263244c10789308e071c0c3474dff86a2058c2274421884206926cfc20915c5315662a816d1765238e01688ca91af367c11f82430dc2125c0038239048a0dd41bf802d0d0e002c05f8d9d11ae23740f488e29bfb08246facb1f06b22c8a6cfc01504860914343800b04720dd41bf80bf1b3a1ba41738d9f16670bbc1788b32969b2cac57a81e91699377e00c86e891fb079c47e49138416081c4894c39987223826ddcab919ee30e646b816511b12ae647d8ab915be2c0e0b68b029573058c0b38209182d23ee55c816302da30e247cc01b0d29235618b8007078e05f40a6804907fa018420889788bc336ec2f088d503ce1b940b288d08bc323e448188fd11f60d6423785e09b771cd43708cf70412059448148d583ce082446a490b82ca2424176890a93df23e44f788f691eb36ec47a4dc9849e24a2663c017003a19ba5eccbd9198236ea086c26d0219330666382f105ee33025ecc8f517a60bc45ec4dbb920e05944964db781be2b6a6d6c207041229726d0c6e5003a1d426cfcd871b3a0074485892b119e23e42ff893a9b3b1b9405586f290130dbc6c98d871011364e6c98757014e1b3a6c9c0a901561b126c3cb2f16820bdc46f480986de2024374877f1afe2b9c0b188de9b07026c3574d8180ea36e26bfcafd160a0d6458047038d0e055434546a98e0601443544d7d81760dba1dec3bb077a1eba6bbc00b03f60a8c4804bb997720b82063cca5018e176c63d4d6986d20b9a06dc927179a31a455181e701ce086c58c8207018a1cd406d868e935f3d5434981a48297079c55140c7818e35dc6b440c7979a26bc1f58cb918d2039c166800b19160b9c19a835506d2280c58c8c7b194a00dc65780c70bfe052a4d7c3eb1972039c1748d6919160cd450182fb006e31ec6578927135e32926bbcc7b05da32ba6b4c2e10b82353c6b4830505ae31ea6b4c9ad01cd358e00580bd1cae03026b0c2cd1539356e1a183ad0102133432485309aab05dc3704bf987960f1c0fc823d17f1354e5388a6d14e6291c0578a76983329b453988c514f20bdc0b386e897c30bf45ed8c1911ee23e41768be098332f6c0b38bad05ee2f863c283d70f052f6e37b86f907aa1ba2340c00700520f2c1e38dd9031e0b0414381730d021e1c22c874b0df6006c46545ef8bde04e253dcbdb183207ac53d4b6597c216e45b24d4d883e13da6a5c1f112b9352662c8c7d049e2dd26a3c2790319008e011817299e7101c0c84cef802a05da568cad103ce07c46774ad195a207a45574ad3850e10140e6818e95632ac40f38cf295632ac40f48ad293c3002c4f04d4184f2040a5c1cb83194d34fe5bc839116f534e60b284ca8ee71dcc1fe87649a6f1c24025878a9a53011402387069a470f1c0c8840b1a4307340c64d1180e6107c19d4147800e017c0a38062956709240814a5b94b62a341038ab29a033c543844cff8796086c10b82ad090133de487894b041224b267ac22f07ae123a66ec1bf0105036e11e80da925f04b405e4901820209ec12d45e18bc20d32469c2890235232e46588f5120207ac46248cb91a624bc0f888ca91a707a40f388d29293252447e81e91259302e21f8d60921b0e4451a46319b0624343184bab806e302a3bccbab02ad1dde3bb8779079d336e01b8a30999303945de4cc387da0e446cf4cb585920b6c631cd4f0c01314e1f38a9c989f0f8c1e04c1d8636155a606c2c91461302e1f68ef2980f15ac3054c039bde04925f7cd3511152fae0b1815097ab144c2ba434b859e0d2a5dccd3d11150d2e405834a975f079c6b44ba18a2637f2514c1e7145101b60368d9d02ad2e5e0b18fb2971f058c0ab4b8d8846069242ec3d70bf9202e51885e89013202c42e80a91011202e05580a7101517261708a310b912dc677d8ec688f33bec23c45db9df6176a532cefb14c9093677d824c96db3bec7cf4b6b9df63aea5accefb1d3d144677d851096af3bec7c84aa99df62aa24dacefb1369213e77d884e86233bec1884a199df6286259ccefb1a8d2c4e77d8e388c073bec301488f9df6223a1facefb07e92a7677d8d4894d73bec7074a599df634e251acefb1aa528ce77d8eb2944f3bec74346059df61812282cefb0a09141e77d85068a073bec281450b9df6142a4f5cefb1b0d182e77d860a938f3bec6b146019df618021e0cefb0781222e77d8d928f273bec69f41939df6064a3c0c2ef0f011e3621f8a348f033bec70e45139df6144a2abcefb0aad1b267b780c08d8f000c61046b380062a4a349c2bd0c1b0aec0fa45ef855602fc09a45e3817e04da2e9c48509e914e62598f6e8a4f006c1ed853901050e6629385ef073116563488693001d15ee142818c8af30aa47bf45718396063229fc6c70d92003a290c0511be9143e14081f489bf0a1416381c90396009a267c2331b7511e6167851288df18b469a8d3d06b208242378e3688db0d6452c445388a6116e22d8393072a340222dcd0b072e33fa229cba1172e0e445ca444f889e2d945ac839116ad113e2ca8397072a2ff21a8c35118a62db41cb8c4c86a30d441ca839116d50d462f18b70863b101c7204319826e))) (q (q (ReplayFast.packedGroup 6 0x13a609e81410f8d0a4e12a84bc80e301c472c4009852613a41bf837b0efa13a41c1837f001200b41bd845115a60b44378844d0de21c2c0a687408527074414944e9800a1146141845089cf100c1934005800a125c23a8ad3000e139c1ba838306fe1a34344868705ce1a5401684b689cf125c23a8ad306f6135e37780c3000e0dfc016837b06ea0b9c3bd87090e7e12de0a6844c896b232c39f44af998e10aa23bc09b0e7d11d60e8817488e736b4526444d888a27bc17b82ef17ed112e0da81af104d111647b8be902ce2eb2215c8d1118e2312202c2c3023d0ffe45a88bd02ca22da149c24302e908460b18165123d07ce0bd8c55122105ee0b18165128d00160f98005087e05ec16182110fee1372108c00503e611346d2417b800a07cc1ff8da4800b07cc23184890856112c21d847508e611dc1c184af0806101425a84370826136413082c104fa0a241bd837f000a104c0bd84d7109905ee209817b0ff21ffc40187c50ff6088425b82990156075c32b8597042105ee20984450526026c0bd84e8852704fc3f287eb0fce1f7c1a084fb07720ebc1498dbe82f7104c04d817b10fa139c42f417b813608ac1d7804b02f63782222c83310f21fa443b886110d20ebc025822b0136075c6f08aaf05ee2a9a002c28904c213140028833109a207c3ff87e9045205342224005851209f413084c5000a135e3e988490fea20fc429884702820ebc14c84fb07721552002c0050ff2200c3f787c50ff612dc14c84fb0282194c3f881b5060500163e584d7103a208c3e4881b075e012c27d83b90136001226bc13f036a08a40a684450fd618943ec44458136135c53f8a7914fa29cc22286290b7a35d47b5834f1e2e0e2406847cb9c4a13a43e64555868236fa274c82b1072139e25b85551c8d135e53b8acb03d22ab225bc29909d10b564bd82d5134d12d616184d88897112c3fb84af88720b0c26b444b889a0f3a1dac1d7131d07ce44681f30932112c1e741f3911a131424482c50582087c122823f048608e421c84370806101420983cf08960dfc1ba837b09b212dc24d84af096a20bc1da84e710a6208c43181b5029a1fac43681d7051a226c72b81f301ba026c469880289cf05043ee87d70f961f8c0a681d711310ed63e883b50f9e139c3ea846b113e22ba3eac1410fb1139e13583b909ce06d431288570a3f13ec1498eb10605139e27d87d509ce196432d8df9035a147c40e83a71041147e27d851f06823b8c40647d585260a6440b47cf877213ec3f084e70cb21f543e7881510220e9c1a0851e8fab05043e947cf836a0ee43f084e70cb613ec6fc82650f9e00743ea47e185260a6441d47d5877213ec27386570cb6153c6fc80cf04ca02ac41d43b589f6207c0da87e110aa212c3ea8843076a0e9c1a08141052609942d847e184d606d40a687e110b221943ed8293076a050471047e189f60a64418886f10ce1f841da83a7068205042d8483183ae2f745eb834d1d8211123e8c87709f60ee4418883d1082203c3e8829904ca06d40a08da69063206c13581b510b61f940a08624905f20e4417883310620ee427d834110561f3441a829908d605041d38dbe911b11341ff82c50931114611f845103ed220e14f84e4910307c470181651f5e18aa2b9c0331ac10fce1e38883123a245c1f98315062e15cc1738e8087e724741e383f311022d64493488385d224741f98917059e2d6449388811e9e0c54490831705ae353c4558a6b12320cbc4914881870e0e6c4738e371b0a24621f9c91d122a23cc0738925122e07a401e8881110627742b5859302a605440ec81db07e606d40b0820304ca22325acc43f05a60f3c48e80e7122e3a1c473891f1d0233a419783311242248c5ac88c29d0f10fc16983cf1c6e3a0648c88f301ce247c0bb82fd02ca39ee17686e89cf3180c4ee4e37887a0b4c1e780e711e638dc19783311246230c01a8957123d2b5621e83d115a938de167891c96b30b3c0cc8a58930f0b2c1e0490d930e248a2fac5f51c0522ae2db8d3d1c6d2296455809f813e2292448c25f05cd0c061f6890c813f224404f853d0b760b6c18b809f0a76177c2a08b59069e0c041c38315114d39d6474892d01d623825dcc2ed1771399e7168d449ccb0e541cb8c8e9caf098c0eb8ed30b360942723c225015603326f3c4f90ab30d9c19e44cf84ee133a088c09b04da379c2ac811098370dec60d480b90160d3271dc393069e00e4167880a937f07ac4df8e4292ef07644bb8cac9b9b0414080827b023d284603a8a10974708cc10c82bb03ed29061788a411b9923a647482ed1c7523a64748ba29c3b040470e81029c8b0b0c16281f6947f0da451f4ccb999610022fac5f50c01390615981369c2f0ee470b45f18be20a441dd80a90a9615740934e3f89d6109a71ec0731ed9388627d82630952369a084c42f00360f640844a8f80323882524cdad151e292271cc2091cbd37b6169839c877f10b46f68cdc856f14cc28e854f077e0adc0674e2783a210da1ffc3ff08713896414809b0f99388e0538e21844a033a70fc11f0586025270ec2a50275386e05b81369b17362c6eb4e1980223774142805e9c2f11ac2724cdd86923372513c0a9019d238e1a3822b1bc5235e1c88a26892f090c11c824511ae1a3c1bf8da1047e08e446b8735048a125c003824311c5) (ReplayFast.packedGroup 6 0x2c1c07481b5015a13b410b875701c21da436781d70e86049c06f850f0d61049e07481b5015a13b410b80e10ed21d5c0eb874300162b6428780fe81d3086c3ab80e90f56049c133826f81ce082458c426781d21eac58381278436049a080c0a7020103a607486cf04361d5c05386d90d3103a60da80e10ed21b3c056800b01d212c4133826f0a1e03fc6db86b084df1eb424483cb078e09bc3a1426784361d5c3b486cf0016075c3a1850f01fe1ac406f81bc81d3086c3ab87690d9e002c3d3810501d203b40decad704122b720dac6cf01c21da414880ad0796001c15e82c50582125c3d581b50d320ea43a1823304761d5c6c984850de606f41db826704ca1ac4386818d00a2009c6dd41bd835e06f439384210f510ede27f8ab91bc90ea60da8699092e1eac27f82c5057a1b3c0708769052202b413183a9043608d423184eb0de6069439381af1b820f5c21b87a88753077c0da8699092e1eac0708769015a0f2c1e387571b2612140eb80e909621eb4137c4591e0106d624b87ab01c21da405683cb078e08dc11e8757090a1d0c0eb80e909621eb422c8443165230ec1078cf881d31da4367800b0f4e04140768b9115b6083c5b440e181c202b415384b90f4e12cc3d683a907960f1c24d80e701d206d43d5827b0eae3d8410b8235099e087c379874308b209bc69c8bca84f7039c1e581fd040e083c2428c68836b125c10b81279b2604061c1869881d3039c07080ad09661eb41e580e90eae364c103820f0d3231a41c1848481d3086c7b0847b099e1eac221874281c31b3c05682a709721e9c07083b709661eb41d4800b0492126c5878b0715c22b6408080e90f5a19741e583c7162e049c3ab821b08f62832093cae1160e039c1e581fd052e08240938b191baa157c242864909122c442638165085229ac2d783dc81c30374070825904f61ac2074c8451ab902b631180e90f5e0a7c05687f7077a06d4005849b01ce08243ab821b014a02f411b842f04321da415d86bb0e86098c3f480dd01be046c35846bb846e183410c40e9815a188c0da800b0936200410d80bd046e10bc10c828b05760e0c00580bd01d202941de880d0d7607d43a682630fd2037408d46bb901a002c07f880301be1aec23286b6901b1dd4232877090072ddc1ac8b7a8b3316642d348018fee02b407382090ffe1f0c1bd87548ffb1ff40f381e915811ff64e28a748e9b1d3423287488fef02b43fb87fd06b2317a3fec7f7015a188c0da87fd04361ffc3e183830fbe2c1a3ffc46508d21d823e1c7c308d61d7a3fec00b017a03a462d47f78f5e02b40da87ef04361d5c23387ab06f61e523f7c00b017a1b661be8794829700dc62e40ad836a31a40da800b0db202b40a587ef04361d520a5c00b036a052a3fac2cf08f239c20a5c1fd01822c64063c20701cd02b60da800b0db2188c06381fd018202b43fb8768815b075c58c80a7015a1a643a1838317f103a61c082e6818f0f2c26186d90c4606d465282cf0ece031c64c839b170a03a45e6814b17411b6631181b500161b643fa80c10ff91fd60da800b0fea086a3f7c7ef01811ff63ab8b1906fa1f7a3fdc0c71406326419887f9994a0d6c64546d98c4606d400581fd01821b623fbc0ad16311b6658c80a7015a0df434c4623836a126c36786d90fee086c362829908d6385c32b854f0ff21fec3fe86851b26089472380cf160a2bd40b181e70d7a1b0c11d86228ffb0df436647fb8d9e086c362846b18d11fe636786d9036a1fdc10d86c508d61b341e584bd0ff2364c1be86848ff3002c003853f04361b1459581d70d8611540fc47f78d9a002c3fac37d01791fc656984268fdf382421747eb83ce2a620dac1b50d9a0dec41241b5904a125c1e58487001606d415483038fd6085a0dac1b5104a125c1e5848700160e0c1bd80bd1ec205d437741b5904a0f2c24384970fe2029410b82a105161fbc412815d077a04f4228846309360dec3d284fb1106194c0da81af0ece0c0c39f47f1904a0574005800706fe0e0c1bd80bd005a30e43bd801d0d2d00260048e3e80b7102402d8190836b1c6436f87f1037a06d43968ad30dfd1fc638e83030dbd1fa6093855f0b36094a07dc0fb0fd10ff61fd83fd0f791cc65588a7a8e431cc439044b78dee1e0c38884b70e8d1cc636f87190dfe199c46a87308fdf20941e584bd090e0a8424b821700161fae1c180bc8fd309ec12c47e78a0213fc3dd47e5889a1f940b68163187d1f963f1893485630ac415184bc8fc7242c4f745cf8b9e27a23f0c2a501fa04e2217c2a1043108b600e822d07b210bc49f88ed125a24d431080eb0aa6033a034c06914711f7e09083551b2602b43474277839a10da11fc4d107a210f422b8ad5047e3cf413b47dd8542085a3bec35d041e1d5a2e7c9cf13ca270c07589e6885710ac3be8a6e84ef1f7456a84d1087a12f413b83d10b9d1f761e884d1081a10f422b8493083e2bfc21b47d9803a1f5e222893502ca24223eacf530fa7374406647d1802236c23e7c2d503d607a44ac47cd88f63bf23e5c37f05cd1f261648bb882df0f640b747c7810e0c623e2c2af02751df60b1816d1511165e528859714b91c2e0b68ad08de32bcc57181eb148d1896039813a84e709cc41b826b10a109ce139826f1051165e1ac8a528aab15543fe83b110f515561d683af1001)) (q (ReplayFast.packedGroup 6 0x37c34386db0dc22f6c37486630372006447189ef03ce24b206fc007005a23e41f940c985820b140c78497015a0f2c00383c7037e037c11980c901fa137422e8379005a1c0421c805d0d4a23e4196804907fd032606f8233037e0b1405683fb0192107c21a40c98c4a0de439f849705821374162818f043e001c3988eb90cca10ac00a802700e638f40488f07014a00f406e874b019215346cb810d0d6e1ad435c844310b91d2e34d868907f21a7a312c2c109ba001c162818f005a10e418787010c4a23e4465470180e638a2187c497043e1be437086a10df62f6c75c830e87f702b406f8233037e0b04162818f092e0af41e58007078e116422e83fd06f204e40168073087201741968049133622e447c83fb0dd9132e24b821f0d5e1e8c3d083b10886132a332cd830d2d1896003805d0e021a9c37087470e9619a402283f90cc914e646580c50855037e0df8007001602fc15e80ad027601cc01382c1058a063c02e8065092e091c1e58485078e126c0fc853901fa115c27c8379083e0cb433b804901be1eb43764539837e125c003800b017e0af4056813b00e6009c2f183cb090a14e43d780da837f0af4056800b046a02fc31281be85ab1d0c39a82598b5e17f20dfc007001608ec11a80bf0796125c242815d05820b140c780ad00ba0cb402481bf0f5e26a44be898d12d6258c1038a28837f0f2c1e3849b1c82037429c81bf08b21f3c16a8d4b12e503f616082bd079612f425d80fd04b105ee0f9817b1766059c60a47078fee234a025c2c303490126024804b0e0d13861e384e08fef0f2c07b80f509851c5e03b81a68e231e243c184170e3d1bfe38b8711082e1bfa3e1c2ab1ca91ebe3d787c30f551fa60f987e88fdf002c05f83cb09021be43438bdb0f5e36745a547e997c230523d7c7ff0f5e119c3ab47df855617123eac7d50f760f643c247d587ae0f6c3c146ad91f2247a352c3cb09021bf437c86630de61a1c5ed86e908ca00644a5417b91fe05ec48846619ba619c21fec00b096212cc08143fb8dee0fec36d404b8092012c3524049809201141fe40498cc2012435645018dee1b9437386e10a023d6a3b2c2ef02c63122338c3cb01ee1d921fec04b0ce1037e0ae8007005619941fb882d01be19c21fbc3fd07ed19964c5897902c622fa025cd29009619923d6c6a10df61b6c6948275036e0ff46ad4023839e008a3c7c3cb078e1c143bb86ab1da21e1a3bec3db123d1cf6003873c8ecb03d4260473d84821c56014817687ef1c441fb87148de302ac2ae45cb8b96124235dc5fd085e1aec36c875f0de21d7233bc00b017e19dc33586630cbe02ac217416f8ea61e3c3b2816f0e7914e600585390962040a0dfc74b0e7a1c0476886a682df14041468e5682ab0f6c62b401b837e0554111801b02dd1d361018f4a8de30f5c62b8c1702c60efa36ac0ad014a3db403282b304320b0c0ba86d504f61d5a36cc20717be059467846d5814a17f435d87fa8d9b335c1ad8cea8d7702943be83610b5e2fd468d81650dc91ac657e8ae702ca2d022afc49708e90f765db816d18ad037e00d83fe815b037c1e5800b07ba0304056855f05ce0e0c242865d836a17f42d7837d0ea906d61e58383090a0b9c1be87f9165606d457a462385de1ba20dac59717f206d22fecd7f0bfa312c1ad8c508bfb0d741b08c468b5f08241078df48abf0e04056455d9afe37f458c454b839e05ca25ccb4904122c8a056c0df07ba108400580c1079602b424b84b918360dfc2a28177085e1bba25cc4970842002c060837f05ce35fc2a28177085e12e43748cc111b915160038b5e897305dc21786e50d0e1ba4472820910120bbc59d40ad81be0f74210800b01820f2c24284b9015a05dc37286f908d22c62056c0e707960f7424280df0842002c0608b19002a12e41e583dd090a037c210800b018202b42a582fb1bea0824362868f0ebe1b941dd8231144e00946f785448a970f7425c854b01be108400580c1015a001c173802d0052073c0ba823b1bea0824347875f0ea21cd40f381e90bfa0f543ae841f086d152e00a83cb090a037c210800b018202b457a8ae304121b14347875f0dca0eec1188a270a9615742a2802505ce373c57545458d8a19ac78e8eff0e3512e61e583dd090a037c210800b0182001c0ae842f005a12e4570800b018210842178015079612140b2816116962c9410486c50d1e1d7c51385530c7a124422081e90a8912e600583dd0182037c17d8d7e885f30e42af842e88431f7c6c9868487bb037c056800b07ba0b1410f8497046a08cc11b80bd0436118c2758007086e108425c802d06f2143c36680a90d2d143e1e383cb08ba1cfc3d0879d0de20f5c56844b98a1e12e22afc1631605143e10880e6898f1b04054868a897310bc26380a90dae12e436a44c78d3a1a6c25cc3d7178910be61c8adf02ce2bb2210c6bd0d0e02a457086870dc21be42108bdb06f21bba210cb2503ce1f521eec0ad055a002c10b8219017a11ec1c0837d01aa0b9c1decbf9076f05dc1d4c6ef04cf099c226877a84cf10ac1e383cb08ba099c39d870b1195099e5ec81b583ce1cfa093c77b0e7e1bbc2268a5f17b1037e3f780de8203039c0bb86f301d30844070c8f302ce2f12058c0b101cd037e36780ad079606d407484ed042e1d5c242810101bd02c605889f081bf) (ReplayFast.packedGroup 6 0x36c1738f1505f60e041bf817705aa0cae287873e85ab0f2c1e382d481b7001406d838106fe0de412842d583f207d4269845684a30324056827b0262085c1fd40db819202b4002827b0262085c00380730796094401480db0202306c249817703f2135c34b40db84a2001c00280ad04f601cc02e80c900162b1c06d837b0656040c12a81f505720124196823f09310ae6003802900ba0ae43aa82d50cca29244ae432b800e02b4002827b00e6036c1bd80c9158e0944014805d070e0e6c194804905720cac4c08754865725a46c2896684f7002c19c839b1c39036e056827b01922b1c3d78251000e00a406d42b98ff225ac46080c512c509ee1288385015a0324563800501ba001c1e3849b05660ff47b68e3d09f201740148333083e0f340b9840d058e19dc19586d50f1e012445980190ff109461c1822f819a040606483cb104a13b410b8484819b0df406480ad158e0402002c0c9015a0f2c1e387f70ce21ffc002838307020df40fa82e708ba1374066822e836b06d43ca422f87960e0c05682b30192085c242838106fa0b9c080c65d0f290336096833919d2047a002c0ad0fee0acc06487ff058e06ac07a80f701ba002c24d800506fe0de413d8f6d1012029405f82dd05f6340410c817708c613ac38b822f0e461d9c132828f019a094c08087b50b420ecc1b240cd84ca0a3c11884ff028206ac15c85a91bf2154c2cd863f019a094424681eb1eaa1572117c69d0d161a4434384ff051e099411788a50b3109ee002837906fe02b43fb82b301921ffc16381ab01ea03741e5849b025a01cc10b848509f20cd420f87ab0fce200c378827b0d311bc611887550de21c343b48265051a166213dc3cb090a09ec34747f98d321a3c3fc85fc9007050c4084005815a1fdc15980c90ffe0b1c33880f501ee001c1738809025a01cc10b8029079a0e142288004879b0acc1e58c1b09f2107c4014005879a0e1408f8ead000a02b415980c9058e200e0bb88029023050432f4809819202b4005833d1eda302c56380be900701cc03b81d4900308fc0fc47ff851219c23fdc3cb15a607346f584bc8ff316bc4b5820713511f3e10386cc8f570f2c24287ab0ebe09ee2fe85af04f62c621fdc3cb090a0fea3d6cf55086d1ea60cc80e68f330de41eb855c8e171b8475c87308e0315140bb812783f2049a23bc66508ee1a3235cc46307061f0c3d740c981920e0435c46bb8092268235cc0c90d72036424b82e7047a0df413346b98192090437982370dca125c37c846901ae06d20dcc60f01a323e43318ddf0d0d032624b80d1015a0af400582c10bc608d40dc8007005a0b9c06482330a36046c307825d0d721a1c37086e90d421ff404d82f115a2306235cc42b0d6a1a5439d809b0d551ad600e844d0e161a32307c8cb0e921b843be873a84bb330447d86e88373125c06480d1015a0af400585e30466146c11a8139000e0de403980270c4a157207ec333073d034606480fd01a20de411f40d183f203f41bc873f0192183c67481b901fa02b412e8007078e03443fb86b500c2344420746b5800e0de402980270c4b232c1d8c6970dde005c33940d18c1e03240dc80fd015a097400380dd00ba018c03983790cca125c10f82c501260f5c00a840304e61e8c34b86af07620342307c0c9037203f40568497048e09741bc82c1058a0f2c1e3811f0e7e1994088832908220ff4240821b025a024402483ab8f9e2572088c37901ba0e6c37783790cca1a5c38486af0f3205341d58d53014a0442287c66508561bba12ec2c1058a063407e80ad092e06e41238379043e126c12e821b08c620942ae86970dde1e8428786710f461abc221860e8a1f001c1fe8ad300a2009c29c850e8abb0de439f425d81fa125c0dc837904ba14d639f83d78dde1e843ce83d715a22f1212ec0ad025a029416082c5031a03f41bc80dd01920fbc0038ad3080e19c42aa825d002a1a5c24b821f019e1534324873f02221adc29a86b881fb032424b800b01fa02fc119855d070903f624b80c9070a03f411986248d4b001c01686870dc21ba45ed866300322522312c4970abb0d4c28dc3cb078e134422c40fd819206e424b824703f2134405680fd1eda0af41e5848509f2104c03283c7000e00b41f782c1058a38f420f8677081a063401e86150f520fcc37b40fd892e06e406480ad079603f424084d1043607e412341b98192125c0568235047606e407e87f70f5e13441a984b7801602fc1e584850f2a1a5c3aa80ab160a11cc5a684770d4d06e60058235017e0f2c24b8485057a02b427c8f6d066a06e41bc83fb8d2e1e543788754837302b411a800b017e3db4039873c81930b1406481b9086a107c056870701f906e606482c1015a06e426e8671023506e606482bd015a002c0dc823507f61fdc2f143fb878e0f2c24b823b08ba002c11a80bf058202b47b68379023e3ab40bb41b98882032416082c5031e125c15e80ad0796002c0dc8233090a02fc08d87f701ea13e47b6833507f61a1c37286f31b3a15721fdc2bd0796125c24284f90fce087c70283f30f561a643ab87690e1a06fc248814104ca0a3428d43f3801602fc7b68065066a104c1e58485000e38f401386bb0ced06fe3d583d70f5106e61e383cb092e117406482c1058a063c05680071e2a0de408f802d0e0200f403084b7064e))))) (q (q (q (ReplayFast.packedGroup 6 0x198c5ed86a10032011445e4169800e00a409bc8f902031f5448f40fd800e00a41e38177000a102c270840f09aa063472286a508560dc406440df86e60012066c6610231032633284770d4d02e60028373000a02e410d82ab042e08dc0038233046a3c8c23e80ad878e0f2c1b8836700b71174133810d0dc1001605680c900b60e0c1bf837b000a0b9c045c2ab02220862002c08b000a02b41e5800b0bde02fc7208b890666250a02dc0ad0192022c2928ac70016037c066838106f2097c02d83fa81bf02b4064808b0a4a2b1c00283cb00160f1c06f84d31c9607d422e837d0bde02fc1998e411285037e1e5800b078e115c22c837d03ea0aec2f140cd8116001405683cb019a037c25e84c101fa3c1a06fc0cd03f20b9c05680c90116149456380050796002c00383c7054a2e2451e85d10272178c06a833300e60df40bb839f00ba12ec1948267083e104438540cd800a02b406682a50fd903360fc82e7015a03240458525158e0d4c1c280cd01aa05dc307826704ba1b9437381d70dc1026e3fe8cd50b9a2f4a045c3cb015a032406f8101026e0b9c1bf848107023c5416a855d0116026a09fc2310fa63c6209bc0ad026e0acc00283cb0192037c080800b02d2121470d8f07027e022c34e809b0d2a05bc0bb868708560f6c0ef88fb03ce11320efc8fd11e905be00381be81370de434b408b815a0acc00283cb0192037c080800b02d2121470d8f0700ca118c05280070456026c1c2816f03be005401380cf0116154c21b863d0f3a1e8467a86ee83bf032400280df014a02b40808f0700ca002c0b482b30796121470d809b070a05bc0ef83c708ba232c03983b082df389c0bb822b002a009406785510a3a1e7466e867281370acc1e58101001605a42428e1b1e0e02940038379013606fc0bb409b88c60f2c00383c7005a05bc374842b01361aac4698a0d06a505be0ef83cb078e08bc00e842b119605bc04d845911a61ada117c6f902de0064039866282df08ac46580cf0882154c31e8f18827f02b409b82b3000a0f2c06480df0202002c0b484851c36118c052816f06f204fc3a4868d0e7608c411680cf0aa618f424783db0a8a3552116c015003a0064370854b0cd104fe1bc80ad056600141e5849b0192037c080800b02d2121470d8f0708c602940038f3d03ea28ac0fc8f55135e09841408283088208bc01687ad0fce04fc12887850e261be43dd87c107f208b2128c1411e3208c431a863d0c7e19242a980cf04a23ae40b8801d08961d8c1478df884a313243c387bd045a1bea09fc69d0d161a5434186870d361a443a5813f068a0a3c2f5422f800e05cc0dfc073005105be16a873e82d30acc1c1847b0bc504de05680c901be04041e58487104a02dc1bf837b0223124c380410d82ee07e4465877b0d6a1bba080c00b158e02fc12f88910706002206fc0ad000a2e241e58e41097a04dc15d82bf0556130c02d8169180a037c2438707000e017c0c686ba81bf39041e58487000e1ae43d7837f06f6114408d820d031a012415c40db9712250a02dc3cb015a00147208b89098604d4198839e800b02b400280db0fee19c402d82b30802037c096810d066e13e4173837f0201043605680db0fee0acc06480df025a085c0328005050a0b1c0e481cb035619c4569805b01ea0374003849b066a366c086838306fe0dec22884df100605bc33b811f068600f4040851d0a021e5447c85fd0bc223d2086c0ad01b61fdc15980c901be04b410b8d9b00ca001414282c70392072c0d5867100b62b4c07a80dd0796001c1e3849b021a13440c8803d1e7a39dc22e84df100619dc1bc816f0686020428e850107e610bc47c8757037e24c4487410d85660a1426e8189023d037e05680db0ce2001402d84010fee0acc064800b1eda0ce419d889109d6086206dc005019202b41e5800b078e036c06f837f06f23cf422e810d0222149456380bf096e3db43d74111821a037c1bc83c707960dfc06480051e7a117419e833b05f610040bb831d0f31043606f8379078e0f2c1bf80c9000a036c79e845d015a04c409682170202094425b833509f21eba06fc0db000a0324056800705ce04341bd8111020209ec563813100e600a46e1822f09f20cdc75787fb080210243f780df032108be05682e701b604341bd811104f601dc03980c902022b1c00283cb078e08bc1fe841f065a3cf422c432d800e00a46e18da30d4a0fcc21786990a721d0a117c7fb084d044606480ad001604bc09680bf067a149410c410d85ce036c00280c9015a0f2c0058385021a04bc09680bf1eba0cf419c821908020e6c27584931c7e101c715410d8192001400380db1e7a0e1417380ad04f601cc0148dc3021a124c196410d8192036c1c28499000a032406d8007015a0b9c13d80730052370c098821700ca3cf406e83cb078e08fc22f867703220a1c01e877b058e0d1c0d580810a62365c39f86650856043435040db800a032479e838105ce0e0c117837d07060e0406a83b6800b036c0888005070609561c0800986fa03541de4005800a002c05680db025a044419c839b0206095419e812f0192001c05f82190a4a1e34004837f06f6124c2288f590af200a4196c6250e7d044605680db025a04bc00280c900160b9c78a889105f60e041bf817704320b54292873f02220cea06dc0050192) (q (ReplayFast.packedGroup 6 0x141e5833b0ab20c4c19284f91c5502061b88377000e07e4064837506aa3c8c056842b0dca073452d4055800a0dcc0028371001601140668007028e00b42a28235017603ec0e582c1031e08ec10f808100a201541e3816f002a05f4002835507961174064819114b60734241823f09d610dc205423f8796001c0a380cd005a151411a808101f6014402a83c702de00141aa800b008a02ec11d80c902fa005410f819108ba296c0e68367010e36e45698e3f067907365248ab5155e29c4526857f1505064601e86a90ea61a3c39a83af04da37820a3c08101f6014402a800506e20dd41bb81770dde10ac064816903f2051c56984e081f70114002800706ea0ddc1b9802901f606440ca807902ee09dc034c06903e61ea44fd4191800a0dcc003837700520dd40bb80d1123e07cc003808107962b4c0e68439083e101c25d84bd1de2017a07dc00506e6001c1bb802906ea064411f817701a203ec487423f800e00a413980d1047e243a139c0070e2906460c88004847f06dc0e0843703e71f545ed40fb81f606dc21187d4836f1c7c39783db0dbd06461b9837706ea0644003802902ee001c01480d1123e23cc0b2827717b506461b9800706ee00a41ba817701a2247c07d821111e503ee36f842317b5037e75b84e30dae119c36240cb879612ec07d84bc8103020406581910812037c203800506e20dd40b48101800e00141bb802906ea0402040c1cb0ae215ec13f80808203146c0bb86a501a20402040c1910196101c002837106ea0ddc1b9823f019206dc7a28080836f001c2a28029058215c2065c191000a032c56981cd1a4615ec13f837106ee08fc087c0c901fb09d454840cb83220f1c2058287036e00141ba837706e6047c07e4069800e00ac03487d503e63052034c0790d7a198c36f8bdb00d102e6022800b096612c408240718aaa032434b80cb0a9a365c08786ae808b0c7413987e1008a00141e58007065a02e409a807102723c1c1b482bb097a046c602833d0fe2018a05cc007000a011418e832d04e60e6c07b833b06720da471e80b90f8a109c56984e700c509ce18e8045000a0f2c00583c7054a0dcc1b8837506ee0d0c70e827306d2024c7aa845d021a1cfa1a1c007000a011418e832d054a1fdc0298e3d062a09f61b4833884e7001c0028045063a0cb4046827306ee3c8c1ba8371054a0f2c00583c71c3a040c1b4827d1bd60ce411d8f4f08ba1372139c007000a011418e832d06e20a941e5837506e6126c75784c10ce20acc71e8deb02d20dac1b484f90672107c18a80550ef61e74139873f0f420f54265432d86ee024404781cf1e450a9618e83cb02723c1c15284c2863b01cc02242b98e06039a13dc0c904eb29bc52f873e836f0a1c2b84045808a03361bb800481733abc1e58e41171212f2022c005008a03340db8375017106de140811b03f2115433840b9800e037c014817701a206dc48a8045019a0a0406f80b903ea001c0148177000a0d54162821f1bb210e46fb8061062e09d434386e50df22f6c115890e84eb1f5449a8643127d06de40080cc8357001c569840300c1033602280df000e00a405c800507960f1c0d58289036e1fdc1598251019a0dd422e84dd19d209d42758177048e0b1c0c484311dfe075213ac4ad06ce0cda138ce130e6906de02288d30357011406f80050ce20dc40038029000a0f2c1e3845f02360b0c160817306ea06e2022c0df000e00141e583c7008a017c02e81b70356094422f8271039a101c21c427181920422128c371000906ae0db8007008a017402f803d01be02e40028ad3050e10240c781ab03920dc40038029019210ac34386e50dee1ba43318225068a378a0dbc007008a017402f80df036e131422884091eaa1a020b4c3cb078e05a20dbc00507960f1c1b8837502d3115c0fc4045808a07e402280df008e06dc2288169045f3d5421c41b7800a0f2c1e3837506e2115a0c6c37502d104261ba8108822705dc1234045800a0dc402280df0192001c01484af000e00a40bb8112826f07a44034113800e00a428786e08213001c014808182ee10ac3524047800a0dc411f4045808e037c0038029100602e424d868f0d2a197c34180450d1206441f780810d1a08841368109031a351c16084d50d2205cc34f828d0d0e13f42f681bb1c9d04260d581c903820734343870302121a6a040c27f1eaa0632022c6950cbe0d1c34180070052200c0228081026e1a1c47c8223022504de11d8f5502e5020632f8683008a06dc34a8347000e00a4401868d026e23e4343822f02e60af416084970272392c34e80650d2213fc040851d1eb508be1618e4b076a1a42023c04702df0dd4002411390fe044a09bc915116a079c458404781ba037c00380290172126c09b816f02ee011a115c2070412156a023c0070052200c37c86e50dd21a1c33186a109fe08c400c834702261b6c0238190822709c40db8045010a22dc3a688ba808f0fbc56984070df61bb41d682750bda011c089416f826e037c003802907960f1c47c83ff02de08ac1ed86ab0cde011c022877719e61c12115c67f0d6e011c022879119e61c4a0b7c0df000e00a4356413781be001c01480b902d20fbc09b8007005205dc37286e90d0e198c5ed86f7003234c4487892d0c42081c2a98a8e82d3001c0148177032205a437486870db6) (ReplayFast.packedGroup 6 0xa7e1668513109d0a6e0728c708513039462c428781ca2a4a140c2cd07ce182a13fc0e5003e31b213bc0e5184109d65f6832f17c909b64f5853d1959095e0728c7284a300dc2894247860e27ca11fc00505a20792117c03513f107166398c6f02ca0cc473e89f2838307040e28e60844b05b40a8420b82820ada0fbc2cb0b9103f61a980fc837b083c36c41ab835606f20efc3e71d4907361f688d6838f0d1c29341ab814a16920c6c2cb189d05be1698de8827b071c5c64113812e24ba080c2cd07e902461658b6c8113025c05e4025804a2d8a034c2cf101501560018c6e808b0abc15480ba800b0f1c00383cb000a0d54034837106ea0ddc1b9845d008a06544d78f550d260b542128423034608ec6c08233090607cc19a8f2301a2252c487892d1d1a24ea022c069079600141ba83c706e2115c269845d06e60ddc02281f50e3e1a2c003823b1e461b7c0db801d123d011603483cb000a0dd41e3837108ae134c22e8045047607d2023c22504621d7a022c045000a0ddc1b9837500aa001c791808906ce0da4680821b012207cc02381010d7a1a1c37280a71621040648f81ad000a0dcc1bb8375008a05ec05c801d022502e610d868502021a3a023c091000a001c1bb8375078e0f2c034837108ae01540238373065e0cd421383270172234c031832d0319042608086ca812300141ba83c7079601a41b8845d008e08ba044c00506ea01a40238377008a002c0488109087204f40448d7c827b0b1415f800506ea3d8452a8218821300141ba83c7079601a41b8845d06ee011400584271c7e13bc1b780bb04660862048c00506ea0f1c1b9804506ee024403483cb06e2115c02a8047088210cc3f381f3027a1af436d86e90df21a1c37b829b035a08c424883450c7e172c6fc8e7304ca042209ec00b000a0dd41b983c700d20154023843303e6001c1bb8f2307960dc422b80450fd204f437f87050d123c3c05c80bb02dd04f60d7800506ea0dcc0f9800706ee3c8c08987e5021e3a02089c00506ea1f9c0228377012201a41e583c706e2115c1b984410d961e0c3c286950536105c11884910f1218fc2598df904ca1d8a087c7e50eca1132065c1f508b9020617782ed077d01a60fc800506e2020400a80690e7d024609e81410d0902060bb808080d3002c022800506ee01a406584eb010213bc2e280bb02260dc41b98055000e232c01481cf03f203241e3836f083e0cd4048817500a60b0420784dd01bf1cc41fb878a8197044c0fc800506e20ddc064837500d2104c02a80450016126c087811f09d207340ef80bb0e7e0dbc19a81f7057a087c6dc80cb084e13740d58df3002a340413587a501be0a7414f86c081bf13ec06f86570cb6153c6fc81ad0d821c6c711868a83ef00141bb837302aa02020efc1cd0102171415f811c839b00141ba808100d2295404481919ec20472087c2bb021d05562a28176823b08d40ba4113800a0dc407ec1f901f902060fc8080821312cc3734101885e383c05388fb0d3a1a54105820702a902060028373000a001c040810103a600ac1b8837701a212d2080c00506e21cfc1ba83d6810300141bb808081130f2c4ed4081820204240228069000a022412882c706ea0204087841f0a69043e14480ca8213125c1234089820201a400284ef02120dc40444109800e00b41e5837503e6109c50884830212034435281df19ee1cd2044c06909de0aec02281010112046c12b8423056904060028371000e00141bb802d06ea1bbc002826706ce0da410d4089800e00b4195406980aa0014003806901123c3c08782bd058a08d411b810101963c8c1b88373019210ac21b830e8203043c1628069046e08d4160800501120dd402a83c709ba04040c88005000e0dcc0168095064a02b419b8d690435040608782c109ba01a400280890226100c1b981008227043c1628055078e0642087c00500d23c3c08782bf019a3d82087c113079601a416382a1097a137426182a90112001402a8045078e043c08d811f073604740c8c437081d04760298e6a821f0dc41bb810e822701a400282bb042e03361b58218811300141e58e4504662e8c26781f708fe0a0c25e406980aa001c066806900c6022419d8401000a046c46982bb1bce032a044c005000e0154066806906ee0dd403183731d5a022415d8281051205dc06580ad09f10226034800506e6001c02a80cd00c20ddc7568089023a0b1c0fc811282df00743ec8e75127d044e002837706ea044a08ec069000a0dcc0038055019a01841bb8ead01120474005804501760dc403183c7057a07dc0bb811b1bd610dc15a82b9081e02e4385842f0a721cfa08ec075034d01a60348005019a01541b8837703f203244ad8d370d5d0206005837701760202034c06902ee01a4003811d0009051e38f872f07aa1cb208ec37306ee00a40e781750582047a034c005000e01a407dc3771e4501a60028375000a387c066837300aa01141e3840501f601e408e828105121c84208843500d104760668045023a100473540fb819a01541e583c71dc6069420782bb09ba0ac2066c045001603ec066811906520c4c6e640cd81f6002c022800506ee02ec1ba837106e6001c0298029019a0b540bb80d1015a232c36187350dc21a340538dba819b011415e82c51e5e033207dc00506ee0dc40fc810e819b))) (q (q (ReplayFast.packedGroup 6 0x13cc10d87af07a603342ca8d93163103360d38045060a10c420287a907fd0116182800b076e0c140058045017604e415e82bb029a0f2c1e381f502360dc41ba845d04f501161b98045060a10d41e58007078e0da41b5837106ea0cf421380cd058a08cc11a845d1c52009c0dc40cd800a0e841ba8371078e0dcc0fe8355060a0f2c10c82bb057e0334714815d03ea11741de8d0501cd033610f8315060a001c014817301a210e47a78403023205a406483c2808b0c140058db9008a04e405e80cd0175087e182800b01ce087c13e83b6843f087c19d814d040e0e8c1fa875b07f6086a054c769015214fa1fdc3cb06720d9c3e58480843f0c1421a821f067710c41fd421f87460ce478a80e70676107c0a68005040e087c76783df87ea1d6a10fc3cb060a10d4783814d000a07ec1e382e707be0dfc17d817719fe0b0410f823308ba046c1eb85a301921a3439c87430be21b0a1f9c0d1077f07cc48f430587e6111c1df8315062e0ddc1c082e716ee2dd418280d51e0a239a223c00503f60e8c1fc83f3000a35240028b7916a22e1c1f6864f14c511061fa872a87e7053400281fb08820e8c1f9876b049e326c71d8ca68883039c0a68005077e0c5418b8441049e2814653803506ee0e04173832b1a9202bc3c0843101aa3722220c00503f60df43b34407880e2812063c14d0796002c24380c108621104063875688830d6c1b08ca4886b00140058f07017a3b3c05d4431829a001456c824f1635101e12789d0880b05340028b81049e32ea1ffc4c70e4d0ff67b08f5687f700140fd83a507f31dac1fac00507e634fc5c343f39cca00145c143df9b26081c21087da87a705342e78a37143a02bc4e643c3885623444678e7b11990c6615f81d3063105360a683bf800a0e821dac467165505361e183b5000a07ec18a83d307ea0f7c1f9876b0f4e2eec62f8c1f06b231a41df82c9000a0f2c3dc8481090e129c24e81fd0f6e3b34228870f0e8a05342b743bf876a00140fd83f307860f4c1fa83df0f4e317c1ad8b0700160fe405e80d5077e24521fcc2b31e0e0ccc27b43f3876a0fcc5b943f5800a0f2c198832f05ce02c40d3837f0e561c7457884a909e61cca1e9c3c3076a00140fd83f507be0cc4197836707a50fd61aa83b516e60fcc6c48c5e87e70e5462f43df876a00140fd8b8b065633441ca876a87a713cc05881a70e661cac254871c874700141d143cd94c635221e1c2c918b20ed46088b7317fe303430543bf82ee23ec37a43bd83f200140fd832b01361ce21dbc5ef01790ed60028c6a875f0bc42c78ea88003000c000809d19c90eb61648a9c859f0db406042c9859e0b246384385849e076a1b2cc27033227e2195c32b18b50d0e49e80c515850cae6048b768653059471c43239d9e3dbc05d431d87ce3582179cf6d1df105b63eb844505e605b461f4313830a265a183cc9f07ca329a182cb7315b22dec0578b6685e7058c222416782ce0f7a166c0871c310b2e11880ce851b0fb43054115822a263a134c03907da298a08ac115132109461668250822b04546c6899a82d700dc0fb4115933225c40f48a0f0bbe05ac4cc897104d205944c28989022a376a134c99912e20a3417981e902a2159c6ab8d5d0bf215a42de82c905b6111c22482690ac612841d684cd0c9a177419183050a250a360f48dca82d7266417682d9022b25c40f489990b7e15ac2c9815102a604546ae8e0d02ca05ac132828d030e160444388850b510ade1ac8acc856b00146d242af92ca397214dc01101c50a2676f8acd0a323d040358d32850f3dbc13bc39d020909d60018bc284af0fb454e41c586ee3ab2072ccdb1369007e12b828904ee0a6c16780e5003e07145f18287056e0ad42ff827f006a0b2a0e2c2b7056a0a6c16781c501ca09d45f682870bfe09fc59b8035055d09d614d832f060e0a1c15b82b5059e039413a803704fe2fc44df8c5315910c1e19782b7056a0a6c16780e5060e0a1c13a803704fe0c4c06e8a9d16aa0f9c56481eb0b550c4e15b82b5006e0a1c19780e5146a0c041f38ac917e607ac79885fa84eb0adc15a81c501ca09d40b285ff1cba2cc42b480970a2600d45ca4307865e07140728287060e09d40b285ff1cbe2cc40fe809706da366c2294307850e0adc15a829b059e039401b8393060e2d5413fc16504fd0c1e14380e50bfe2ef2157c097173907160e2829a84ff0abc72e41c585120a1c15b82b501ca071413f8c21059e0adc15a819914b2095a13fcd03159231040cc81650ada3a2a0e2c2b7056a03940e28df10b1a34d40ad8c20838b03941e1830703fa07ac07283c3038a17a4315834d088e0d542448469090a31ea0e2c3eb04fe039428c8bbd038a3082183c1fd03d60b3c303860b138e192c1c385930bf20d540ed8449088e092426284a3091211a429142b784ee0a6c13f8cc9056e0c1c1f3825702ca0adc166828705120c3e6038e5c860f3324072830704ae059418983d1061e2c7418e8097166a0a1c1a981f903d222044098b3b1a8605da18ec0e504ae059415b8b9f050e3a242b58335136a2e72189c25701ca2e6c1e9809708822cd4187c2870bfe0a22183c2571992059415b839301ca0a1c53482d59b520d3a165c0e5003e2cbc04b8b92856f09fc19880e518dd0ad607289f28563091c20d42af9ebe15a2152c0391ac1) (ReplayFast.packedGroup 6 0x29c3604045800e00a4022817701a10116495820711bd008e00b80050016001c1988367073a0ddc10d810500ee01cc0df871f0d161c6c333801911c9005e0028007029a011400b80e70046065403a80bd0862081c063811b06aa35ec195836706ee086c014866b0ea21a3c00c80a88237031c073814d002e02f421882070046065400282e7065606ac6bd40c781ce053400b80bd0862081c011804500ee065400283cb05d20dcc69d832b066a0dfc1c08af1018d02f6011804500ee002c08d8373070202f208dc045004601d408d819501ce005c00280071ad20cac09583550ef205740b1802b015104ae022802300ee001440283cb001602f46b18383090102a600b814d000a02a2077c3cb0902120c1b585b28047005c022800501de0e8439583f500460cc4195402381de046c09580170372008c073814d02661c9c6bd877906ee0dd40ff816502c61a2c115872e826700141e5835506b21c8c1bc837b028e2bc4657412b81de0114002833307421102077c017037203bc0228065000a0a3c0d9813308260cd4199832b0742046c0cd83f50b1216147728d890a6e158430d835702561b4c039867b069210b40bc80831b8a06145204133802e03bc2028415023600141d080171a9204cc18b85b48237005c0a68005023504ce00b81b9062a0fd430340ef80461cb400b8133080a00141e583a10f6203bc3df84f709e60ab460d879c81df005c002841909522d945c380ef079904ce022800506660e841fa87b0823716e45a840cd850605a2011c023002e046c2188045019a039c0a68005000e01cc0998d4d04160ccc19a832b044e0d541bb837306d60b940148d490372170410f81431b12357c0eb8beb089d089e00b80050656011403983cb090206e412a800b000e02fc3ef8027043e03441bc83b0843f005c0a680051b9223ac47881a911dd082e00b811b0862033410583cb000a2bc400b800b078e087c3e1838106fa035413d889102ee1174133832b1a92188c307421f800a0f2c578800b017e2b1c16284368417005c08d8431000a0d541b4832b1c0206e208dc045002e0014052831902360cac19a84368237005c08d81ab86b606e208dc0e7029a081c76f81210047011406680790046005c0028d4902360ddc0a6800b03720e8410580bb08620dbc075833103560f7a105c045019a01e40118017000a0dcc6a4811b06ee0d540e981fd043635a41958143066610da0a1c14d002e06e4002800701ce34146c4815d1bfe113c0168dc90aee23b208dc355002e0534002836706d60cac21881b901ce02bc1fa8d88804700141e58023083e2bc427940c784360462011c3cb0902005c02280050016046c19a832b018e0c1410d82bd017a0e041be80d504f6008c1d440cd802e03342af8005000e0dd41c1837f05ce00b46a4843703a60344740411b83a610da066c55f002e01140a680050016001c066833506fe0cac0dc8375070602f40168d4908620d6c07588e90efd03360228017029a0014003838306fe00b403980d1015337244734017802e011400281fb07420ccc1fc4017823600141e5801701522bc41bf82e707060442054c00503f6046c3b480170e9e13cc3ba846b0286033400281fb0e9e02a408d814d00160e0c05f81ab169e087c5a44143800a0a2c14c84f70ee9033600281fb002e1dc4066869102361da43a78469044e01140a6800b0416030403b80730e3a19b40a18bcd0362010439c827b86fa2fe2020c4ff03d2078c020420b800a07ec00b874f015209bc0a640cd800a07ec08d874f0152053400580c3017e09ba00bc0a9000a07ec08d8769008a0534005800704fa01dc03982ab04f61c7433684f7016e06c43ba859509f60a7406682190b8a125c11986e7004e1dc44068739002e37940f18902819b00140fd811b0ed2001c005827d04f602dc2ca804500ee1c7415584f70eea0a741dc80730cda06c405480650796118c578837f0ec60d1c00c80830a5e082c32985e709ca0d8c1c480cc84fb001408d83cb001609f41828af1092e0c0a182c00b1c16086a13ec00503f6046c3b4800b000e14fc1dd80a9008a019414582bd057e0ab4154812b0e3a01e42b0865904fa086c05e80230dce0df41c0838301aa0b9c5fc826684fb1dd43b483bb08c6366420b84370edd09ee10d83cb1c820aac2408497042d02a6052800503f6053407382070e9e086c08d83cb15e2125c1c18217055602a208dc00503f6046a056cf230159087e1ca80cd87421daa022c00503f60114066811b86e21d9a076c3a1062901160228431019a0d540a6800501ce081c076811b034e10140cc8f630e360cac1b3821a823703b40228431029a039c10380cd06aa087c002832f05120caa076c14d000a101a066c2c9019a002c18285ef000a07ec1d0811b01520cac0dc835b0f4e1b3c07682e5170e34f4255888a837305340028b7b049e329a054c00b000e02a42ca411b808a0c14066811b02220ff4002833d03f610c438e8007001616542318413079606e42408771083e1dbc0d9827b0ec60de43b3427b868a0f5431d41b986f61d9a088c3cb1836121424b837f0221046e00283a1019a002c18285ef008a05340fd821b023210c43b5874f0ed206ac2fe84b904120e545a741199b26108434c40cd80160c142f78045043e00140fd83cb000e0cbc173837f15e2)) (q (ReplayFast.packedGroup 6 0x34d43ae8d6d1d450146002801d09e9011600d801906e600140288f6f008a2c641c080ab0d0e024c17d817681271f3c2fe4083859221d2028c01b00320dcc002837f0702108458c87af08d213d437c801d857a0072022c37f0f5d008e00b80050016040c4f08045058605d200dc01906e60de43ca40198046006400d83cb07060df4240821b0f5e06d2011c01b0032008c02882bb057a0afc15682b3054e07d41c183c706fa00140058017020a0f2c7368805090a046c22e84d90816063c1e383cb08ba0f5c385827101cd014600283cb0706174c11b82168047006c00c8005079609041c1801d042e174a00ec2bf02e9006e00d801d16ba09cc00d401d803a006424b8045003608d400282bd0796121427a87af058a0b9c0bb8437004604ec08c8a5d16762d2c5a18b051656129457a4023802e00140058007037e0ccc13b401d8032125c00d8235057a0b9c0bb873d1b02007402282c1002e002c00380bc8037006c0418f6104360144003802d00320b9c00b83cb0016008c04981050262085c24b8481014e07cc49d88e11f0624fa049c01900a2006c10d8f610106008c003802d05ce00141e5839d06662bc4249891f03f2232c37087e30e75008e003802d05ce005c00283cb001603440398095020a03fc1ce811706662bc424b837b092607d4086873b045a1a3200dc05100ca001c016801905ce005c06e801b00e6046421786870dca1af4011811100321bcc37482e704b22d2c1788b42803703440288007005a006400b8005079619dc0498079026202a424284871a9a13dc209849303f2232c39a86e10e761c6400d874681530344003802d01de02a4372409380a2001c0168019000a0f2c40280771dc6121c08c80ef01722382028c007005a006400283cb00a2034404981a7100a0ff4211848701de02e448f40938126001c016805101a20064173891f016202b407786e50fc61d42058c0d1000e00b446d40938126001c016801905ce0f2c10d833d083e12041bd8493024d02b61e584871eda0462049c007005a0144068891f015a00641738005067a109c3e6811101de02e2028c01905ce001450880931be60afc7b0833d084e044427a401d800a0f2c19e85d3084d006600b80050796002c00383c7003201441ba837706e200b40588a11012637cc15f82c303963d847aa81f30276096c15c845d123e041426c81331cda102c00e870a816301440038377005a034448f891501ce23cc46d85ff119102b60688007005a0efa054c91f01ce0594479405186ee055402881910032001415e813b09ea05dc160800506e20f1c1ba83cb0476117426c800b002e011407f811f1b720b1400380290a42014c2088439084e0cf4680873f0e6205c41fb87730162075c3a9405186e20dd40c88019078e001c00b80050796002c1b38483067a0bcc20f81770a8a00a4160804504760cb407f845d00a2014c26c873f081e037a00cc0170016001c00c8f6101060ddc056823502e6085c0df8ead015102b600c821b08fa0ddc05682330c1a085a056c007015902a615d8e8e803302a41ba801881731d4437283d90eb9006605c83cb090605dc00c83bf014f001420f8437057e353200cc17706ee02e400c819501a204cc039836701f6007437486bd014e2ccc6c3401d803a10bc05386ca81f71a5434e87030d0e0f6c61f82ef189102e61ba837706e202a40bb812b01f6042405c8686821305dc09986ef003a0422099cda10d1d03ee07780fa82570dd4054817706ee0064032807301a20dbc16e80ef0dca06bc09540ef91ca03bc483412b8ea21d7c37281c70cd5047606681f48237107c27940a986ee151400b800b000e0b0402280a906ee02f60df8ead1d1d02a61bb80a906e21a5a054c177023602a421586e5017a039a054c1770152046e24b8377008a0af400b80050796002c24184f71a9a0ccc0f9839d020a01cc063c0d1123d02a60548497018e03bc07dc7510ebe1df437240ef91ca244c46c40c79b42031413740a9892e0af41e580a901de120c07d88fb1b42031c37c40fb91ca23d437240ef892e0af400284f71a9a0cd40f9825d1259031e054800509ea239437e80c5076902f66d68ce708e502a657c8907018a2a0a00cc01901cd020e02287dc80470a5c0538c031c45006600c8355000e1de40ae80fb06aa00643bc8d7b00461c7c1bb868b010601cc36080a7085d020e00e822300ca199c1a381bb010614cc2a780cf040e2452011c01906aa001c03a80e71af61de40ae802b06ee23e447a8207085d0066073801900460dc43914045800a031a011c00700ea0ddc014401981de00141bb80a9008a0cc4011839d017a1c7c345871b11ca007400c86df0cce073c0b980c7857a0b0412d40bd800a01dc6bb404586ee03bc06380bd0e3a1d3c03a8044817b02a41bb837501de05dc08d8075054602f208dc71f0d161c6c6c3820f068502a61bb837501de00141e583670906201438f871b0152361a077c21b06ce03ba063c2490046031c077c11b043611f41bb80051d9e0dc408e812b01de0aa405ec0d1027a02f2095c21b08c6005c38f872f0d1601e4333823102620d1c00c821705f208d40db411d80ea1c8a08dcf6106ee001c08e802c818f0ddc12480231616001c1ba80a90e361d443478075005219ac7718177003202f60f9893a8153011403a80730d16) (ReplayFast.packedGroup 6 0x7be05c89dc83cb0ccc64341d798da000c07f8c83123232240f48d9483a731b400180ff1232058c6428c8305ee03ea0e7c035023500a601a8028837b00c44c940f7838e320419880f7023a06f45178a371416059471c89ba837b04741698095087a06640de8e8b0aea00d404541bd9a5e338c69682091516359c70640f7866227e401a8199039e06f40e98e8b01ee15d20e9c035127e058c0b7c16f1cf9073e0cc8c9d1d1615d409589968397118416741c799b232020dfc2650b3106f600f83f08377394c4c341b7836e2dd20dcc31b0c0906de5bd808916f106d617681f6836700dc1d641ab806e298a0c8cd510179061669a8d3d02b2059e0fe8e2d1b3501060b282f1044a059c1f081b300810606045821c82f707a47344179806e0c020b9cd7301bd05c66a780c882df022c2ba4169817216fa0adc2c90519055616485f4829b0b2413f414985923eca0a3c2c9061d050e1648bee82830b2413640e585920392002c0050fa104fe0028eb4827b00146c5413b800a05ba099c2c9174104ae1648b70824f0b2417140e3800a038a08fc2c902910476002895282370b244ab411985922afa088c2c905d5043e1648b38821b0b24328410985923dc207fc0050af903f60028dc681f70b2451940f785923d7a07ac0051bad03be164850681d30b2428140e78592142a06fc2c913d50346164860a819b0b244e340c985921802063c2c9078102f6164888a81730b2451840b1800a1902056c2c91b1d02ae0028db0801f001400740a985923562053c2c91ad5025600283ce81270d641a5408f85922e5a045c2c90a2502262ed81011f32155a042cf8f16f901d60b2804880e700140f2407182c6012202dc1e91c6207ba029c35d041e191c6c88e4880a30b64786848a80930b242b740478592318c0f640458592058c187402b85923a62014c2c917aa056a012cf6b0c8a3aa2011c2f70c25007616482568037001414d4019800a3a1200bc37d06f200a2005c209040e2d1a004c1e91521001e5d28c8c800b00240038005092e006400b800b06ea0dec1738089011602fa004c37f0009001e1c18005803600141bb82e70011001600e802303a6006c00c80a5002e037400283cb0016001c1e38025002a00b451f802b058208d411d80bb017e10e40968371065a0ce422e803d064a3d3c26c80f700e100ae00c8025000e006c016801d0046074c00b80050796002c1e3802b025e04b46a682c712c2045c02280bf06e20334064845d01f901161e58eef09021f7a015c019000e006c012802d02ba28fc00b83cb00160f1c04480bb06aa0dc41b581fd0b8a0aec0fa845d01ce1cfc682809a804b008c00e801b0032005c0058df300e635a408980bb06e205dc02380248047006c003802306ee00a40bb801900460dac002801d0236006c003837700520da41b880a51dc60094066804501a2001c01486e90df21a1c33186df0dfa18dc4f782cb068e06c414e85511bca1474042803d0302348436d4025878e0f2c02d4023803a006c00c80a5002e0f2c005800705ce00240148113011202fc19e81fd083e12043ef8ac701a208cc48f891511e6008c0b280e680471bcc37c86870dc21bf451481e908ca04fa004c01b0012006200ec01b000e008c012802b00a20b9c024802500360072028c01b000e008c012802b03e60ddc063402580320014005802500a20ddc1b5832280a3009400c80050016014477e86c880a3006c17380050046006400b83cb0016001c2428af1042a01d419c8051005a38a4044808f0586072c12d80931b6a014c0814093802e001c18a80f700c501d600b8005001601cc199839d00bf2404082402580320f2c012836b09010096164801b004607cc00c8017000a002c003802500e63b5403a8d6900a200b408980bb06aa07f402f8e730e22043c4a6824d1295017e0bd89471a1e188c68f405181aa01261be827b0751009600d8019004a0ddc06a82e7142236ba012c0190036008c012800b0a8a38a450882bf084e086419e8369017d009616280d71c51008e00d8019002e0014005800702ee035451f80290a8a360411a80bb017e04b41b5833d1ede109a00ec007005205dc1f9401b86f21e8400b801906e60e04089801b00a20ce405283790112002c12f8235004a04bc2e28005079612046a6801d000e0f1c04980231cda017c0ba81c91eaa012422e873f01920eaa049c7e706f20e0400b80f501ee0c547a3879d0ece1c8c34b870903660a3c1328cef1bc9014651f817680370064005825f06f2006c023c2330239007600283cb100a36e4240821880370f1c1bc83cb08ba006400b837307020224097800b04be001400e8d4d09022b1c16084d90e7e006c3d184430f41006e1e583c708ba2a8463381e71795006600d821b079600641b9837f09020ab410b800504662bc420f82350039011607480e6803b0de41e383cb08ba14d200dc01906e60f2c00d837f0909006e00d801906e6005c002800b003a01141c0837f0f5e13d42798f6f054e0464143832f0d620d645874045803a006c00c8045008e024c17d81bd07ba03ba023cb0515ea05945a5404580320de43aa401d80320dcc02286e506fe01443d78b190ec2006c3af8381003a1a3c2108141008e04ec032807300ee19ac38d81b1053a05dc00a82fb0bfa36ac36680410e6a076411d858d08ea)))) (q (q (q (ReplayFast.packedGroup 6 0xd455580de80cf008c01a80df1ae603a46a78ddb18dd016663f803501721764642850d18d9015e01180571c7600d423c85691922317468681e9047e325a02bce3b18fd013e0b28c9080830594726402982363242012c209151639346b28e4308e2057c28f4023804a008c5e14025804631c40148025066210040118c81062e015a014c02318e2008c020802916f6100418b8ce9009e320402bce631939013e64f832f19420d9420d8c9c8053008c6388023004a100418b89f902ae265a012c02300822dea011c029177a000c0368025004600a420083171e0a075a011c02900da0094200839b05a6008c198805717c62f4c0578ae6804700a45de802900462eec0578ae0804700a45de82d300da009407e802919d2275410f8199004500a6036802508020e6c67482d3005201641998057009e2c2463a808518ed013e16984010736015c18b80031e0a03fc027405988020c5c02c806713e62c2462c807d86b6081c14440679cc6074a02cc2d301fa01644f9891702c631cc033816880b3100418b8f051cc6247a014c06d004a00a41988c6d05a610041cd80570662047a02bc0f500ae04f2014c06d004a00a4674805918da27cc62c832f01ee304c0a1405980520094200839b00da000c08f8e1d00ae02aa027c915015e236a014c06d004a0b4c07e8177012e0b4c07e8401062e0e6c674802904220cbc0588369034e10cc02c804f00ae07540818deb01ae02fc0fe81590aea16f416d8c7318ea0ac463b402981fa31b448c8c5b02c6285454a4025805201f407d802900da009403ecb7500fa0d7a090cb77065e2e02012cb7713a22dd419780031702006c0cc88e7004a2df2036c06d0242065c5dd839b177a000c05781cb15c1065e014806d16a1048603689d501c325c40708bbc810b0f8c50c406d80da02140cb839b03ca2a4c62c81e70242373404b8b09040e0d6c28481d8824304840968b09040e0d6c76f41e5832e02142008317073601b40018e631b9a04b40e9cc61015e2c420cbc06d0662065c63641cb825a37320cbc08500da0cc41cd80031b9a04b408fcb0b015e316a042c11f00522dd45308b7303ce021208fc06d01f700a41988b7680cf0bc41d782e100ce3c2c2e0406d81f601b44c78197132103ee07d8401062e01b408f802f13bd047e18b811f02d326b417681d2823f02e42df82db18e503ee036802916ea274401780b90b7e0b6403ec2ed16f901b603680fb00fa31b41978b0918ee27cc4c88207023d03de5848c3718ed01f607b807d01f703dc0b48c5881ef00a45ba802916ee25b401489d101cf00bc516406d805201b407b839b012e27cc4c88c6d005e0cbc07382470a5a01bc0908dcc81ef274c5c9896f005e0cbc5ce811b173101b607d806d00fb100418b807d02ae256c50a8165133101f64d98a1502ca27ea036c02900da000c07b8b7680db27445bb896d11ce0cbc017816300fa2e040cc806c81f7316401480fb02d3100418b89f1131e055e16d802f02d103ee4e8896d01c32774028c02f017100a6028804100522ef40018e9703ad0146020820d177901365f180eb15cd00a60288029009a01044ea8041006a07945de404d805201040ab8bbc80530874020804d13b22f8c1978bed005203ec1048bf11a861112026c041043e0134001804113aa006c07080fa809b013410e80eb0006010410f80dd0395087e5df832f1791072e4ea8bbf12e22b8408f81fd04122f3421f81ca843b01045dd42158b8e3942106c97114ca2772028c33100a1008e5e288f300462f1a0f2c00303ca075e00d88f282af25c45e28a6516a501460208bbe809b2ef4020c157009a075c020805118e2085416980dd01fe026476580d505d22514741815d0419085648e816305de3a0c106c5690417397454c41e585de26b20ebc157008208bc54c814d1939055e62f804180a201340f281d705ba0b4c106817705fa08441058041152631cc48b81e705e20ccc4078147182601cc0fc4041842208541778e830ad215d43088e5d02ae01040ac42159192129448f420d85a60374008808701fe000c5498c7302ca051c1998c13064a0832105c2b71a0e08242c98163136d07ce0f38ba683af07940268051042a07cc105821105de3a0c2b48e5d03ae291210ac9f3152631cc01a814c841739e446141f3802207b600180e283cb01340288c5905a6000c07f81e51ade3b5c48f41e585a603fc16e8211160e245466081ed01c6008601085b683af180c4d94041852a22945488a9b119207fc020404d809a2644028898f032f256c0f38f8f133101360cb804d18e1065e0288031032e074e6398c59039f053454941978062042e7a089dc809b00c406f853d01ce14a454c804d193e042c0868ca2809b00c419083130099042e49b810a82df061463d411d82ca061207dc03502dd03de1b480f181aa0eda028c0f1065e0cc40e780f701e2074c0eb821106620cbc16981e513fe27ec46182f701f628040288197023a280a07dc07301f627f20f2c03503dd075e198832f0036000c0e7cc7713e6073c63941d381ee03c40e98331065e06f423c85751d1602e42df80df1ae6376c12341d3866206f45168c72837b00c401a894e81e303dc07881d7037a0b4c0e981e483af03dc1698073037a075c62d40f181e2316c641814d152906f60de80f703de31b20b9c173069d) (ReplayFast.packedGroup 6 0x9400e8ccc81ff047c16880ff12e600945ab89aa827f0e44303411f998a0b4407f8bd7004a33b41f68157134903a60578c1e8167317c057c01f1782007c0578c8f016632440b282af152d02ce00f8c6e815f309400fc0af0112007a057c01f05a2027407f8997033615ca00fc01f18e501ee0f38e42803f047c074801f016604f4063807b028a04fc12880af143e25440198300828b0b4407e813f817a34d409f8bbc8167007c074811f00f60b440a280bd018e34d405983ad029a00cc0b2814712bd02ce07e813f15ca065c44e8bf105be0d7412880b2828b0fb40cb413f82ca299c0a38a4e80f72f9c685816507da034403d8ab6823f015400f40e981d22dd200fcc21013a007c168813f01fe309c0c3897f05a20ad4087811f186504fe6108c2905a2027407f8c27027e061c4bf8c330636073209fc2d1013a03fc618897f15020c6c44482db185616ec2fc823f031630ba08fc391063605147178cc2803f350c00f410783b6041c1c38ab2803f309c08f801f000a30840c3850502ae045208fcc2117520f9c0878c31185608fc6148c2f1c6207a43148e02823307ac0aa40e9823e31740e081b5023e03a40dd8c6f027e009464d824f072a05ec64b843b1932082450d8a9681d303a40dd811f036a31bc5e080250c620f4464b805b03d205947c08d2681d307040dd811f03960b7408c80e913ed072e08f81b5004a03740fd81cb03d23e0464d41cb804a03741d28c95192e326c1e8824f072a32446498433085221c20e0c11f178106ee08f8c24836b047c647419b833624ca08fc11f036a022401c80dd0376113c4e08a34837f175425c8b00837709a4653411f836a047c09e8510823f047c68541b987ce30aa0dace3b0337066c0d7c0411761066e0128c26833306bc28f4197957a3454689832917e506461f58c2c830f00cc4bf4181806626420abc033037105364ba803317c904a60a681e702ad047608e8c9081af04a45e040b3840e029c0c88049018e00ac05e84ff0a8e34d40598d33052206bc06b4145863618bc0a24171805e25b20b7c55702d700bc4bf408383320fa4041416987d228120afc1e70709056e6ab80cc82b300d44fb415783d62ed20a6ca6d03d22a320a4c17105b1050e0d7828f01af098c11480d6827b0fb463e412b87d60fb465d412987da2f3a08fc88f02b504761f68cb082370fb4635410f87da30ca080c2c3038102be1b68e5b0702044a02cc023178101560128bbc80832f0c012c059015e008c0208c8f0046009402080550202046c08781b70652059472e8b0f025a159469e8e5f03fa32941678e671901046e0208a990082008c64781010082008c08d8ae9036d046e02a810f80720532080c0550bfe02be0208a98813f264407f891680b3010464e405598be010602a80590082000c08085ff1525016602b804080ab0154020802500ca02bc0878165023600e404f80588237007c0068a571c720ad4577410f808204060018c72815f010402a8e3b16b5019e0f3818080ab008c02a804080b305940a4808b03c2078c2b485750c22213c0a78e8b02b206b4101819b0b0a0162020c11b023a0594087804100ce26440578c6d1526051c71c8e5d07d631ec2b2818518ed02be0128023000a245c54980af0202053208ecc7302370224087c041004631bc4ca80231922019c0878e3518fd043e0028a97123603be0f38d94808301040198067021e3d04077811b02ca06d44da846f02de31da08dc04100de31ca087c025021e31b408d833518ed046e0208033053d043e0208033063634aa074c33518fd024e71c8a96808303a40b2803d00ce008c24d8093152e39746d98040820300e40db40fb8c4e037a07bc011010e3e6a07ac359037503a60118c9081af161c0cd40b194be00aa057c1e702c638e45148d7118f607f4584812d059d02ae1b68d44812722946378c5d191e22a40558a9680df00cc60e405780063162012c057004a27cc04489f880af015c012c02300da00946378037039e31ca012c023004a024c03680af006e00f424d82510b2202c40f3806e816302e408781490266076c140815f040609940c3858304a502be058849b114e22a464780ab83ce02bc2b485911cba054c0b0815f015502c60118a96815f16f46ba82db05b20d34057834e815707640ed8203037d024e0368093016200dc0a6802318e6307405540b180da024c01181e7015604ac2b48d0d192102be1d983a706820e62055c991132a02244cb409380462a5c037ca9301122a62036cc5f00cf019c0448c5880cf008c62e40599af2169a02bc02313ed010654b8baf1329009601289f90082015c0118025191e26e407784630936317c64e811d02d603bc2958f410c3204a465083110bca066402c4041804600944dc80ef1a6a327462f804119490166037841d06820e2c2f940258046009471d89f6809f00e4048402986b21e4a012c057006a180c2ec80590046009401a80ef005232540278184804b126c4528c99004a317202cc39300b204041854025962618cc2c88575006a0d64049838f004901661c9831080af008c02b89b900b2008c647831d193d016601180571372320462f8c9d02ca05240f4823f1945015e011805700b227dc0118a430549016602b805913ea27cc4fd89f1047e280474d81e91445016601189f700af015c011805900ce)) (q (ReplayFast.packedGroup 6 0x30b4004811f16ce0ccc004861d039501b603681b9184a01b63188025045101461b785fd0f2d0026051800900da028c0048029804a008c04c8bc0801303d405180090051010e54c8e5d18bd00a64998bc3194e0c1c54c8029194a32741948c5e80532a641f481c71786065c65181f11f1e3272004c0af001203fc1998058801302bc16980f501460024014890d1252249448a832f07ca24644908019124e08241ac8577123d00a6014818b0006006c199822513ba01447be402985a6000c01489dd0b26010c197833300f6322400d82471e8101ee20989dd0b2615ac17f82d3003201ec6348ec902b101ee0f38d0d1c8632ba021c1d50032075c03d81d880532a8408082d300320cbc001801b152a256c5518029005e0ccc4d94009815e03d40518009008607a448a4043921a0cbc48c80a301ea3e3c48f400981ce03f400183330036042c124804303e20022021c9dd0ad6054c0be81071dd63b0c18b8043098a08941088410820f0e1c24f831508920c5c76240fd81fa0534001801b041a00c40868173072a2a9207ec00313ba38042c98f4106aa0d6c0f0801b03b20834706802f03fa35140b440e7800603f44f6801b06620834073816882032a7c1f48aa481fb0cbc001833313ea277405c802f0036264a057c0f5014602bc07e801d16fd03f606b8089152e04747c781e7023503d611580a3044e31f411780ab98e22ef454980ab18f203cc0b28c7281e707c416a8e89093e3e5a055c32f18da2ef4169801918f607cc62c40a999560fa465840a38146241461080a70152000c61340a9984e0ccc4f18c21003605ac0f740a7984a02ac61340a3920a30846138c2d01460fac0f68c24814730b41f58c25002227744bf80a300a2278a051cc2d07d63094008897f14762774001833118463e0c5328af7025a2d9a04ec09900822f3c09f8bc28133010402a8025178603a444b88a508260164032849b017a34f404e8bcd030a059c05e8d3501520264015409d819a355c05e8d35041203d41ac80a71c9a390c699838d0332073a04cc1431a65015601280590936011c07283351791010602a8041013101560448055013304f41f68089194d021612581e303b5011e5df8025191900060238c271856308404e80850002396c5408cdf05d2079c2a085931dce041c0514001808e00044828af71856309c61088a311422a040f38977195a0804102853d0a76159c2dd85df02a60b6416d834f069a05fc0c182f5063e0ecc2d840859842309c5b380b506da18e428a8c24800300140008c20808f02146118c2d120a30ac61083e3008d021604c808513c6308c00880f304820cfa079cc2d185606345898b66810b309c6118c2d15ee021461540b596ce2bdc0758c2081330cdc043801105a6038c04c80fd020201e405a81b501e60b0c0e48e6081e705d41608f9c8133004407180990022038c043826700f203cc2cf818f058a09960e480f6831f063c160826484cf098c0d282bd04cb05d407b4263858a070c07b41018202069415d8f9c811f023c626415d82ee0bf43754049817a012469e815d0c3e0ba417042598722096212fc2a90fe509763038f75196909661ca8b7884af021c0d080790262398212acc711c762dd2129c22f0006275a0b8c171161109366398089193909264d1802f1409091e2a1899e830306046374241812e038a11fcb27152908c655283ed152d08ae09e8c6e83cb32a41f28cb082b3056462d41bd892611720d7c991005e27ca0b8c003161d056662e832f18c905560de803502e1038601c815880b327545e18ba900b2008c0aa8bc080b3016406b8231075901660f280e1035e2ea40aa805901c32f0c5d48bbb01c208c406b87f481c32eec07082d300fa08ac5de8ae101fa3a5c4794231806e2f02117cc7707d231f20a6c14d170108b626d8b0c815f02bc48d422b979e04445a8422997820f9c5e3422798ea0f9463e422593360f944d1416982d227fa111c03516f506f60de89d0843b326400c8c968423268c1f28114841b268c1f4899c83ef272c0758a1683cb039410f41e186122c520ecc1bb18c9075e65f83e91971075665e83e9196d062e32a818a83a7039460041cf88e218b405e40b381662a5a0e6c033131d051626a8292825b04b40a241cb85de07da033cd490072019c54941c181d22fd208dc11b18b906ee1f48c6a825704ac43541b5810e0044013419785a600620c5cb61196505361f48b8681cb104c072411182223de2072c197029a03944ea414d831605345e041979776061c198819717822ef4718884e832f023c5fe418b81d203fc5df8bc31d3a2ef20c3c0e9177d044e06a836b022505ee01880b882af09d45de40e9978603a40aac089177905360118ba881d32f045d4802301fe03a45e241458736373208fc401062e3c1207fcbcf07d22f22074c7c9177902ce019895a803f023c044801e815f0fb4494401f815e00940598d1507da0bfc00f893902c6051c55d40b3815e0bfc00f8209004a04f40388916815f023c055c0891841023e5e180af184e0bfc00f891d02c6023c5628a9903ce38e45148d71194a07f40558b0e811f1fac04740af97860bfc0db801f05fe309c48e802502c60e9465381fb072e093c0bb8818803b02bc00e8c5c80af31640018c5e803b02bc00e80570165007605780e901fe01bc07f803317a2) (ReplayFast.packedGroup 6 0x81c5318049006e28da005c00705a200d41b7821b0042002c07280e901f234746758207009103e61688c8b01d70d6c3ac820718d103a61698b4f16922d5c5a340e5806a008410d82d106de0b4c02680e501b62d145ab8b3c81b70b4c1ac87590412036c59040e5800e002c01a82d1167e12e4024404d85a2083c3ac836106ba3202005c0350042086c168836f00b2002c3ac800705a20b4c025804d161e0d641d68b3d006e2722026c00705a20b4c1b0835d1a2e06cc510404b800e0b4c025804d146e34940d58d08809b001c16882d306b633f451281ab1a31012e16989cd169e2d240bc8b4680170b4c025804d0412002c10381bf139a2eac5a7404d85a20b4c026820f09722c8458f80db83522cb2026c2d319d633ec509817919c1012e16882d30b5e012c0058207037e27340bc8b4e80970b443668b2a8043014c025804d0f8e0654010404d85a6012c0db802500a60b4407580db01d201340e040db810e0f2416981a109de036c03c404b80a6021c01282d1009604c403c81a1030d012e02980250096062407280f785a60c9c16640e580a600940258265058d012e043806505a20b4c008803d1bba167c08b80f7030e095c07282c703a20c9c45683ef0cea18543cf403587920b44169804b006a03e402c808700f204c410b8ef901ea13ac19b40f5801a00446f680f481f300d4025800d0792004401280f9010e01e409882171bda3be407ac0f51a9a0f241e282d3058e03dc0fa81c91bba22b4193840d037a136207cc025006a003416980f9042e0a84155827681f3009401a800d07920bcc07c8ded00bd03e61e482f3004a00d400682d304ee0a9c77c4035809603cc02c8053006903ce1e480870f8e01e40568e411df100d607c82d3074a06dc01a81fb01f603cc3b640fb800e093c3fa8ca681f30b4c07581b6806b0b4c01a8039137207dc50440f3800e0b4c531845a8097012c0d3801101e6068c04681c31f3503ce1e482a909e23bdc12f404b832a0034169802101e603e402580fb026209da07dc2630349012e151804b04b503e600682d30022067c0d0839d058e03d608b8d410b3d03ce1e4802501e603a427581a1042e3be2079c2d1177d03be16981b7074a07ec3b6819308b5008616981b701d600a4010803901da049c58740ed83f60b4c1d283930eda02bc6a440eb85a20b4c5ff802118be2c1c07d8c5a81cf001c531404f800e013a062c0c501af08dc11a81b4818b0a840088dbd058e09e42cf40b5847a08ec0da40af800e2aa2056c2a9055601e2055c0071d3902a60038b6a8147001c05e40999abe024e00380c880fb001c063407b800e02b2036c0070549014e012805880130eb4003c009184e308404480068083096464d4031849e326a010cb0d18ba31bc0758c8e800f001c0208009184e07bc6104007801230940048021000e014c60f803119d202d4613403180a600240184053801228ec197802115ee308c029816b0666278a029c009000e3d3c1c38ee5184d00c60b5897f13c600c40368b6680833094004c0410012009411880530012009402089b306660402029c0410042292c0208053152a2a6403e8a9080a700240128041065e0402020c0410013014c00480d700b700a45dd400981ca002410f8bbd1ade2f0a029c02115c101060108053004a01040048163000e2c3c58d80f3162e0f4409d8b191c722c1a029c0530012010417f80250376056462f8d6f18b1014e71980088083009449980410456022464d4041804a01045bf82d1126600240b18021000e0fb41168053018a281c10e4041804a24cc0048021045a35bc1154021804201ec612805b004201ec5bc8a9718de00240208bc1004a326c0498b6f191e096419a80e102e5024e5e08025193621cc2c5815f18b9011e0238c2280f7016c12a80890042066a020c041004203d2020c0410042074c012812a8043024c610807b004202ac049c02101260c5402d838706660cbc20980090132028c01a822301f20482051c00913f203e44fa4099801207bc74b8c80812700841998021065e024c6408007064a016c0aa83170f020022049c07b00420c5c02d80091e0a0cbc4fa8b7702223232010c07b00b600240108169045e053401a80b90b7e024c18b8cd30151008603d822f0012094c0718093062e28ec07f816300420cc44f6402180120bbc01082d6812701ec02d80ec80f7016c0118c27183e2d9c61089dd015e04243048c2280db008c19880a280b700240368099000e039c077807b045601040b1893301fa2dfc168805b0126087207ec00902c6010411582ef08da04dc115800905de0b740b18007002a057410e40ef80da00a404c80a681cf035c0148ba8813303f404c805901d2077204cc00701de008c2008ce9062e039c04c8c2081df01b407e8009045e02a4077810081fb01b4199805900120cbc20980fd18da320c077823e81fb002419780fd01ce3a5c05540fd865e308c0578c2081cf008c051406d81ce01b407e81d88157001c0558c7c81fb039c17f841302b22b3c62c40f583223092073c11b1776009460f40af9d2e0022051c0091842047c6114099866205bc4f1407b821e3092036c023183d001e04c806d00f6001c0118940813301b403d800700460cbc611400780da062c197800680f701ec0f28e35044d01ee0368023184201b40118c2b07c6))) (q (q (ReplayFast.packedGroup 6 0x31ec00c8113002500060158c25000200840db40018056309461380011856001c018402b8056309a018cb57186500ae0228c20800330840008889184900066138001186200ac7648022805702ac6134001805625fc1f7803100460cbc0008c1e806300ac4bf801b1d2e2412015c03d07de012460f4023804632045ab8046804731fc6368045190100860578c20803f003448b401d84120042001c003013d001600180048037000c00d40198006038a006c0030019003e05f8003801e1b1c00186b3001d000e02b8003040e00440ab400f98be2a64001800f040e00445e1400f97622a1c62f8c2703ce000c103802a8007000c0b8809716f6000c54c800318be000c5e1800f0052355c001802502be329a007cc2700071b1c0018c59003a007c012801900422a5c0078c9a804305c400e801f004a0064001809700cd007e5e0809d177500760018bbd004600640018a9318b2003c63e40198006310a008c1e70055003e010815e800f003c00382dd00a9001e00782dd000e307a007c00f00aa308a007c00f1842003c0538ccb1851003e012805a800f007c1f78c2305a2001c21f8095022a00641a981f902520044612801d02ee01bc0b68812800f007c61182d100e630bc0038c25003a00c44c18c3d150a242401981eb02822bec04b806906aa003a018c01f000e3094037804d1311001e20083170062308c1688073185e2a146228007187d013603e80090066333c4c1401f984633a4612804d003e023c0558bac809b308c674801d184a0b4400c808f02ee07e41a98129102610ac0b68009199e2ea461485d71209012e0e68c5c8093255404c859d02a500461988010800f001c08c4045800e0972020c007008900de0038070806b001c0a34031800e32d2017c0070b6900ae003802a805b001c3254029800e0332013c00702910086003815a802f001c068401193c600bc004400f81be14f40998edd01410036008800f0017009c00580d50041002e0138017001a00a4005803d1e360194043803106d600b2018c2d3036e104c1688f2109d60e940fd83510eda19f43d98d490a920cac30a8081186a2ffc0ef402d810e01e41e48487090202dc1bf8eac804f0b4c00b800d05a2009c0798338804f0b4c00b81b7001a00a4209800b05a200f400a836f043617f4394802700ca021c018402785a217f41b78af713c6048c09a86d08043008478d401785a20b4c00b802d001a00a4209800b079200f400a8f1b00ca01e46fd8131004e085c0188ef909d603d2018c2d106de17f433c8759036201fc14a819d0a5d009e4568026805b0b441698339001a22b43924027806e009a006c00d05a20b4c03b8338801b0b44169800d002f021c19c400d9e36005c014842500160b4c0cf81a100620e74016800d058d00b61e4814501ed0036456800d0792036401a80d7005900c6456800b001a0f24082805f018a37ac06c8035005b02ec2418026802f00a400882d305a2002c19c81a108460f141cf8ed9136222b400b805d11a6103200bc3c9078a0b4c20481890ba212fc7998351002d00a616882d3066d009e1688050802f0d4c3cd400b80160b4c62e8c5f177600945ab8c6a801700a4013801700160b4c1ce8113036e07ec01680ed006201043b6402d8016005c013811305a606dc016804f191d00b61688c80804f005c00580d50043021c00681b51d5a0dcc05f804b015a086200bc00b0022008400b80d51e45005e010800b001a0f241e28011002e034c05f802d047208cc1bc8048802f00840058017001a013410c82bb03ea009a010c00b002e0034010804b02ea0afc10c804d81aa02fa025c00d01a608d405f402180960af4162823b04860dc478f802080970f241e2817506ea0b0c0fa8371009311740104017802e0aec15e81f5002e0af415f81750016009e003828b00b2029416988a5017a034469a85f70ad602e4070804b036e059403a8e8b1af204bc371814f0d7e08840d6826b00d638440924021800e016416882d306a61d0404d8a5f137a052c0484017802e002c008803d0042009c06e804901a60b1c0ba8261022e018c18b800700b202f406880c91a6a17dc2b58d4f0096059403a8e8b1af21b743518295035a054411086171cba0b6c62c404b85a60934648404980160034024836b017d01260058021004e005c02c801103fa084c1638175022e00b403182e906fe0de418b804b0092001c16882d318b627c42e18c5c8093001c05840278016009c02481fd05a606dc0708053009a03ec0778e7e809b0b4c0368c5c80970f241e2845d0506115a024c00d02720302013c00705a606dc070805305a20d5405e80c71a7a03bc6a480fb0656381c6304021801600841b5800d01e1008600b8053001a0b4c01082c7050a09e41ce81028043002c1e48213092a0dac24240178042023416282c307920f1400880170926032a010c08d0586014c1e282d3002200840e481d100c21364206832680430044046800b01aa009a005c00b00423c6c01bc3c9006a035c2428373038900d6121824503690086168836f04360084026802104362c3c00382d106de00d458f8ae704121d6401581e70b2d00d61ac80db0eb200946cf402180422bd401280e88043086c168836f001600840758cd717f6081c0128759009602d418687368043001c16882d31a3a34946758d09181e) (ReplayFast.packedGroup 4 0x2cc04481e7132a00fc03d400580020114003400198be000400b856b193a05941054003801a004c00580170a82024c00680050006009c01682e906aa005472d8023011221cc00c801103ce07f405080c3001d006662e801b1229005600080291ae60d3c01783a7004e0d0401683b3002e15044528895160e16b401a81e70a9e01040b080cf014100365498005001600f40008025114a005c051856b0a32164c69e8aa51126292c5488085001a0bfc00d80e7004223240b180371c2a2e3c0ff8203035a145c01d8fad010608fa006c001004a2a940148d7300fa2a5c1288e6f13660d5400688c9015200dc01c81fd1a8a06da002c015001600047c18023000a23245488207006d005600a80138002004c00f401580163e0c015400b802a005c2b5800102c6010a001c003194a002c00ac00d1239002e00080170a32058c7268c5e80070004012800318fa005465f400380060054005801b124e02ac74b8022802b01f47648e310045002e0008b571932317400e8a96800700f400c80150016000a00cc019000100ae0558022804300a46b98f16800f005c000800716ea05ec4c8801b0033245c0098a92800f00040038023152601f40458013122e006c19881ae800f00040048a93000e004c00d89168027010462c4007835e01f47c182151612)) (q (ReplayFast.packedGroup 1 0x45e2802701560bb4011400580022f0a001cbbd0003002400280010006001c0028003008a0002001c003009500160008003001200140c080170a82) (ReplayFast.packedGroup 0 0x50006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26686 : (runProg 6 (evenMask 217) (s26686,get4 s26686 0) p26686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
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
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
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
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 20] [63] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h42 h50 h51 h57 h67 h69 h74 h82 h83 h85 h89 h98 h103 h105 h108 h110 h115 h116 h117
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u108 Z2473 108) 112)
  have u104 := (R u112 (R u108 Z2481 108) 112)
  have u128 := (R u112 (R u108 Z2482 108) 112)
  have u80 := (R u112 (R u108 Z2483 108) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26686 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5176 u42 42),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1363,(R (R Z7115 u21 21) u85 85),Z1363,Z1363⟩,⟨Z2772,(R Z7542 u82 82),Z2772,Z2772⟩,Z3765⟩,⟨⟨Z377,(R (R Z5981 u21 21) u85 85),Z377,Z377⟩,⟨(R u96 Z1557 96),(R (R (R (R Z7215 u21 21) u74 74) u83 83) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z3046 u115 115),(R (R (R Z7653 u21 21) u85 85) u105 105),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4042⟩,⟨⟨(R Z666 u69 69),(R Z6803 u82 82),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1879,(R (R Z7325 u83 83) u105 105),Z1879,Z1879⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7747 u98 98),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4318⟩,⟨⟨Z1112,(R (R Z6960 u83 83) u89 89),Z1112,Z1112⟩,⟨(R u112 (R u108 Z2286 108) 112),(R (R Z7430 u21 21) u85 85),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,Z3528,Z4570⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z5398 u42 42),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1414 32),(R Z7138 u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2822,(R (R (R (R Z7568 u21 21) u83 83) u85 85) u98 98),Z2822,Z2822⟩,Z3831⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z6401 u21 21) u83 83) u85 85),(R (R (R Z483 u2 2) u9 9) u42 42),(R (R (R Z483 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1599 96),(R (R (R Z7235 u21 21) u74 74) u85 85),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z3114,(R (R (R Z7669 u21 21) u85 85) u105 105),Z3114,Z3114⟩,Z4126⟩,⟨⟨Z724,(R (R Z6824 u21 21) u85 85),Z724,Z724⟩,⟨Z1943,(R Z7345 u89 89),Z1943,Z1943⟩,⟨Z3339,(R (R Z7797 u105 105) u116 116),Z3339,Z3339⟩,Z4386⟩,⟨⟨Z1194,(R (R Z6980 u21 21) u85 85),Z1194,Z1194⟩,⟨(R (R (R Z2344 u105 105) u110 110) u111 111),(R Z7452 u98 98),(R (R (R Z2344 u105 105) u110 110) u111 111),(R (R (R Z2344 u105 105) u110 110) u111 111)⟩,Z3595,(R Z4662 u42 42)⟩⟩,⟨⟨⟨Z256,Z5598,Z256,Z256⟩,⟨(R u96 Z1456 96),Z7167,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2946,(R (R Z7592 u83 83) u98 98),Z2946,Z2946⟩,Z3866⟩,⟨⟨(R Z564 u67 67),Z6729,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1648 96),(R Z7262 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R Z3156 u117 117),(R (R Z7688 u89 89) u98 98),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4198⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6864 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2041 48),(R Z7364 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3420,(R Z4444 u42 42)⟩,⟨⟨(R u96 Z1229 96),(R Z7052 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R Z7504 u21 21) u82 82) u85 85),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3642,Z4722⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z5687 u42 42),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1519,(R (R (R Z7190 u21 21) u74 74) u85 85),Z1519,Z1519⟩,⟨Z2998,(R (R (R (R Z7637 u21 21) u85 85) u89 89) u116 116),Z2998,Z2998⟩,Z3978⟩,⟨⟨Z622,(R Z6773 u116 116),Z622,Z622⟩,⟨(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z7308 u21 21) u82 82) u85 85),(R (R (R Z1788 u3 3) u39 39) u51 51),(R (R (R Z1788 u3 3) u39 39) u51 51)⟩,⟨Z3222,(R Z7710 u89 89),Z3222,Z3222⟩,Z4262⟩,⟨⟨Z991,(R Z6914 u74 74),Z991,Z991⟩,⟨Z2209,(R Z7408 u82 82),Z2209,Z2209⟩,Z3465,Z4510⟩,⟨⟨Z1309,(R Z7091 u82 82),Z1309,Z1309⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7521 u82 82) u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3699,Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5248,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1375,(R Z7120 u89 89),Z1375,Z1375⟩,⟨Z2780,(R (R Z7547 u82 82) u105 105),Z2780,Z2780⟩,Z3773⟩,⟨⟨Z382,(R (R Z6121 u21 21) u85 85),Z382,Z382⟩,⟨(R u96 Z1561 96),(R (R (R Z7221 u74 74) u83 83) u116 116),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z3052,(R (R Z7657 u21 21) u85 85),Z3052,Z3052⟩,Z4062⟩,⟨⟨Z676,(R (R Z6808 u83 83) u98 98),Z676,Z676⟩,⟨(R Z1892 u39 39),(R (R (R Z7333 u21 21) u85 85) u98 98),(R Z1892 u39 39),(R Z1892 u39 39)⟩,⟨Z3320,(R (R Z7752 u98 98) u105 105),Z3320,Z3320⟩,(R Z4342 u42 42)⟩,⟨⟨Z1137,(R (R Z6964 u83 83) u105 105),Z1137,Z1137⟩,⟨Z2301,(R (R Z7434 u89 89) u98 98),Z2301,Z2301⟩,Z3542,Z4586⟩⟩,⟨⟨⟨(R Z189 u67 67),(R Z5436 u42 42),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1424 32),(R Z7146 u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2841,(R (R (R (R Z7572 u21 21) u83 83) u85 85) u116 116),Z2841,Z2841⟩,Z3848⟩,⟨⟨Z519,(R (R Z6463 u21 21) u85 85),Z519,Z519⟩,⟨(R u96 Z1603 96),(R (R Z7239 u74 74) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z3121,(R (R (R Z7673 u21 21) u85 85) u116 116),Z3121,Z3121⟩,Z4142⟩,⟨⟨Z748,(R (R Z6828 u21 21) u85 85),Z748,Z748⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),(R Z7350 u89 89),(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,⟨Z3375,(R (R Z7818 u105 105) u116 116),Z3375,Z3375⟩,Z4400⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R Z6990 u89 89),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2351 48),(R (R (R (R Z7489 u21 21) u82 82) u83 83) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3615,Z4678⟩⟩,⟨⟨⟨Z263,(R Z5618 u42 42),Z263,Z263⟩,⟨Z1466,(R (R Z7175 u74 74) u83 83),Z1466,Z1466⟩,⟨(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R Z7599 u83 83) u116 116),(R (R (R Z2971 u42 42) u50 50) u57 57),(R (R (R Z2971 u42 42) u50 50) u57 57)⟩,Z3874⟩,⟨⟨Z586,(R (R (R Z6752 u21 21) u74 74) u85 85),Z586,Z586⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7273 u74 74) u105 105),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z3180,(R (R Z7692 u89 89) u98 98),Z3180,Z3180⟩,Z4212⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6871 u116 116),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u48 Z2050 48),(R Z7381 u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3430,Z4458⟩,⟨⟨(R u96 Z1238 96),Z7059,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u113 Z2518 113),(R (R (R Z7508 u21 21) u82 82) u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3651,(R Z4945 u42 42)⟩⟩,⟨⟨⟨Z308,(R Z5732 u42 42),Z308,Z308⟩,⟨(R u32 Z1523 32),(R Z7197 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z3009,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3009,Z3009⟩,Z3998⟩,⟨⟨Z632,Z6784,Z632,Z632⟩,⟨Z1818,(R Z7312 u82 82),Z1818,Z1818⟩,⟨Z3236,(R (R Z7715 u89 89) u105 105),Z3236,Z3236⟩,Z4274⟩,⟨⟨Z1002,(R Z6925 u105 105),Z1002,Z1002⟩,⟨(R u108 Z2224 108),(R (R Z7412 u83 83) u89 89),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3495,Z4530⟩,⟨⟨Z1316,(R (R Z7100 u83 83) u105 105),Z1316,Z1316⟩,⟨(R u49 Z2692 49),(R (R (R Z7525 u82 82) u98 98) u116 116),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3706,(R Z5036 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5343,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1383,(R Z7125 u89 89),Z1383,Z1383⟩,⟨(R Z2785 u117 117),(R (R Z7551 u82 82) u105 105),(R Z2785 u117 117),(R Z2785 u117 117)⟩,Z3799⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R (R Z6185 u21 21) u74 74) u85 85),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u32 Z1575 32),(R (R (R (R Z7227 u21 21) u74 74) u85 85) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z3078 u44 44),(R (R (R Z7661 u21 21) u85 85) u116 116),(R Z3078 u44 44),(R Z3078 u44 44)⟩,Z4078⟩,⟨⟨Z694,(R Z6814 u83 83),Z694,Z694⟩,⟨(R Z1897 u39 39),(R (R (R Z7337 u21 21) u85 85) u116 116),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z3324,(R (R Z7756 u98 98) u116 116),Z3324,Z3324⟩,Z4354⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z6972 u21 21) u85 85) u98 98),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2312,(R Z7442 u89 89),Z2312,Z2312⟩,Z3560,Z4610⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5474 u42 42),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1432 32),(R Z7153 u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2870,(R (R (R Z7576 u21 21) u83 83) u85 85),Z2870,Z2870⟩,Z3855⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z6714 u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1607 96),(R (R Z7243 u74 74) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z3134,(R (R (R Z7677 u21 21) u85 85) u116 116),Z3134,Z3134⟩,Z4166⟩,⟨⟨Z764,(R Z6837 u89 89),Z764,Z764⟩,⟨(R u103 Z2016 103),(R Z7354 u98 98),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3393,Z4414⟩,⟨⟨(R u32 Z1209 32),(R (R Z7040 u74 74) u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2364 48),(R (R (R Z7494 u82 82) u83 83) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3619,Z4694⟩⟩,⟨⟨⟨Z287,(R Z5636 u42 42),Z287,Z287⟩,⟨Z1489,(R Z7179 u74 74),Z1489,Z1489⟩,⟨Z2985,(R (R Z7616 u83 83) u105 105),Z2985,Z2985⟩,Z3879⟩,⟨⟨(R Z591 u44 44),(R (R Z6758 u74 74) u116 116),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7280 u74 74) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z3189,(R (R Z7698 u89 89) u105 105),Z3189,Z3189⟩,Z4232⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z6891 u98 98),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R Z2109 u9 9) u57 57),(R (R (R Z7399 u21 21) u82 82) u85 85),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3436,Z4474⟩,⟨⟨(R u96 Z1245 96),(R (R Z7070 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u113 Z2553 113),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3663,Z4981⟩⟩,⟨⟨⟨Z334,Z5743,Z334,Z334⟩,⟨(R u32 Z1533 32),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R (R Z7645 u21 21) u85 85) u98 98) u105 105),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4014⟩,⟨⟨(R Z644 u9 9),Z6792,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1828,(R Z7316 u82 82),Z1828,Z1828⟩,⟨Z3255,(R (R Z7721 u89 89) u116 116),Z3255,Z3255⟩,(R Z4288 u42 42)⟩,⟨⟨Z1015,(R (R (R Z6947 u21 21) u82 82) u85 85),Z1015,Z1015⟩,⟨(R u112 (R u108 Z2269 108) 112),(R Z7422 u83 83),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3501,Z4542⟩,⟨⟨Z1327,(R (R (R Z7107 u21 21) u85 85) u89 89),Z1327,Z1327⟩,⟨Z2742,(R (R Z7529 u82 82) u98 98),Z2742,Z2742⟩,Z3756,(R Z5095 u42 42)⟩⟩⟩,⟨⟨⟨⟨Z159,Z5368,Z159,Z159⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R Z7130 u98 98) u105 105),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2802,(R Z7558 u82 82),Z2802,Z2802⟩,Z3825⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R (R Z6357 u82 82) u89 89),(R (R (R Z455 u74 74) u89 89) u105 105),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u32 Z1579 32),(R (R (R (R Z7231 u21 21) u74 74) u85 85) u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z7665 u21 21) u85 85),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩,Z4098⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),(R (R Z6820 u21 21) u85 85),(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨Z1930,(R (R Z7341 u21 21) u85 85),Z1930,Z1930⟩,⟨Z3328,Z7774,Z3328,Z3328⟩,Z4370⟩,⟨⟨Z1167,(R (R (R Z6976 u21 21) u85 85) u116 116),Z1167,Z1167⟩,⟨Z2319,(R (R Z7447 u98 98) u116 116),Z2319,Z2319⟩,Z3589,(R Z4654 u42 42)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5493 u42 42),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1446 96),(R Z7159 u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R Z7582 u83 83) u89 89) u116 116),(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R Z2892 u104 104) u116 116) u128 128)⟩,Z3861⟩,⟨⟨Z557,(R (R Z6719 u21 21) u85 85),Z557,Z557⟩,⟨(R u32 Z1642 32),(R (R Z7252 u74 74) u98 98),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z3147,(R (R Z7683 u21 21) u85 85),Z3147,Z3147⟩,Z4182⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z6846 u98 98),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),(R Z7359 u98 98),(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,Z3399,Z4426⟩,⟨⟨(R u32 Z1216 32),(R Z7045 u74 74),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2407 48),(R (R Z7500 u82 82) u83 83),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3635,Z4706⟩⟩,⟨⟨⟨Z292,Z5657,Z292,Z292⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7184 u74 74),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2994,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z2994,Z2994⟩,Z3885⟩,⟨⟨(R u108 Z611 108),(R Z6766 u83 83),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R Z7295 u21 21) u85 85),(R (R (R Z1736 u2 2) u42 42) u50 50),(R (R (R Z1736 u2 2) u42 42) u50 50)⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7705 u89 89) u105 105),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩,Z4250⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6903 u74 74) u82 82),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z2203,(R (R Z7404 u82 82) u105 105),Z2203,Z2203⟩,Z3452,Z4492⟩,⟨⟨(R (R Z1278 u9 9) u57 57),(R (R Z7085 u82 82) u98 98),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2647,(R (R (R Z7516 u82 82) u89 89) u116 116),Z2647,Z2647⟩,Z3670,(R Z4995 u42 42)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z5796 u42 42),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1547 96),(R (R (R Z7209 u74 74) u82 82) u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z3031,(R (R (R Z7649 u21 21) u85 85) u98 98),Z3031,Z3031⟩,Z4028⟩,⟨⟨Z651,(R Z6797 u82 82),Z651,Z651⟩,⟨(R Z1843 u44 44),(R (R Z7321 u83 83) u89 89),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7730 u89 89),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩,Z4302⟩,⟨⟨(R (R (R Z1039 u82 82) u83 83) u116 116),(R Z6954 u82 82),(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R u112 (R u108 Z2279 108) 112),(R (R Z7426 u21 21) u85 85),(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,Z3510,Z4556⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z7111 u21 21) u85 85) u105 105),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2749,(R Z7536 u82 82),Z2749,Z2749⟩,Z3761,(R Z5131 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R Z5177 u42 42),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1371,(R (R Z7116 u21 21) u85 85),Z1371,Z1371⟩,⟨Z2774,(R Z7543 u82 82),Z2774,Z2774⟩,Z3767⟩,⟨⟨Z378,(R (R Z5983 u21 21) u85 85),Z378,Z378⟩,⟨(R u96 Z1558 96),(R (R (R Z7216 u74 74) u83 83) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z3047 u115 115),(R (R (R Z7654 u21 21) u85 85) u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4050⟩,⟨⟨(R Z669 u69 69),(R Z6804 u82 82),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1880,(R (R Z7326 u83 83) u116 116),Z1880,Z1880⟩,⟨Z3317,(R (R (R Z7748 u98 98) u105 105) u116 116),Z3317,Z3317⟩,Z4322⟩,⟨⟨Z1113,(R (R Z6961 u83 83) u98 98),Z1113,Z1113⟩,⟨(R u112 (R u108 Z2287 108) 112),(R (R Z7431 u21 21) u85 85),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,Z3531,Z4574⟩⟩,⟨⟨⟨Z184,(R Z5402 u42 42),Z184,Z184⟩,⟨(R u32 Z1418 32),Z7141,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u103 Z2823 103),(R (R (R Z7569 u21 21) u83 83) u85 85),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3832⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z6403 u21 21) u83 83) u85 85),(R (R (R Z484 u2 2) u9 9) u42 42),(R (R (R Z484 u2 2) u9 9) u42 42)⟩,⟨(R u96 Z1600 96),(R (R (R Z7236 u21 21) u74 74) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z3115,(R (R (R Z7670 u21 21) u85 85) u105 105),Z3115,Z3115⟩,Z4128⟩,⟨⟨Z735,(R (R Z6825 u21 21) u85 85),Z735,Z735⟩,⟨Z1948,(R (R Z7346 u89 89) u105 105),Z1948,Z1948⟩,⟨Z3351,(R Z7799 u105 105),Z3351,Z3351⟩,(R Z4394 u42 42)⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R (R Z6981 u21 21) u85 85),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7455 u116 116),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3596,(R Z4666 u42 42)⟩⟩,⟨⟨⟨Z257,Z5602,Z257,Z257⟩,⟨(R u96 Z1457 96),Z7170,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2959,(R (R Z7594 u83 83) u98 98),Z2959,Z2959⟩,Z3868⟩,⟨⟨Z565,(R (R Z6736 u21 21) u85 85),Z565,Z565⟩,⟨(R u96 Z1649 96),(R Z7263 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z3157 u117 117),(R (R Z7689 u89 89) u98 98),(R Z3157 u117 117),(R Z3157 u117 117)⟩,Z4202⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6865 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2045 48),Z7368,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3424,Z4446⟩,⟨⟨(R u96 Z1232 96),(R Z7055 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u113 Z2508 113),(R (R (R (R Z7505 u21 21) u82 82) u85 85) u105 105),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3644,Z4726⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5692 u42 42),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u32 Z1520 32),(R (R Z7191 u74 74) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2999,(R (R (R Z7638 u21 21) u85 85) u89 89),Z2999,Z2999⟩,Z3986⟩,⟨⟨Z626,Z6776,Z626,Z626⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7309 u82 82) u89 89),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z3233,(R (R (R Z7712 u89 89) u105 105) u116 116),Z3233,Z3233⟩,Z4264⟩,⟨⟨Z992,(R Z6915 u74 74),Z992,Z992⟩,⟨(R Z2212 u44 44),(R Z7409 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3488,Z4514⟩,⟨⟨Z1312,(R (R (R Z7095 u21 21) u83 83) u85 85),Z1312,Z1312⟩,⟨(R u49 Z2682 49),(R (R Z7522 u82 82) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3701,Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5271,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1376,(R (R Z7121 u89 89) u105 105),Z1376,Z1376⟩,⟨(R Z2781 u117 117),(R (R Z7548 u82 82) u105 105),(R Z2781 u117 117),(R Z2781 u117 117)⟩,Z3774⟩,⟨⟨Z385,(R (R Z6123 u21 21) u85 85),Z385,Z385⟩,⟨Z1572,(R (R Z7223 u74 74) u83 83),Z1572,Z1572⟩,⟨Z3054,(R (R Z7658 u21 21) u85 85),Z3054,Z3054⟩,Z4066⟩,⟨⟨Z677,(R Z6809 u83 83),Z677,Z677⟩,⟨(R Z1893 u39 39),(R (R Z7334 u21 21) u85 85),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨Z3321,(R (R Z7753 u98 98) u105 105),Z3321,Z3321⟩,(R Z4344 u42 42)⟩,⟨⟨Z1141,(R Z6966 u83 83),Z1141,Z1141⟩,⟨Z2304,(R Z7435 u89 89),Z2304,Z2304⟩,Z3553,(R Z4594 u42 42)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z5447 u42 42),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1425 32),Z7147,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2864,(R (R (R Z7573 u21 21) u83 83) u85 85),Z2864,Z2864⟩,Z3849⟩,⟨⟨Z522,(R (R (R Z6465 u21 21) u85 85) u105 105),Z522,Z522⟩,⟨(R u96 Z1604 96),(R (R Z7240 u74 74) u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z3125,(R (R (R Z7674 u21 21) u85 85) u116 116),Z3125,Z3125⟩,Z4150⟩,⟨⟨Z749,(R Z6830 u89 89),Z749,Z749⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7351 u89 89),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3384,(R (R Z7819 u105 105) u116 116),Z3384,Z3384⟩,Z4402⟩,⟨⟨Z1201,(R Z6991 u89 89),Z1201,Z1201⟩,⟨(R u48 Z2352 48),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3616,Z4682⟩⟩,⟨⟨⟨Z267,Z5619,Z267,Z267⟩,⟨Z1473,(R (R (R Z7176 u21 21) u74 74) u85 85),Z1473,Z1473⟩,⟨Z2973,(R Z7603 u83 83),Z2973,Z2973⟩,Z3875⟩,⟨⟨(R Z587 u44 44),(R (R Z6753 u74 74) u89 89),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7275 u74 74) u105 105),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3181,(R (R Z7694 u89 89) u98 98),Z3181,Z3181⟩,Z4214⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6872 u116 116),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z2105 u9 9) u42 42),(R Z7386 u116 116),(R (R Z2105 u9 9) u42 42),(R (R Z2105 u9 9) u42 42)⟩,Z3432,Z4462⟩,⟨⟨(R u96 Z1241 96),Z7060,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u113 Z2519 113),(R (R (R Z7509 u21 21) u82 82) u85 85),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3656,Z4951⟩⟩,⟨⟨⟨Z314,(R Z5733 u42 42),Z314,Z314⟩,⟨(R u32 Z1530 32),(R Z7198 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z3018,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3018,Z3018⟩,Z4002⟩,⟨⟨Z633,Z6785,Z633,Z633⟩,⟨Z1819,(R (R Z7313 u82 82) u105 105),Z1819,Z1819⟩,⟨Z3248,(R (R Z7716 u89 89) u105 105),Z3248,Z3248⟩,Z4276⟩,⟨⟨Z1004,Z6930,Z1004,Z1004⟩,⟨(R u108 Z2225 108),(R Z7415 u83 83),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3496,Z4534⟩,⟨⟨Z1317,(R (R Z7101 u83 83) u116 116),Z1317,Z1317⟩,⟨(R u49 Z2693 49),(R (R Z7526 u82 82) u98 98),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3716,(R Z5041 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),(R Z5345 u42 42),(R (R (R Z87 u74 74) u82 82) u98 98),(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1396,(R Z7126 u89 89),Z1396,Z1396⟩,⟨Z2787,(R (R Z7552 u82 82) u116 116),Z2787,Z2787⟩,Z3800⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R (R Z6187 u21 21) u74 74) u85 85),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1576 32),(R (R (R (R Z7228 u21 21) u74 74) u85 85) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u108 Z3081 108),(R (R Z7662 u21 21) u85 85),(R u108 Z3081 108),(R u108 Z3081 108)⟩,Z4080⟩,⟨⟨Z695,(R Z6816 u83 83),Z695,Z695⟩,⟨(R u103 Z1899 103),(R (R Z7338 u21 21) u85 85),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z3325,(R (R Z7758 u98 98) u116 116),Z3325,Z3325⟩,Z4358⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R Z6973 u21 21) u85 85),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2313,(R Z7444 u98 98),Z2313,Z2313⟩,Z3561,Z4614⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5488 u42 42),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1440 96),(R Z7154 u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z7577 u21 21) u83 83) u85 85),(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩,Z3856⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6715,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1608 96),(R (R Z7245 u74 74) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z3135,(R (R Z7678 u21 21) u85 85),Z3135,Z3135⟩,Z4170⟩,⟨⟨Z767,(R (R Z6841 u98 98) u105 105),Z767,Z767⟩,⟨(R u103 Z2019 103),(R (R Z7356 u98 98) u116 116),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3394,Z4418⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2402 48),(R (R Z7497 u82 82) u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3620,Z4696⟩⟩,⟨⟨⟨Z288,(R Z5637 u42 42),Z288,Z288⟩,⟨(R Z1490 u21 21),(R (R Z7181 u74 74) u105 105),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2988,(R (R Z7617 u83 83) u105 105),Z2988,Z2988⟩,Z3880⟩,⟨⟨Z599,(R Z6761 u74 74),Z599,Z599⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7284 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3191,(R (R Z7699 u89 89) u116 116),Z3191,Z3191⟩,Z4234⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z6898,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R (R Z7400 u82 82) u89 89),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u110 110)⟩,Z3437,Z4478⟩,⟨⟨(R u96 Z1247 96),(R Z7072 u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R Z7513 u82 82) u89 89),(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R (R Z2574 u82 82) u98 98) u116 116)⟩,Z3665,(R Z4984 u42 42)⟩⟩,⟨⟨⟨(R u103 Z335 103),Z5757,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u32 Z1534 32),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z3026,(R (R (R (R Z7646 u21 21) u85 85) u98 98) u116 116),Z3026,Z3026⟩,(R Z4022 u42 42)⟩,⟨⟨Z645,(R (R (R Z6794 u21 21) u82 82) u85 85),Z645,Z645⟩,⟨Z1830,(R Z7317 u82 82),Z1830,Z1830⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7724 u89 89),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,Z4290⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z6948 u82 82) u89 89),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R u112 (R u108 Z2273 108) 112),(R (R (R Z7423 u21 21) u85 85) u89 89),(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,Z3503,Z4546⟩,⟨⟨Z1328,(R (R (R Z7108 u21 21) u85 85) u98 98),Z1328,Z1328⟩,⟨Z2743,(R (R Z7530 u82 82) u98 98),Z2743,Z2743⟩,Z3758,Z5116⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z5375 u42 42),Z160,Z160⟩,⟨(R (R Z1410 u83 83) u89 89),(R Z7134 u98 98),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨(R (R Z2810 u39 39) u51 51),(R Z7561 u82 82),(R (R Z2810 u39 39) u51 51),(R (R Z2810 u39 39) u51 51)⟩,Z3826⟩,⟨⟨Z471,(R (R Z6359 u82 82) u89 89),Z471,Z471⟩,⟨(R u32 Z1580 32),(R (R (R (R Z7232 u21 21) u74 74) u85 85) u116 116),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z3105,(R (R Z7666 u21 21) u85 85),Z3105,Z3105⟩,Z4106⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),(R (R Z6821 u21 21) u85 85),(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨Z1931,(R (R Z7342 u21 21) u85 85),Z1931,Z1931⟩,⟨Z3333,(R (R Z7776 u105 105) u116 116),Z3333,Z3333⟩,Z4374⟩,⟨⟨(R Z1172 u21 21),(R (R Z6977 u21 21) u85 85),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2341,(R Z7448 u98 98),Z2341,Z2341⟩,Z3591,(R Z4656 u42 42)⟩⟩,⟨⟨⟨(R Z218 u21 21),Z5587,(R Z218 u21 21),(R Z218 u21 21)⟩,⟨(R u96 Z1450 96),(R Z7160 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u113 Z2921 113),(R (R Z7585 u83 83) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3862⟩,⟨⟨(R Z559 u67 67),(R Z6720 u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1643 96),(R (R Z7255 u74 74) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z3152 u117 117),(R (R Z7684 u21 21) u85 85),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4186⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z6850 u116 116),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),(R Z7360 u98 98),(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,Z3412,Z4430⟩,⟨⟨(R u32 Z1218 32),(R (R Z7046 u74 74) u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2408 48),(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3637,Z4710⟩⟩,⟨⟨⟨Z293,(R Z5665 u42 42),Z293,Z293⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z7185 u74 74),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2995,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2995,Z2995⟩,Z3886⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z6767 u21 21) u85 85),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨(R (R (R Z1737 u2 2) u42 42) u50 50),(R Z7296 u89 89),(R (R (R Z1737 u2 2) u42 42) u50 50),(R (R (R Z1737 u2 2) u42 42) u50 50)⟩,⟨(R (R Z3208 u110 110) u128 128),(R (R Z7706 u89 89) u116 116),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩,Z4254⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R (R Z6905 u21 21) u74 74) u85 85),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z2204,(R (R Z7405 u82 82) u116 116),Z2204,Z2204⟩,Z3456,Z4494⟩,⟨⟨(R (R Z1279 u9 9) u57 57),(R Z7087 u82 82),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2648,(R (R Z7517 u82 82) u89 89),Z2648,Z2648⟩,Z3672,Z4996⟩⟩,⟨⟨⟨Z353,(R Z5800 u42 42),Z353,Z353⟩,⟨(R u96 Z1548 96),(R (R Z7210 u74 74) u82 82),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z3032,(R (R (R Z7650 u21 21) u85 85) u98 98),Z3032,Z3032⟩,Z4030⟩,⟨⟨Z654,(R (R Z6799 u82 82) u105 105),Z654,Z654⟩,⟨(R u108 Z1853 108),(R (R Z7322 u83 83) u98 98),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7732 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4306⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z6956 u82 82),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R (R (R Z7427 u21 21) u85 85) u105 105),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3512,(R Z4562 u42 42)⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z7112 u21 21) u85 85) u116 116),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2750,(R Z7537 u82 82),Z2750,Z2750⟩,Z3762,(R Z5141 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5236,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1372,(R (R Z7117 u21 21) u85 85),Z1372,Z1372⟩,⟨Z2775,(R Z7545 u82 82),Z2775,Z2775⟩,Z3769⟩,⟨⟨Z379,(R Z6049 u83 83),Z379,Z379⟩,⟨(R u96 Z1559 96),(R (R (R Z7217 u74 74) u83 83) u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z3049 u115 115),(R (R Z7655 u21 21) u85 85),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4054⟩,⟨⟨(R Z670 u69 69),(R (R (R Z6806 u21 21) u83 83) u85 85),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1881,(R Z7330 u83 83),Z1881,Z1881⟩,⟨Z3318,(R (R Z7749 u98 98) u105 105),Z3318,Z3318⟩,Z4330⟩,⟨⟨Z1114,(R Z6962 u83 83),Z1114,Z1114⟩,⟨(R u108 Z2292 108),(R (R Z7432 u21 21) u85 85),(R u108 Z2292 108),(R u108 Z2292 108)⟩,Z3536,Z4578⟩⟩,⟨⟨⟨Z186,Z5416,Z186,Z186⟩,⟨(R u32 Z1419 32),Z7143,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u103 Z2833 103),(R (R (R Z7570 u21 21) u83 83) u85 85),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3842⟩,⟨⟨Z512,(R (R (R Z6453 u21 21) u85 85) u98 98),Z512,Z512⟩,⟨(R u96 Z1601 96),(R (R (R Z7237 u21 21) u74 74) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z3119,(R (R (R Z7671 u21 21) u85 85) u105 105),Z3119,Z3119⟩,Z4130⟩,⟨⟨Z745,(R (R Z6826 u21 21) u85 85),Z745,Z745⟩,⟨Z1960,(R (R Z7347 u89 89) u116 116),Z1960,Z1960⟩,⟨Z3352,(R Z7801 u105 105),Z3352,Z3352⟩,(R Z4396 u42 42)⟩,⟨⟨(R (R Z1196 u83 83) u85 85),(R (R Z6985 u89 89) u105 105),(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R (R Z2346 u105 105) u110 110),Z7466,(R (R Z2346 u105 105) u110 110),(R (R Z2346 u105 105) u110 110)⟩,Z3613,(R Z4670 u42 42)⟩⟩,⟨⟨⟨Z261,Z5603,Z261,Z261⟩,⟨(R u96 Z1458 96),(R Z7173 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R Z7595 u83 83) u98 98),(R (R (R Z2967 u42 42) u50 50) u57 57),(R (R (R Z2967 u42 42) u50 50) u57 57)⟩,Z3869⟩,⟨⟨Z567,(R (R Z6750 u74 74) u82 82),Z567,Z567⟩,⟨(R u96 Z1652 96),(R (R Z7265 u74 74) u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z3158,(R (R (R Z7690 u89 89) u98 98) u105 105),Z3158,Z3158⟩,Z4206⟩,⟨⟨Z830,(R Z6869 u116 116),Z830,Z830⟩,⟨(R u48 Z2047 48),Z7369,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3427,Z4450⟩,⟨⟨(R u96 Z1235 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7506 u21 21) u82 82) u85 85) u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3647,(R Z4914 u42 42)⟩⟩,⟨⟨⟨Z300,Z5693,Z300,Z300⟩,⟨(R u32 Z1521 32),(R (R Z7192 u74 74) u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z3005,(R (R (R Z7639 u21 21) u85 85) u89 89),Z3005,Z3005⟩,Z3990⟩,⟨⟨Z627,Z6777,Z627,Z627⟩,⟨(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R Z7310 u82 82) u98 98),(R (R (R Z1791 u3 3) u39 39) u51 51),(R (R (R Z1791 u3 3) u39 39) u51 51)⟩,⟨Z3234,(R (R Z7713 u89 89) u105 105),Z3234,Z3234⟩,Z4266⟩,⟨⟨Z993,(R (R Z6920 u21 21) u85 85),Z993,Z993⟩,⟨(R Z2214 u44 44),(R Z7410 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3489,Z4518⟩,⟨⟨Z1313,(R (R Z7096 u83 83) u89 89),Z1313,Z1313⟩,⟨(R u49 Z2686 49),(R (R Z7523 u82 82) u98 98),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3703,(R Z5014 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1378,(R (R Z7122 u89 89) u116 116),Z1378,Z1378⟩,⟨(R Z2782 u117 117),(R (R Z7549 u82 82) u105 105),(R Z2782 u117 117),(R Z2782 u117 117)⟩,Z3793⟩,⟨⟨Z391,Z6149,Z391,Z391⟩,⟨(R u32 Z1573 32),(R (R Z7224 u74 74) u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z3075 u44 44),(R (R Z7659 u21 21) u85 85),(R Z3075 u44 44),(R Z3075 u44 44)⟩,Z4070⟩,⟨⟨Z692,(R (R Z6811 u83 83) u105 105),Z692,Z692⟩,⟨(R Z1894 u39 39),(R (R Z7335 u21 21) u85 85),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z3322,(R (R Z7754 u98 98) u116 116),Z3322,Z3322⟩,Z4346⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z6969 u83 83),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2306,(R (R Z7438 u89 89) u116 116),Z2306,Z2306⟩,Z3555,Z4602⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5464,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1430 32),Z7150,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2865,(R (R (R Z7574 u21 21) u83 83) u85 85),Z2865,Z2865⟩,Z3852⟩,⟨⟨Z531,(R Z6525 u89 89),Z531,Z531⟩,⟨(R u96 Z1605 96),(R (R (R Z7241 u74 74) u89 89) u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z3131 u57 57),(R (R (R Z7675 u21 21) u85 85) u116 116),(R Z3131 u57 57),(R Z3131 u57 57)⟩,Z4154⟩,⟨⟨Z761,(R (R Z6833 u89 89) u116 116),Z761,Z761⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),(R Z7352 u89 89),(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,⟨Z3385,(R (R Z7820 u105 105) u116 116),Z3385,Z3385⟩,Z4406⟩,⟨⟨(R u32 Z1203 32),Z7001,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z7491 u82 82) u83 83) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3617,Z4686⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z5632 u42 42),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1478,(R (R Z7177 u74 74) u89 89),Z1478,Z1478⟩,⟨Z2983,(R (R Z7605 u83 83) u105 105),Z2983,Z2983⟩,Z3877⟩,⟨⟨(R Z588 u44 44),(R (R Z6754 u74 74) u98 98),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7278 u74 74) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3182,(R (R Z7696 u89 89) u98 98),Z3182,Z3182⟩,(R Z4226 u42 42)⟩,⟨⟨Z894,(R Z6873 u116 116),Z894,Z894⟩,⟨(R (R (R Z2107 u9 9) u42 42) u57 57),Z7395,(R (R (R Z2107 u9 9) u42 42) u57 57),(R (R (R Z2107 u9 9) u42 42) u57 57)⟩,Z3433,Z4466⟩,⟨⟨(R u96 Z1242 96),Z7066,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u113 Z2520 113),(R (R (R Z7510 u21 21) u82 82) u85 85),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3660,(R Z4959 u42 42)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u39 39),(R Z5737 u42 42),(R (R Z323 u3 3) u39 39),(R (R Z323 u3 3) u39 39)⟩,⟨(R u32 Z1531 32),(R (R (R Z7202 u74 74) u82 82) u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R (R Z7643 u21 21) u85 85) u98 98),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4006⟩,⟨⟨Z634,(R Z6787 u116 116),Z634,Z634⟩,⟨Z1821,(R (R Z7314 u82 82) u116 116),Z1821,Z1821⟩,⟨Z3250,(R (R Z7717 u89 89) u105 105),Z3250,Z3250⟩,Z4278⟩,⟨⟨Z1005,(R (R Z6934 u21 21) u85 85),Z1005,Z1005⟩,⟨Z2235,(R (R Z7416 u83 83) u105 105),Z2235,Z2235⟩,Z3498,Z4536⟩,⟨⟨Z1322,(R Z7104 u83 83),Z1322,Z1322⟩,⟨(R u49 Z2698 49),(R (R Z7527 u82 82) u98 98),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3722,Z5060⟩⟩⟩,⟨⟨⟨⟨Z141,Z5347,Z141,Z141⟩,⟨Z1405,(R Z7128 u98 98),Z1405,Z1405⟩,⟨Z2791,(R (R Z7553 u82 82) u116 116),Z2791,Z2791⟩,Z3821⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z6247 u21 21) u85 85),(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u32 Z1577 32),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u108 Z3088 108),(R (R Z7663 u21 21) u85 85),(R u108 Z3088 108),(R u108 Z3088 108)⟩,Z4082⟩,⟨⟨Z697,(R (R (R Z6818 u21 21) u85 85) u89 89),Z697,Z697⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z7339 u21 21) u85 85),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3326,(R Z7768 u98 98),Z3326,Z3326⟩,Z4362⟩,⟨⟨Z1148,(R (R Z6974 u21 21) u85 85),Z1148,Z1148⟩,⟨Z2314,(R Z7445 u98 98),Z2314,Z2314⟩,Z3564,(R Z4650 u42 42)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z5489 u42 42),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1444 96),(R Z7155 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2890 u104 104) u128 128),(R (R Z7580 u83 83) u89 89),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,Z3859⟩,⟨⟨Z539,(R Z6717 u82 82),Z539,Z539⟩,⟨Z1624,(R (R Z7246 u74 74) u89 89),Z1624,Z1624⟩,⟨Z3137,(R (R Z7681 u21 21) u85 85),Z3137,Z3137⟩,Z4174⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z6842 u98 98) u116 116),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u103 Z2022 103),(R Z7357 u98 98),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3395,Z4422⟩,⟨⟨(R u32 Z1212 32),(R (R Z7042 u74 74) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2404 48),(R (R Z7498 u82 82) u83 83),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3632,Z4698⟩⟩,⟨⟨⟨Z289,Z5638,Z289,Z289⟩,⟨Z1502,(R (R Z7182 u74 74) u116 116),Z1502,Z1502⟩,⟨Z2991,(R (R Z7619 u83 83) u116 116),Z2991,Z2991⟩,Z3881⟩,⟨⟨(R u108 Z600 108),(R Z6762 u74 74),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1733 u42 42) u50 50),(R Z7289 u74 74),(R (R Z1733 u42 42) u50 50),(R (R Z1733 u42 42) u50 50)⟩,⟨Z3193,(R Z7702 u89 89),Z3193,Z3193⟩,Z4238⟩,⟨⟨Z941,(R Z6901 u74 74),Z941,Z941⟩,⟨Z2189,(R (R Z7401 u82 82) u98 98),Z2189,Z2189⟩,Z3439,(R Z4486 u42 42)⟩,⟨⟨Z1250,(R (R (R Z7083 u21 21) u82 82) u85 85),Z1250,Z1250⟩,⟨Z2645,(R (R Z7514 u82 82) u89 89),Z2645,Z2645⟩,Z3666,Z4985⟩⟩,⟨⟨⟨(R u103 Z336 103),Z5759,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u32 Z1535 32),(R (R Z7206 u74 74) u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z3028,(R (R (R Z7647 u21 21) u85 85) u98 98),Z3028,Z3028⟩,(R Z4024 u42 42)⟩,⟨⟨Z647,(R (R Z6795 u82 82) u89 89),Z647,Z647⟩,⟨Z1831,(R Z7318 u82 82),Z1831,Z1831⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7727 u89 89),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,Z4294⟩,⟨⟨(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R Z6949 u82 82) u98 98),(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R (R Z7424 u21 21) u85 85) u98 98),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3505,Z4550⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z7109 u21 21) u85 85),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2744,(R (R Z7532 u82 82) u105 105),Z2744,Z2744⟩,Z3759,(R Z5120 u42 42)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5383 u42 42),Z161,Z161⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z7135 u98 98),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R (R Z2813 u39 39) u51 51),(R Z7565 u82 82),(R (R Z2813 u39 39) u51 51),(R (R Z2813 u39 39) u51 51)⟩,Z3829⟩,⟨⟨(R (R Z480 u2 2) u9 9),(R (R Z6361 u82 82) u98 98),(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1581 32),(R (R (R Z7233 u21 21) u74 74) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z3109,(R (R (R (R Z7667 u21 21) u85 85) u105 105) u116 116),Z3109,Z3109⟩,Z4110⟩,⟨⟨(R (R Z721 u80 80) u110 110),(R (R (R Z6822 u21 21) u85 85) u105 105),(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1934,(R (R Z7343 u89 89) u98 98),Z1934,Z1934⟩,⟨Z3335,(R Z7780 u105 105),Z3335,Z3335⟩,Z4378⟩,⟨⟨Z1173,(R (R Z6978 u21 21) u85 85),Z1173,Z1173⟩,⟨(R (R (R Z2342 u105 105) u110 110) u111 111),(R Z7449 u98 98),(R (R (R Z2342 u105 105) u110 110) u111 111),(R (R (R Z2342 u105 105) u110 110) u111 111)⟩,Z3593,(R Z4658 u42 42)⟩⟩,⟨⟨⟨Z247,Z5588,Z247,Z247⟩,⟨(R u96 Z1451 96),(R Z7161 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u113 Z2924 113),(R (R (R Z7590 u83 83) u98 98) u105 105),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3863⟩,⟨⟨(R Z560 u67 67),(R Z6725 u116 116),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1644 96),(R (R Z7256 u74 74) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z3153 u117 117),(R (R Z7686 u21 21) u85 85),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4190⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6854,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),Z7362,(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,Z3417,Z4434⟩,⟨⟨(R u32 Z1219 32),(R Z7050 u74 74),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2411 48),(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3639,Z4714⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5666,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7186 u74 74),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2996,(R (R (R Z7635 u21 21) u85 85) u89 89),Z2996,Z2996⟩,Z3951⟩,⟨⟨Z618,(R Z6768 u89 89),Z618,Z618⟩,⟨Z1765,Z7305,Z1765,Z1765⟩,⟨(R (R Z3210 u110 110) u128 128),(R Z7707 u89 89),(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩,Z4256⟩,⟨⟨Z989,(R (R Z6906 u74 74) u89 89),Z989,Z989⟩,⟨Z2205,(R Z7406 u82 82),Z2205,Z2205⟩,Z3460,Z4498⟩,⟨⟨(R (R Z1280 u9 9) u57 57),(R (R Z7088 u82 82) u105 105),(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7519 u82 82) u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3675,Z5001⟩⟩,⟨⟨⟨Z354,(R Z5801 u42 42),Z354,Z354⟩,⟨(R u96 Z1549 96),(R (R Z7212 u74 74) u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z3035,(R (R (R Z7651 u21 21) u85 85) u98 98),Z3035,Z3035⟩,Z4032⟩,⟨⟨Z660,(R (R Z6800 u82 82) u116 116),Z660,Z660⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R Z7323 u83 83),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7739 u98 98),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4310⟩,⟨⟨Z1095,(R Z6957 u82 82),Z1095,Z1095⟩,⟨(R u112 (R u108 Z2281 108) 112),(R (R (R Z7428 u21 21) u85 85) u116 116),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,Z3515,(R Z4564 u42 42)⟩,⟨⟨Z1360,(R (R Z7113 u21 21) u85 85),Z1360,Z1360⟩,⟨Z2754,(R (R Z7539 u82 82) u105 105),Z2754,Z2754⟩,Z3763,(R Z5158 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5242,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1374,(R (R Z7118 u89 89) u98 98),Z1374,Z1374⟩,⟨Z2776,(R (R (R Z7546 u82 82) u105 105) u116 116),Z2776,Z2776⟩,Z3771⟩,⟨⟨Z380,(R Z6051 u83 83),Z380,Z380⟩,⟨(R u96 Z1560 96),(R (R (R Z7220 u74 74) u83 83) u105 105),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z3051 u115 115),(R (R Z7656 u21 21) u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4058⟩,⟨⟨Z671,(R (R Z6807 u83 83) u89 89),Z671,Z671⟩,⟨Z1891,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1891,Z1891⟩,⟨Z3319,(R (R Z7750 u98 98) u105 105),Z3319,Z3319⟩,Z4334⟩,⟨⟨(R Z1119 u21 21),(R Z6963 u83 83),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2295,(R (R Z7433 u21 21) u85 85),Z2295,Z2295⟩,Z3540,Z4582⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5421,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1420 32),(R Z7145 u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R (R (R Z7571 u21 21) u83 83) u85 85) u105 105),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3847⟩,⟨⟨Z518,(R (R Z6461 u21 21) u85 85),Z518,Z518⟩,⟨(R u96 Z1602 96),(R (R (R Z7238 u74 74) u89 89) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z3120,(R (R (R Z7672 u21 21) u85 85) u105 105),Z3120,Z3120⟩,Z4138⟩,⟨⟨Z747,(R (R Z6827 u21 21) u85 85),Z747,Z747⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),(R Z7348 u89 89),(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,⟨Z3366,(R Z7807 u116 116),Z3366,Z3366⟩,Z4398⟩,⟨⟨(R (R Z1197 u83 83) u85 85),(R Z6989 u89 89),(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2350 48),(R Z7474 u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3614,Z4674⟩⟩,⟨⟨⟨Z262,(R Z5610 u42 42),Z262,Z262⟩,⟨Z1463,(R (R Z7174 u74 74) u82 82),Z1463,Z1463⟩,⟨(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R Z7598 u83 83) u105 105),(R (R (R Z2970 u42 42) u50 50) u57 57),(R (R (R Z2970 u42 42) u50 50) u57 57)⟩,Z3873⟩,⟨⟨Z568,(R (R Z6751 u74 74) u83 83),Z568,Z568⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R (R Z7272 u74 74) u105 105) u116 116),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z3179,(R (R (R Z7691 u89 89) u98 98) u116 116),Z3179,Z3179⟩,Z4210⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6870 u116 116),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u48 Z2048 48),Z7375,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3428,Z4454⟩,⟨⟨(R u96 Z1236 96),(R Z7058 u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u113 Z2510 113),(R (R (R Z7507 u21 21) u82 82) u85 85),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3649,(R Z4930 u42 42)⟩⟩,⟨⟨⟨Z303,Z5719,Z303,Z303⟩,⟨(R u32 Z1522 32),(R (R Z7196 u74 74) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z3006,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3006,Z3006⟩,Z3994⟩,⟨⟨Z628,(R (R Z6781 u21 21) u85 85),Z628,Z628⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7311 u82 82),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨Z3235,(R (R Z7714 u89 89) u105 105),Z3235,Z3235⟩,Z4270⟩,⟨⟨Z999,Z6923,Z999,Z999⟩,⟨(R u108 Z2223 108),(R (R (R Z7411 u21 21) u83 83) u85 85),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3493,(R Z4526 u42 42)⟩,⟨⟨Z1315,(R (R Z7097 u83 83) u98 98),Z1315,Z1315⟩,⟨(R u49 Z2687 49),(R (R (R Z7524 u82 82) u98 98) u105 105),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3704,(R Z5022 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5342,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1380,(R Z7124 u89 89),Z1380,Z1380⟩,⟨(R Z2783 u117 117),(R (R Z7550 u82 82) u105 105),(R Z2783 u117 117),(R Z2783 u117 117)⟩,Z3794⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6151,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u32 Z1574 32),(R (R Z7225 u74 74) u83 83),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z3077 u44 44),(R (R (R Z7660 u21 21) u85 85) u105 105),(R Z3077 u44 44),(R Z3077 u44 44)⟩,Z4074⟩,⟨⟨Z693,(R (R Z6812 u83 83) u116 116),Z693,Z693⟩,⟨Z1896,(R (R (R Z7336 u21 21) u85 85) u105 105),Z1896,Z1896⟩,⟨Z3323,(R (R Z7755 u98 98) u116 116),Z3323,Z3323⟩,Z4350⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2308,(R Z7439 u89 89),Z2308,Z2308⟩,Z3559,Z4606⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5466 u42 42),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1431 32),(R (R Z7152 u105 105) u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2866,(R (R (R Z7575 u21 21) u83 83) u85 85),Z2866,Z2866⟩,Z3854⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6701,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1606 96),(R (R (R Z7242 u74 74) u89 89) u116 116),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z3132,(R (R (R Z7676 u21 21) u85 85) u116 116),Z3132,Z3132⟩,(R Z4162 u42 42)⟩,⟨⟨Z762,(R Z6836 u89 89),Z762,Z762⟩,⟨(R u103 Z2015 103),(R Z7353 u98 98),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3392,(R (R Z7821 u105 105) u116 116),Z3392,Z3392⟩,Z4410⟩,⟨⟨(R u32 Z1206 32),(R (R Z7039 u74 74) u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2363 48),(R (R Z7493 u82 82) u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3618,Z4690⟩⟩,⟨⟨⟨Z286,(R Z5634 u42 42),Z286,Z286⟩,⟨Z1485,(R (R Z7178 u74 74) u98 98),Z1485,Z1485⟩,⟨Z2984,(R Z7611 u83 83),Z2984,Z2984⟩,Z3878⟩,⟨⟨(R Z590 u44 44),(R Z6755 u74 74),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7279 u74 74) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3184,(R Z7697 u89 89),Z3184,Z3184⟩,Z4230⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z6889 u21 21) u85 85),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z2108 u9 9) u42 42) u57 57),Z7397,(R (R (R Z2108 u9 9) u42 42) u57 57),(R (R (R Z2108 u9 9) u42 42) u57 57)⟩,Z3434,Z4470⟩,⟨⟨(R u96 Z1244 96),(R Z7069 u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R Z7511 u21 21) u82 82) u85 85),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,Z3661,Z4980⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u39 39),Z5738,(R (R Z326 u3 3) u39 39),(R (R Z326 u3 3) u39 39)⟩,⟨(R u32 Z1532 32),(R (R (R (R Z7203 u21 21) u74 74) u82 82) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R (R Z7644 u21 21) u85 85) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4010⟩,⟨⟨Z638,Z6791,Z638,Z638⟩,⟨Z1822,(R Z7315 u82 82),Z1822,Z1822⟩,⟨Z3252,(R (R Z7720 u89 89) u116 116),Z3252,Z3252⟩,(R Z4286 u42 42)⟩,⟨⟨Z1014,(R Z6936 u98 98),Z1014,Z1014⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z7421 u83 83),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,Z3500,Z4538⟩,⟨⟨Z1325,(R Z7105 u83 83),Z1325,Z1325⟩,⟨Z2734,(R (R Z7528 u82 82) u98 98),Z2734,Z2734⟩,Z3735,(R Z5081 u42 42)⟩⟩⟩,⟨⟨⟨⟨Z158,Z5352,Z158,Z158⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z7129 u98 98),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2796,(R (R Z7555 u82 82) u116 116),Z2796,Z2796⟩,Z3823⟩,⟨⟨(R u65 Z443 65),(R (R (R Z6355 u21 21) u82 82) u85 85),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1578 32),(R (R (R Z7230 u21 21) u74 74) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u108 Z3094 108),(R (R Z7664 u21 21) u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩,(R Z4094 u42 42)⟩,⟨⟨Z705,(R (R (R Z6819 u21 21) u85 85) u98 98),Z705,Z705⟩,⟨Z1924,(R (R Z7340 u21 21) u85 85),Z1924,Z1924⟩,⟨Z3327,(R Z7769 u105 105),Z3327,Z3327⟩,Z4366⟩,⟨⟨Z1155,(R (R (R Z6975 u21 21) u85 85) u105 105),Z1155,Z1155⟩,⟨Z2315,(R (R Z7446 u98 98) u105 105),Z2315,Z2315⟩,Z3575,(R Z4652 u42 42)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5492 u42 42),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1445 96),(R Z7156 u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R (R Z2891 u104 104) u116 116) u128 128),(R (R (R Z7581 u83 83) u89 89) u105 105),(R (R (R Z2891 u104 104) u116 116) u128 128),(R (R (R Z2891 u104 104) u116 116) u128 128)⟩,Z3860⟩,⟨⟨Z544,(R Z6718 u83 83),Z544,Z544⟩,⟨(R u32 Z1638 32),(R (R (R Z7250 u74 74) u98 98) u105 105),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z3138,(R (R Z7682 u21 21) u85 85),Z3138,Z3138⟩,Z4178⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z6843 u98 98),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z7358 u98 98),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,Z3397,Z4424⟩,⟨⟨(R u32 Z1215 32),(R (R Z7043 u74 74) u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2405 48),(R (R Z7499 u82 82) u83 83),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3633,Z4702⟩⟩,⟨⟨⟨Z291,(R Z5656 u42 42),Z291,Z291⟩,⟨Z1508,(R Z7183 u74 74),Z1508,Z1508⟩,⟨Z2993,(R (R Z7621 u83 83) u116 116),Z2993,Z2993⟩,Z3883⟩,⟨⟨(R u108 Z601 108),(R Z6765 u82 82),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z7294 u83 83),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R Z3206 u128 128),(R Z7703 u89 89),(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4242⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R Z6902 u74 74),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z2200,(R Z7403 u82 82),Z2200,Z2200⟩,Z3446,Z4490⟩,⟨⟨Z1255,(R (R Z7084 u82 82) u89 89),Z1255,Z1255⟩,⟨Z2646,(R (R (R Z7515 u82 82) u89 89) u105 105),Z2646,Z2646⟩,Z3668,Z4990⟩⟩,⟨⟨⟨(R u103 Z346 103),(R Z5768 u42 42),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u96 Z1546 96),(R (R (R Z7208 u74 74) u82 82) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z3029,(R (R (R Z7648 u21 21) u85 85) u98 98),Z3029,Z3029⟩,Z4026⟩,⟨⟨Z648,(R (R Z6796 u82 82) u98 98),Z648,Z648⟩,⟨Z1834,(R (R (R Z7320 u21 21) u83 83) u85 85),Z1834,Z1834⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7729 u89 89),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,Z4298⟩,⟨⟨(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R Z6953 u82 82) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R (R Z7425 u21 21) u85 85),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,Z3506,Z4554⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z7110 u21 21) u85 85),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2748,(R (R Z7533 u82 82) u116 116),Z2748,Z2748⟩,Z3760,Z5122⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z5397 u42 42),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1413,(R Z7136 u98 98),Z1413,Z1413⟩,⟨(R u103 Z2821 103),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3830⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u42 42),(R Z6393 u82 82),(R (R (R Z481 u2 2) u9 9) u42 42),(R (R (R Z481 u2 2) u9 9) u42 42)⟩,⟨(R u32 Z1582 32),(R (R (R Z7234 u21 21) u74 74) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z3113,(R (R (R Z7668 u21 21) u85 85) u105 105),Z3113,Z3113⟩,Z4114⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z6823 u21 21) u85 85) u116 116),(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨Z1941,(R Z7344 u89 89),Z1941,Z1941⟩,⟨Z3337,(R Z7783 u116 116),Z3337,Z3337⟩,Z4382⟩,⟨⟨Z1184,(R (R Z6979 u21 21) u85 85),Z1184,Z1184⟩,⟨(R (R (R Z2343 u105 105) u110 110) u111 111),(R Z7450 u98 98),(R (R (R Z2343 u105 105) u110 110) u111 111),(R (R (R Z2343 u105 105) u110 110) u111 111)⟩,Z3594,(R Z4660 u42 42)⟩⟩,⟨⟨⟨Z255,(R Z5591 u42 42),Z255,Z255⟩,⟨(R u96 Z1452 96),Z7165,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u113 Z2930 113),(R (R (R Z7591 u83 83) u98 98) u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3864⟩,⟨⟨(R Z562 u67 67),Z6726,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1645 96),(R (R Z7258 u74 74) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R Z3155 u117 117),(R (R Z7687 u21 21) u85 85),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z4192⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6863 u105 105) u116 116),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7363 u105 105),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3418,(R Z4442 u42 42)⟩,⟨⟨(R u32 Z1221 32),(R Z7051 u74 74),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 (R Z2471 u44 44) 48),(R (R (R Z7503 u21 21) u82 82) u85 85),(R u48 (R Z2471 u44 44) 48),(R u48 (R Z2471 u44 44) 48)⟩,Z3641,Z4718⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5673 u42 42),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7187 u74 74),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2997,(R (R (R (R Z7636 u21 21) u85 85) u89 89) u105 105),Z2997,Z2997⟩,Z3974⟩,⟨⟨Z621,Z6770,Z621,Z621⟩,⟨(R (R Z1786 u39 39) u51 51),(R (R Z7307 u82 82) u83 83),(R (R Z1786 u39 39) u51 51),(R (R Z1786 u39 39) u51 51)⟩,⟨Z3211,(R Z7709 u89 89),Z3211,Z3211⟩,Z4258⟩,⟨⟨Z990,(R (R Z6907 u74 74) u98 98),Z990,Z990⟩,⟨Z2206,(R Z7407 u82 82),Z2206,Z2206⟩,Z3462,Z4502⟩,⟨⟨Z1307,(R (R Z7089 u82 82) u116 116),Z1307,Z1307⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7520 u82 82) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3697,(R Z5005 u42 42)⟩⟩,⟨⟨⟨Z374,Z5955,Z374,Z374⟩,⟨(R u96 Z1556 96),(R (R Z7214 u74 74) u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z3044,(R (R Z7652 u21 21) u85 85),Z3044,Z3044⟩,Z4038⟩,⟨⟨(R Z665 u69 69),(R Z6802 u82 82),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1871,(R Z7324 u83 83),Z1871,Z1871⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7741 u98 98) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z4314⟩,⟨⟨Z1108,(R (R (R Z6959 u21 21) u83 83) u85 85),Z1108,Z1108⟩,⟨(R u112 (R u108 Z2285 108) 112),(R (R Z7429 u21 21) u85 85),(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,Z3527,Z4566⟩,⟨⟨Z1362,(R (R Z7114 u21 21) u85 85),Z1362,Z1362⟩,⟨Z2771,(R (R Z7540 u82 82) u116 116),Z2771,Z2771⟩,Z3764,(R Z5172 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26686 ok26686)
