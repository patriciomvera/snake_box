import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s19513 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 7379400274593406222360) (lf 1204363) (lf 1204363)) (node (lf 8120639541) (lf 747680010642702358) (lf 8120639541) (lf 8120639541)) (lf 122610245066955) (lf 3293511)) (node (node (lf 5704491033) (lf 8043600158137004769310) (lf 5704491033) (lf 5704491033)) (node (lf 1548449) (lf 693636809342795798) (lf 1548449) (lf 1548449)) (lf 136905372803241) (lf 3539325)) (node (node (lf 52231030431767) (lf 981902374967394390) (lf 52231030431767) (lf 52231030431767)) (node (lf 130305886871693) (lf 11140481062) (lf 130305886871693) (lf 130305886871693)) (lf 139104933028021) (lf 89620801896478)) (node (node (lf 12819226791) (lf 17248600134) (lf 12819226791) (lf 12819226791)) (node (lf 7852433491) (lf 111058862293034) (lf 7852433491) (lf 7852433491)) (lf 2105473) (lf 981884785264377910))) (node (node (node (lf 10403029131) (lf 7896161310237346398232) (lf 10403029131) (lf 10403029131)) (node (lf 4228276267) (lf 1114234) (lf 4228276267) (lf 4228276267)) (lf 1826911) (lf 3227987)) (node (node (lf 100615985504407) (lf 981877086199955496) (lf 100615985504407) (lf 100615985504407)) (node (lf 116561655931074) (lf 747680009703178262) (lf 116561655931074) (lf 116561655931074)) (lf 1925323) (lf 954852740864573456)) (node (node (lf 8191210140627843072142) (lf 1319048) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893198023) (lf 13556596786) (lf 13893198023) (lf 13893198023)) (lf 136905775538359) (lf 783720904101576748)) (node (node (lf 11879702697) (lf 141300800765994) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215151126) (lf 945864786552963142) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211535) (lf 1135017068199903304))) (node (node (node (lf 918828892453732493) (lf 9297870667660967264284) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12685058221) (lf 1044943974328762438) (lf 12685058221) (lf 12685058221)) (lf 778329) (lf 3228003)) (node (node (lf 972865490711134344) (lf 9298239972726016966702) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 114912455614661) (lf 1107993270539960342) (lf 114912455614661) (lf 114912455614661)) (lf 1135039063399416012) (lf 927831143637172248)) (node (node (lf 100617059377319) (lf 17248141326) (lf 100617059377319) (lf 100617059377319)) (node (lf 7583965261) (lf 134154512400466) (lf 7583965261) (lf 7583965261)) (lf 136905775456441) (lf 918829992434565166)) (node (node (lf 134153036562613) (lf 17247977522) (lf 134153036562613) (lf 134153036562613)) (lf 8191327264458147414166) (lf 3375389) (lf 963886879429279828))) (node (node (node (lf 1187857) (lf 900805695837372444) (lf 1187857) (lf 1187857)) (node (lf 8523341855) (lf 129751768203306) (lf 8523341855) (lf 8523341855)) (lf 1153043564894748832) (lf 3252619)) (node (node (lf 981871590655615114) (lf 1080963974583681078) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1486246157188956235) (lf 747682208726433818) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 16175177905) (lf 981874339434151964)) (node (node (lf 1044936280432255112) (lf 88521021145114) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1728595) (lf 7748524314949199642662) (lf 1728595) (lf 1728595)) (lf 68727732084845) (lf 954862087988478004)) (node (node (lf 135802102669463) (lf 141301338030162) (lf 135802102669463) (lf 135802102669463)) (lf 14564384981) (lf 3391789) (lf 1135039058432458864)))) (node (node (node (node (lf 1597587) (lf 8043483061248158040088) (lf 1597587) (lf 1597587)) (node (lf 12416639157) (lf 1107967980832997398) (lf 12416639157) (lf 12416639157)) (lf 122060489244874) (lf 3490121)) (node (node (lf 5704687645) (lf 8043708244528061857822) (lf 5704687645) (lf 5704687645)) (node (lf 2105529) (lf 10066739222) (lf 2105529) (lf 2105529)) (lf 136355549880488) (lf 3441023)) (node (node (lf 86441664369572614550798350) (lf 9298239996915272777818) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 936861435992506508) (lf 11141070886) (lf 936861435992506508) (lf 936861435992506508)) (lf 1135043461982863540) (lf 819747502097350696)) (node (node (lf 1450033) (lf 17248911468) (lf 1450033) (lf 1450033)) (node (lf 134704738771141) (lf 111063828348978) (lf 134704738771141) (lf 134704738771141)) (lf 1056881) (lf 1135007172595253302))) (node (node (node (lf 13624369291) (lf 6198817663272125448220) (lf 13624369291) (lf 13624369291)) (node (lf 8254808091) (lf 1107976776926019622) (lf 8254808091) (lf 8254808091)) (lf 6376054863) (lf 3473751)) (node (node (lf 118208171532435) (lf 9297942734051098345516) (lf 118208171532435) (lf 118208171532435)) (node (lf 179225630408775) (lf 1098960780235456534) (lf 179225630408775) (lf 179225630408775)) (lf 62129722466349) (lf 734172511369134104)) (node (node (lf 270361) (lf 141303082975340) (lf 270361) (lf 270361)) (node (lf 13893197967) (lf 16509747250) (lf 13893197967) (lf 13893197967)) (lf 136356019716278) (lf 918828892922937388)) (node (node (lf 11879686289) (lf 141303619682346) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 7748542346939895201862) (lf 119311441748119) (lf 119311441748119)) (lf 3440913) (lf 963882481382768716))) (node (node (node (lf 43433863553039) (lf 9297933718055750565916) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091053) (lf 10067476502) (lf 16980091053) (lf 16980091053)) (lf 1056857) (lf 3211625)) (node (node (lf 1269787) (lf 7822320306140008218676) (lf 1269787) (lf 1269787)) (node (lf 119310502125705) (lf 9076707893861119770646) (lf 119310502125705) (lf 119310502125705)) (lf 1135039063399170220) (lf 981874339165716504)) (node (node (lf 1384489) (lf 1157552657113350158) (lf 1384489) (lf 1384489)) (node (lf 7583965201) (lf 15570255976) (lf 7583965201) (lf 7583965201)) (lf 136905641107641) (lf 981880387217866798)) (node (node (lf 134153036562613) (lf 141302815031400) (lf 134153036562613) (lf 134153036562613)) (lf 9076798001593970114710) (lf 3440927) (lf 1117009266760155220))) (node (node (node (lf 79724190736521) (lf 8043735265026314502172) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015575691422) (lf 135253084700790) (lf 105015575691422) (lf 105015575691422)) (lf 1925283) (lf 3424633)) (node (node (lf 6241624093) (lf 9298077857433082495048) (lf 6241624093) (lf 6241624093)) (node (lf 8043708269824413548682) (lf 1107970178647736346) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16443662547) (lf 783715955963707422)) (node (node (lf 11068532865974057410602) (lf 1157552657918656538) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 185823505580115) (lf 909818392381833254) (lf 185823505580115) (lf 185823505580115)) (lf 114852675792889672121417788) (lf 981883685752750132)) (node (node (lf 855785096552431766) (lf 1157560360003092588) (lf 855785096552431766) (lf 855785096552431766)) (lf 14564368585) (lf 3309875) (lf 1135043456478969976)))) (node (node (node (node (lf 110512261177481) (lf 7379508360984463310872) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622761) (lf 1114154) (lf 12416622761) (lf 12416622761)) (lf 6241869909) (lf 3293515)) (node (node (lf 47830836387863) (lf 9150566932148176764958) (lf 47830836387863) (lf 47830836387863)) (node (lf 9445588753034933305504) (lf 115458787917846) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 8255283307) (lf 734170311808974864)) (node (node (lf 122606218076311) (lf 1135026961321525338) (lf 122606218076311) (lf 122606218076311)) (node (lf 43435743043599) (lf 13556596778) (lf 43435743043599) (lf 43435743043599)) (lf 2023543) (lf 954855490918711336)) (node (node (lf 7583703087) (lf 999457) (lf 7583703087) (lf 7583703087)) (node (lf 134154714497220) (lf 1098987168514752562) (lf 134154714497220) (lf 134154714497220)) (lf 3252619) (lf 918844288233209928))) (node (node (node (lf 112710479093899) (lf 6715326497336932417564) (lf 112710479093899) (lf 112710479093899)) (node (lf 499757) (lf 135249057988650) (lf 499757) (lf 499757)) (lf 8523603999) (lf 3408225)) (node (node (lf 963857191877664914) (lf 7527172396562072010796) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 963883583378350274) (lf 891795194289471510) (lf 963883583378350274) (lf 963883583378350274)) (lf 13429788191944845393964) (lf 783715955561054232)) (node (node (lf 1319065) (lf 1319052) (lf 1319065) (lf 1319065)) (node (lf 14966972559) (lf 14094467154) (lf 14966972559) (lf 14966972559)) (lf 66528440393833) (lf 981891932693938220)) (node (node (lf 16174686353) (lf 13154656306) (lf 16174686353) (lf 16174686353)) (node (lf 122609976631495) (lf 1107994368172539974) (lf 122609976631495) (lf 122609976631495)) (lf 3211543) (lf 1135019267223158860))) (node (node (node (lf 96217938927759) (lf 7822230220953321111580) (lf 96217938927759) (lf 96217938927759)) (node (lf 516143) (lf 84671791579162) (lf 516143) (lf 516143)) (lf 1827025) (lf 3441009)) (node (node (lf 6107160603) (lf 954862085505450036) (lf 6107160603) (lf 6107160603)) (node (lf 128106595131529) (lf 91269800181786) (lf 128106595131529) (lf 128106595131529)) (lf 16108044462) (lf 783715955829489692)) (node (node (lf 1333122668064800809) (lf 141296774627342) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 14027448465) (lf 891803990382493734) (lf 14027448465) (lf 14027448465)) (lf 9445854497302812229816) (lf 1135002774548742190)) (node (node (lf 30239992635415) (lf 135253084520481) (lf 30239992635415) (lf 30239992635415)) (lf 8120901719) (lf 3211559) (lf 981902379597906006))) (node (node (node (lf 7674638256168252850316) (lf 9298140883638609985564) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 96718788214909369626001440) (lf 9529802766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 133056612024482) (lf 3539321)) (node (node (lf 846764701413228684) (lf 1135017065716875336) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1679437) (lf 107762475286554) (lf 1679437) (lf 1679437)) (lf 68727597867061) (lf 927831144039825438)) (node (node (lf 103365905588364) (lf 11141128230) (lf 103365905588364) (lf 103365905588364)) (node (lf 120410819158163) (lf 13153746986) (lf 120410819158163) (lf 120410819158163)) (lf 1153060609204256956) (lf 1135006073083625524)) (node (node (lf 9076653869361651826838) (lf 1147016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14564270233) (lf 3408193) (lf 5829873768000938803216)))) (node (node (node (node (lf 109962438246537) (lf 810731504266543128) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622825) (lf 14093975634) (lf 16711622825) (lf 16711622825)) (lf 8389369941) (lf 3457357)) (node (node (lf 1252047979033116695) (lf 1080950780444147742) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1728707) (lf 747680004871340054) (lf 1728707) (lf 1728707)) (lf 8255266859) (lf 810737552788455440)) (node (node (lf 122606218043535) (lf 1135043453995942008) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027448519) (lf 16509747242) (lf 14027448519) (lf 14027448519)) (lf 69826975031351) (lf 1080956280485314600)) (node (node (lf 3288670225) (lf 1157559255793827878) (lf 3288670225) (lf 3288670225)) (node (lf 47834326425623) (lf 1108000964973576242) (lf 47834326425623) (lf 47834326425623)) (lf 3482023) (lf 963880282359513160))) (node (node (node (lf 112711552966797) (lf 7822131141761518780444) (lf 112711552966797) (lf 112711552966797)) (node (lf 8389107765) (lf 135249057988658) (lf 8389107765) (lf 8389107765)) (lf 14967038159) (lf 3514795)) (node (node (lf 10330573028833030774806) (lf 9298140892434703007788) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1646665) (lf 1107967979624480790) (lf 1646665) (lf 1646665)) (lf 139104396091597) (lf 900809545872900120)) (node (node (lf 30239724216359) (lf 141303083008108) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465225) (lf 135253218738246) (lf 5436465225) (lf 5436465225)) (lf 136905775554793) (lf 810743601377476654)) (node (node (lf 64325255864371) (lf 141303082745906) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164759) (lf 1108019656939978868) (lf 135804116164759) (lf 135804116164759)) (lf 3424537) (lf 1080977171206242382))) (node (node (node (lf 783713206245908618) (lf 7379517370382741323804) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 4228309023) (lf 16509927542) (lf 4228309023) (lf 4228309023)) (lf 2105561) (lf 3539313)) (node (node (lf 120407194820755) (lf 918834387998048310) (lf 120407194820755) (lf 120407194820755)) (node (lf 8560262142083443753096) (lf 115459056353306) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13577380161132188794928) (lf 918841536836894748)) (node (node (lf 828759099802173576) (lf 1157559254720086038) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16174948553) (lf 945863685028069414) (lf 16174948553) (lf 16174948553)) (lf 8389615723) (lf 900818892459933748)) (node (node (lf 65425170161703) (lf 141300532723782) (lf 65425170161703) (lf 65425170161703)) (lf 5973385241) (lf 3522857) (lf 117658683949142))) (node (node (node (lf 14161207443) (lf 8043537107742221467678) (lf 14161207443) (lf 14161207443)) (node (lf 1564833) (lf 107761669390350) (lf 1564833) (lf 1564833)) (lf 62129453998121) (lf 3391869)) (node (node (lf 52228882915351) (lf 1135020364251758670) (lf 52228882915351) (lf 52228882915351)) (node (lf 114912724082885) (lf 891797396802551834) (lf 114912724082885) (lf 114912724082885)) (lf 139104933028083) (lf 981891931754414110)) (node (node (lf 129754989961356) (lf 409633) (lf 129754989961356) (lf 129754989961356)) (node (lf 8929188018558074372242) (lf 909835981346619434) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 14093889002893577470014) (lf 918834390481076278)) (node (node (lf 3825655849) (lf 747675612596191246) (lf 3825655849) (lf 3825655849)) (lf 67626072694859) (lf 3522881) (lf 9298239956233342550032))))) (node (node (node (node (node (lf 1335435) (lf 7526974227183351070744) (lf 1335435) (lf 1335435)) (node (lf 3825541145) (lf 82472499232790) (lf 3825541145) (lf 3825541145)) (lf 122610245066907) (lf 3342663)) (node (node (lf 434201) (lf 819742002056183838) (lf 434201) (lf 434201)) (node (lf 2105533) (lf 9076491721079005593622) (lf 2105533) (lf 2105533)) (lf 132506789159081) (lf 3359103)) (node (node (lf 86440483642843358226989070) (lf 9298239994716249522262) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 130306155323589) (lf 13154697254) (lf 130306155323589) (lf 130306155323589)) (lf 136905641074869) (lf 774711505823563816)) (node (node (lf 11745419407) (lf 17248632906) (lf 11745419407) (lf 11745419407)) (node (lf 119311307530437) (lf 1098993765584617514) (lf 119311307530437) (lf 119311307530437)) (lf 1056895) (lf 981891933365026870))) (node (node (node (lf 13624254603) (lf 954846692342661144) (lf 13624254603) (lf 13624254603)) (node (lf 4228210715) (lf 91268592320550) (lf 4228210715) (lf 4228210715)) (lf 6376087639) (lf 3277139)) (node (node (lf 118208171548823) (lf 9298239969427482083368) (lf 118208171548823) (lf 118208171548823)) (node (lf 116561924366530) (lf 82466727870486) (lf 116561924366530) (lf 116561924366530)) (lf 1941613) (lf 963859940119330832)) (node (node (lf 1318945) (lf 9127862322) (lf 1318945) (lf 1318945)) (node (lf 113813078204559) (lf 14093533234) (lf 113813078204559) (lf 113813078204559)) (lf 136905775308983) (lf 810742501865848876)) (node (node (lf 11879702673) (lf 141301337702442) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038939215052822) (lf 945866985576218698) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3244303) (lf 109962102554696))) (node (node (node (lf 1171471) (lf 711654511487467548) (lf 1171471) (lf 1171471)) (node (lf 12685058205) (lf 108860778954822) (lf 12685058205) (lf 12685058205)) (lf 778321) (lf 3260771)) (node (node (lf 972878685320454294) (lf 1080959576537169966) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 119310502125765) (lf 9076689879462610255894) (lf 119310502125765) (lf 119310502125765)) (lf 1135039063399415980) (lf 954852741401444376)) (node (node (lf 95668787273890) (lf 141296773971982) (lf 95668787273890) (lf 95668787273890)) (node (lf 5436448785) (lf 135254024044626) (lf 5436448785) (lf 5436448785)) (lf 136905775325369) (lf 927837191689322542)) (node (node (lf 134153036562613) (lf 141300533329990) (lf 134153036562613) (lf 134153036562613)) (lf 9076798002144061571222) (lf 3391773) (lf 981901277938794580))) (node (node (node (lf 1225005489071464462) (lf 8043699236229295472668) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 12819292335) (lf 129751768203314) (lf 12819292335) (lf 12819292335)) (lf 2900074) (lf 3277175)) (node (node (lf 981870491076804746) (lf 1116992771602710582) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1486246157188972619) (lf 107762474631194) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 16175145169) (lf 981891931620196380)) (node (node (lf 3154485291) (lf 141297579278362) (lf 3154485291) (lf 3154485291)) (node (lf 50033618231379) (lf 9076689888258703278118) (lf 50033618231379) (lf 50033618231379)) (lf 68727329366109) (lf 954870335466537012)) (node (node (lf 135802505322663) (lf 1157554862176436328) (lf 135802505322663) (lf 135802505322663)) (lf 14564384969) (lf 3457325) (lf 1135039060579942512)))) (node (node (node (node (lf 106663500726410) (lf 702645113209454616) (lf 106663500726410) (lf 106663500726410)) (node (lf 12416639145) (lf 82472499888150) (lf 12416639145) (lf 12416639145)) (lf 999919527894007962) (lf 3539273)) (node (node (lf 696373) (lf 8043735266125826129950) (lf 696373) (lf 696373)) (node (lf 1450145) (lf 13154566166) (lf 1450145) (lf 1450145)) (lf 131957033337000) (lf 3473791)) (node (node (lf 86441664369572614550765582) (lf 1080983765792981082) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1062963875027697804) (lf 409642) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1117027414004367540) (lf 900812295390167080)) (node (node (lf 3288719405) (lf 17248977012) (lf 3288719405) (lf 3288719405)) (node (lf 1098997070630109380) (lf 115461874925618) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2105597) (lf 100066497904694))) (node (node (node (lf 95117487743115) (lf 6346391615862070296604) (lf 95117487743115) (lf 95117487743115)) (node (lf 8254742555) (lf 91268592910374) (lf 8254742555) (lf 8254742555)) (lf 8523604055) (lf 3490135)) (node (node (lf 118209782145171) (lf 7822230229749414133804) (lf 118209782145171) (lf 118209782145171)) (node (lf 179226167279687) (lf 1107967979624415254) (lf 179226167279687) (lf 179226167279687)) (lf 68726792233005) (lf 734173610880778264)) (node (node (lf 270353) (lf 141303619846260) (lf 270353) (lf 270353)) (node (lf 14966972615) (lf 999474) (lf 14966972615) (lf 14966972615)) (lf 1117028513516011702) (lf 927836092177694764)) (node (node (lf 16174686381) (lf 141303753916458) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415303) (lf 909835984567877702) (lf 135804250415303) (lf 135804250415303)) (lf 3457297) (lf 981896879892283468))) (node (node (node (lf 43433863667727) (lf 8043564128240474112028) (lf 43433863667727) (lf 43433863667727)) (node (lf 16980091037) (lf 84671790923802) (lf 16980091037) (lf 16980091037)) (lf 1056849) (lf 3178861)) (node (node (lf 2080612379) (lf 7822338320538517733428) (lf 2080612379) (lf 2080612379)) (node (lf 128106595147913) (lf 9076743922658138800150) (lf 128106595147913) (lf 128106595147913)) (lf 16174932143) (lf 1116982327987077144)) (node (node (lf 57727649128487) (lf 1157554856136638478) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448525) (lf 15838691436) (lf 14027448525) (lf 14027448525)) (lf 136904835801273) (lf 981891932828155950)) (node (node (lf 1499191) (lf 141303083466860) (lf 1499191) (lf 1499191)) (lf 1777753) (lf 3473695) (lf 1135023665269669972))) (node (node (node (lf 114908697059469) (lf 954848891365916700) (lf 114908697059469) (lf 114908697059469)) (node (lf 516153) (lf 13154484346) (lf 516153) (lf 516153)) (lf 1990851) (lf 3449251)) (node (node (lf 10478164998020239958042) (lf 9298140907827865796680) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 8634004080183119200394) (lf 84670583029786) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577880275) (lf 810737553727979550)) (node (node (lf 1351139265865973805) (lf 1157560354500165658) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 185823505596499) (lf 9076743931454231822374) (lf 185823505596499) (lf 185823505596499)) (lf 114852675792886373586534460) (lf 981891933230809140)) (node (node (lf 1107989974287311014) (lf 129753177604204) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16711885013) (lf 3359031) (lf 136350381621368)))) (node (node (node (node (lf 110512261243017) (lf 7527082313574408159256) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622745) (lf 1114162) (lf 12416622745) (lf 12416622745)) (lf 6241869901) (lf 3342667)) (node (node (lf 47832447000599) (lf 9298140884738121613342) (lf 47832447000599) (lf 47832447000599)) (node (lf 1614019) (lf 135249997512726) (lf 1614019) (lf 1614019)) (lf 7315742795) (lf 756694357259911184)) (node (node (lf 105014032031887) (lf 9298276037806919712880) (lf 105014032031887) (lf 105014032031887)) (node (lf 12322848423588720590862) (lf 14093533226) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 69827109511255) (lf 963862690173468712)) (node (node (lf 3288703017) (lf 1319034) (lf 3288703017) (lf 3288703017)) (node (lf 134154915848388) (lf 1107994367903711282) (lf 134154915848388) (lf 134154915848388)) (lf 3350935) (lf 927851485340483656))) (node (node (node (lf 95118293082253) (lf 7379409283991684235292) (lf 95118293082253) (lf 95118293082253)) (node (lf 499741) (lf 13154451506) (lf 499741) (lf 499741)) (lf 14967070935) (lf 3440993)) (node (node (lf 963870386017198226) (lf 918828890439909420) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 113263121064130) (lf 909809593067388950) (lf 113263121064130) (lf 113263121064130)) (lf 139104396091627) (lf 810737553325326360)) (node (node (lf 1319057) (lf 2105484) (lf 1319057) (lf 1319057)) (node (lf 8191291231262545068174) (lf 16376168564) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 113643749955258445950812216) (lf 1080958479508570156)) (node (node (lf 3691421747) (lf 141300800766002) (lf 3691421747) (lf 3691421747)) (node (lf 135804653068499) (lf 1062960570922008650) (lf 135804653068499) (lf 135804653068499)) (lf 3293463) (lf 112161125810252))) (node (node (node (lf 113810124972175) (lf 7896017197248293535772) (lf 113810124972175) (lf 113810124972175)) (node (lf 516127) (lf 1146922) (lf 516127) (lf 516127)) (lf 2105567) (lf 3457393)) (node (node (lf 87421711769747) (lf 1080962875072053300) (lf 87421711769747) (lf 87421711769747)) (node (lf 8560262142083443769540) (lf 10335109146) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 131957100495022) (lf 810737553593761820)) (node (node (lf 128104447402121) (lf 17248206870) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432137) (lf 1098969576328544294) (lf 14027432137) (lf 14027432137)) (lf 9445854497302006923448) (lf 95668451393582)) (node (node (lf 65424633258023) (lf 141303754555510) (lf 65424633258023) (lf 65424633258023)) (lf 5973401625) (lf 3309863) (lf 1080981569252753494))) (node (node (node (lf 7674638256168252850312) (lf 981870489130188828) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1564861) (lf 9529868302) (lf 1564861) (lf 1564861)) (lf 1908841) (lf 3187075)) (node (node (lf 103364831715468) (lf 1080976069211586636) (lf 103364831715468) (lf 103364831715468)) (node (lf 12249124504285802504266) (lf 7453376403172240179226) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 66528305913909) (lf 954852741804097566)) (node (node (lf 129754989985965) (lf 17248337958) (lf 129754989985965) (lf 129754989985965)) (node (lf 133604958691475) (lf 115461874925610) (lf 133604958691475) (lf 133604958691475)) (lf 140754468896956) (lf 98966986276916)) (node (node (lf 1107989974220062870) (lf 13154484360) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16711884953) (lf 3440961) (lf 8043483056850111528976)))) (node (node (node (node (lf 109962438312073) (lf 819738703521300504) (lf 109962438312073) (lf 109962438312073)) (node (lf 16711622809) (lf 15570370664) (lf 16711622809) (lf 16711622809)) (lf 8389369933) (lf 3490125)) (node (node (lf 87421443301523) (lf 1134993975972691998) (lf 87421443301523) (lf 87421443301523)) (node (lf 117111747322053) (lf 7305658333195195957270) (lf 117111747322053) (lf 117111747322053)) (lf 7181262891) (lf 819744752043212816)) (node (node (lf 122608365592727) (lf 10805674113) (lf 122608365592727) (lf 122608365592727)) (node (lf 114912858267791) (lf 999466) (lf 114912858267791) (lf 114912858267791)) (lf 1684415537923153974) (lf 1116985077504344104)) (node (node (lf 7583703081) (lf 17247387690) (lf 7583703081) (lf 7583703081)) (node (lf 65426781003799) (lf 1108019656671526962) (lf 65426781003799) (lf 65426781003799)) (lf 3514795) (lf 981894680869027912))) (node (node (node (lf 774704907479523466) (lf 8043492070646436053020) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094009373) (lf 9127804978) (lf 4094009373) (lf 4094009373)) (lf 14967038111) (lf 3539297)) (node (node (lf 119307280507017) (lf 1080958477025542188) (lf 119307280507017) (lf 119307280507017)) (node (lf 1477229061658452038) (lf 82471559774230) (lf 1477229061658452038) (lf 1477229061658452038)) (lf 139104396091565) (lf 900827138058944536)) (node (node (lf 161631296618535) (lf 141303619879028) (lf 161631296618535) (lf 161631296618535)) (node (lf 7583965263) (lf 13288554566) (lf 7583965263) (lf 7583965263)) (lf 136905775554777) (lf 819750800632234030)) (node (node (lf 64325524299827) (lf 141303619682354) (lf 64325524299827) (lf 64325524299827)) (lf 135804653068487) (lf 3473689) (lf 1117005968225271886))) (node (node (node (lf 927828394321764490) (lf 7822239228152575868956) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8523341879) (lf 1147002) (lf 8523341879) (lf 8523341879)) (lf 1777825) (lf 3178869)) (node (node (lf 711654513434574986) (lf 954863185017077814) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1663051) (lf 10335764506) (lf 1663051) (lf 1663051)) (lf 13577380161131920359472) (lf 954852741669879836)) (node (node (lf 1044936280432255142) (lf 1157560354231730198) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 14027399313) (lf 1098986072358944806) (lf 14027399313) (lf 14027399313)) (lf 8389615707) (lf 900827139937992756)) (node (node (lf 65424633159703) (lf 141300801159242) (lf 65424633159703) (lf 65424633159703)) (lf 8120901705) (lf 3244331) (lf 119857707204698))) (node (node (node (lf 14161240211) (lf 8043555122140730982430) (lf 14161240211) (lf 14161240211)) (node (lf 2105535) (lf 1098956382189010958) (lf 2105535) (lf 2105535)) (lf 66527500509225) (lf 3416479)) (node (node (lf 52228882915343) (lf 1080980467258097748) (lf 52228882915343) (lf 52228882915343)) (node (lf 114912724082829) (lf 9076743924857162055706) (lf 114912724082829) (lf 114912724082829)) (lf 139104664576213) (lf 1080953531370700830)) (node (node (lf 1062952877965025420) (lf 2105394) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8929206032956583854226) (lf 108859839004714) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 115457138711704186634616894) (lf 927841589735833654)) (node (node (lf 3825655833) (lf 107761670094862) (lf 3825655833) (lf 3825655833)) (lf 50033349713947) (lf 3547567) (lf 1080943083862753296))))) (node (node (node (node (node (lf 1597579) (lf 7822122132363240767512) (lf 1597579) (lf 1597579)) (node (lf 8120639529) (lf 107762206965782) (lf 8120639529) (lf 8120639529)) (lf 122610245001371) (lf 3424585)) (node (node (lf 696345) (lf 8043681222930297585694) (lf 696345) (lf 696345)) (node (lf 1515697) (lf 91269531746326) (lf 1515697) (lf 1515697)) (lf 136904835670185) (lf 3383707)) (node (node (lf 86441664234464075638292494) (lf 1080981566769725526) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 130305886822541) (lf 111061815083046) (lf 130305886822541) (lf 130305886822541)) (lf 139104664330421) (lf 783718705078321192)) (node (node (lf 12819226767) (lf 17248698450) (lf 12819226767) (lf 12819226767)) (node (lf 134704738771155) (lf 129750560243754) (lf 134704738771155) (lf 134704738771155)) (lf 1056893) (lf 1080963977066709046))) (node (node (node (lf 10403045515) (lf 1080947481909264408) (lf 10403045515) (lf 10403045515)) (node (lf 3422904347) (lf 891803994811842598) (lf 3422904347) (lf 3422904347)) (lf 8523604059) (lf 3293523)) (node (node (lf 118209782161559) (lf 1134999473530830888) (lf 118209782161559) (lf 118209782161559)) (node (lf 1630279) (lf 891795194289405974) (lf 1630279) (lf 1630279)) (lf 68727060930637) (lf 1080953530431176720)) (node (node (lf 270367) (lf 141301338144850) (lf 270367) (lf 270367)) (node (lf 14966972619) (lf 15570108466) (lf 14966972619) (lf 14966972619)) (lf 135805995245751) (lf 819749701120606252)) (node (node (lf 16174686383) (lf 141302814277674) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 111063828742218) (lf 119311441748167) (lf 119311441748167)) (lf 3375377) (lf 927853684363739212))) (node (node (node (lf 25840603766799) (lf 8043537106642709839900) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 127552476627048) (lf 16980091061) (lf 16980091061)) (lf 761945) (lf 3309923)) (node (node (lf 7969822190145161576584) (lf 7822239241346715402292) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 128106595147973) (lf 891795197779296278) (lf 128106595147973) (lf 128106595147973)) (lf 1080994218401956012) (lf 954870333587488792)) (node (node (lf 100066833784994) (lf 107762945212430) (lf 100066833784994) (lf 100066833784994)) (node (lf 7583965257) (lf 14093860946) (lf 7583965257) (lf 7583965257)) (lf 136905641238745) (lf 954858789453594670)) (node (node (lf 16376070325) (lf 141300801765450) (lf 16376070325) (lf 16376070325)) (lf 9076770979996205891734) (lf 3359007) (lf 981901280086278228))) (node (node (node (lf 10035389090458612408334) (lf 8043708243428550230044) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 12819292319) (lf 115461875400786) (lf 12819292319) (lf 12819292319)) (lf 1990891) (lf 3375481)) (node (node (lf 981871590588432522) (lf 1135007170112225334) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 120410416455883) (lf 107762474696730) (lf 120410416455883) (lf 120410416455883)) (lf 9445818463007429755056) (lf 756694358199435294)) (node (node (lf 1342130966160048171) (lf 88521021210650) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1522266157846528083) (lf 891803993872318502) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 114852675792889672658419772) (lf 963869287243235380)) (node (node (lf 135802505322647) (lf 1157559260223012968) (lf 135802505322647) (lf 135802505322647)) (lf 16711885015) (lf 3195187) (lf 131952335110256)))) (node (node (node (node (lf 92919001391241) (lf 8043492068447412797464) (lf 92919001391241) (lf 92919001391241)) (node (lf 12416639129) (lf 10335879194) (lf 12416639129) (lf 12416639129)) (lf 122060489244826) (lf 3195211)) (node (node (lf 1237015) (lf 8043744273325080887326) (lf 1237015) (lf 1237015)) (node (lf 2105521) (lf 108861718052886) (lf 2105521) (lf 2105521)) (lf 136355079848104) (lf 3506559)) (node (node (lf 87421577519247) (lf 9298276025712291807322) (lf 87421577519247) (lf 87421577519247)) (node (lf 1062963875027648652) (lf 1605674) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1135041812513849524) (lf 918826693899681832)) (node (node (lf 3288719401) (lf 16509747233) (lf 3288719401) (lf 3288719401)) (node (lf 118761551708356) (lf 135253084520498) (lf 118761551708356) (lf 118761551708356)) (lf 2105593) (lf 107214598553654))) (node (node (node (lf 112709673787531) (lf 6420178592157042720796) (lf 112709673787531) (lf 112709673787531)) (node (lf 1548349) (lf 9127215146) (lf 1548349) (lf 1548349)) (lf 6376054815) (lf 3318163)) (node (node (lf 118209782210711) (lf 8855256905078282829868) (lf 118209782210711) (lf 118209782210711)) (node (lf 179226167328839) (lf 82471559708694) (lf 179226167328839) (lf 179226167328839)) (lf 13429788193594314408012) (lf 756694357796782104)) (node (node (lf 1319071) (lf 10805641338) (lf 1319071) (lf 1319071)) (node (lf 122609439662223) (lf 13289160774) (lf 122609439662223) (lf 122609439662223)) (lf 136356019486902) (lf 954857689941966892)) (node (node (lf 11879653521) (lf 10805526570) (lf 11879653521) (lf 11879653521)) (node (lf 119311441649815) (lf 9076743949046417866822) (lf 119311441649815) (lf 119311441649815)) (lf 3490065) (lf 981896882039767116))) (node (node (node (lf 1216014782356914191) (lf 7379508363183486566428) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1564735) (lf 84671790989338) (lf 1564735) (lf 1564735)) (lf 106390194915959185433296928) (lf 3285391)) (node (node (lf 50029859676187) (lf 7896161325630509187124) (lf 50029859676187) (lf 50029859676187)) (node (lf 114912455598217) (lf 1062931983619686422) (lf 114912455598217) (lf 114912455598217)) (lf 15772278959) (lf 1134996726496591896)) (node (node (lf 1333096279248805926) (lf 1157559254183215118) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 14027448521) (lf 16375562356) (lf 14027448521) (lf 14027448521)) (lf 9445854497302812360920) (lf 1080959579020197934)) (node (node (lf 65424767508519) (lf 134153572876321) (lf 65424767508519) (lf 65424767508519)) (lf 5973401685) (lf 3490079) (lf 116559172321364))) (node (node (node (lf 114908697059465) (lf 8855419025868775440412) (lf 114908697059465) (lf 114908697059465)) (node (lf 499761) (lf 129751768318060) (lf 499761) (lf 499761)) (lf 1990819) (lf 3473785)) (node (node (lf 103914386186381) (lf 981894678385999944) (lf 103914386186381) (lf 103914386186381)) (node (lf 8634058123378647646346) (lf 909834887203733530) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2007157) (lf 819744752982736926)) (node (node (lf 130304007577741) (lf 88521021800474) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410953392339) (lf 945847189400862758) (lf 120410953392339) (lf 120410953392339)) (lf 139104664527037) (lf 1080962877555081268)) (node (node (lf 1107989974287310998) (lf 141303082860652) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14564368537) (lf 3424567) (lf 138549404876924)))) (node (node (node (node (lf 92369178460297) (lf 7822230218754297856024) (lf 92369178460297) (lf 92369178460297)) (node (lf 16711622837) (lf 1605768) (lf 16711622837) (lf 16711622837)) (lf 8389369947) (lf 3391821)) (node (node (lf 47832447049751) (lf 981871588641816606) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630403) (lf 10067329046) (lf 1630403) (lf 1630403)) (lf 7315742763) (lf 774708755769425936)) (node (node (lf 122606218076303) (lf 1117024657439916144) (lf 122606218076303) (lf 122606218076303)) (node (lf 14027448523) (lf 15838576682) (lf 14027448523) (lf 14027448523)) (lf 69827109511223) (lf 981877088682983464)) (node (node (lf 3288702993) (lf 2105466) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 1107996566926999602) (lf 1761367) (lf 1761367)) (lf 3416479) (lf 954873083104755784))) (node (node (node (lf 112710479126669) (lf 7526983236581629083676) (lf 112710479126669) (lf 112710479126669)) (node (lf 1024061) (lf 108860778528818) (lf 1024061) (lf 1024061)) (lf 14967070927) (lf 3473761)) (node (node (lf 963870386419851410) (lf 9298113870836938735660) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 117661167575234) (lf 945838390623223830) (lf 117661167575234) (lf 117661167575234)) (lf 132507057873101) (lf 878300893584719896)) (node (node (lf 1368227) (lf 13154656396) (lf 1368227) (lf 1368227)) (node (lf 1712209) (lf 1605754) (lf 1712209) (lf 1712209)) (lf 113643749955258445145505848) (lf 1135001675037114412)) (node (node (lf 168228903354419) (lf 141301337702450) (lf 168228903354419) (lf 168228903354419)) (node (lf 135804116164807) (lf 1107996567195795530) (lf 135804116164807) (lf 135804116164807)) (lf 3375385) (lf 963883580894396494))) (node (node (node (lf 113811198713999) (lf 8043591149838238384156) (lf 113811198713999) (lf 113811198713999)) (node (lf 1040447) (lf 1146930) (lf 1040447) (lf 1040447)) (lf 1826977) (lf 3482023)) (node (node (lf 120407194837147) (lf 1135006070600597556) (lf 120407194837147) (lf 120407194837147)) (node (lf 7969930299079227113608) (lf 10335174682) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16107815086) (lf 819744752848519196)) (node (node (lf 128104984289417) (lf 141297310842902) (lf 128104984289417) (lf 128104984289417)) (node (lf 16174948557) (lf 1107976775717503014) (lf 16174948557) (lf 16174948557)) (lf 9445854496202495295672) (lf 819754099167117364)) (node (node (lf 65424633258007) (lf 17248583802) (lf 65424633258007) (lf 65424633258007)) (lf 5973385289) (lf 3326247) (lf 1117010366271782998))) (node (node (node (lf 7674638256168252833928) (lf 1080949680932519964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564857) (lf 135249460641806) (lf 1564857) (lf 1564857)) (lf 66528037642313) (lf 3219847)) (node (node (lf 1302559) (lf 9298276018015710412876) (lf 1302559) (lf 1302559)) (node (lf 1495245659191222346) (lf 7748524308352129875994) (lf 1495245659191222346) (lf 1495245659191222346)) (lf 68727329169461) (lf 954870333990141982)) (node (node (lf 129754184654988) (lf 344097) (lf 129754184654988) (lf 129754184654988)) (node (lf 8929206034056162730178) (lf 134153572876330) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 140754468831420) (lf 900819991971561526)) (node (node (lf 1515577) (lf 129751768432748) (lf 1515577) (lf 1515577)) (lf 9150562459341049888920) (lf 3473729) (lf 8043492064049366286352)))) (node (node (node (node (lf 900812294652559497) (lf 7822320290746845429784) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8254890027) (lf 15838806124) (lf 8254890027) (lf 8254890027)) (lf 6241755165) (lf 3457359)) (node (node (lf 100615582834835) (lf 819747499614322728) (lf 100615582834835) (lf 100615582834835)) (node (lf 954875284611965122) (lf 7748380190965030502422) (lf 954875284611965122) (lf 954875284611965122)) (lf 1941739) (lf 900809545336029200)) (node (node (lf 8191210140627843104918) (lf 141302814277665) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14027448463) (lf 1605682) (lf 14027448463) (lf 14027448463)) (lf 1684412239320891446) (lf 1134999476013858856)) (node (node (lf 7583703057) (lf 17248583722) (lf 7583703057) (lf 7583703057)) (node (lf 65427317907479) (lf 135248118464562) (lf 65427317907479) (lf 65427317907479)) (lf 3547567) (lf 1080973872671359048))) (node (node (node (lf 918820095555379338) (lf 8855148809891132719132) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8389107757) (lf 127556503273576) (lf 8389107757) (lf 8389107757)) (lf 14966972575) (lf 3162467)) (node (node (lf 119309428007063) (lf 1135001672554086444) (lf 119309428007063) (lf 119309428007063)) (node (lf 12101532535098593321030) (lf 945863683954327574) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 132507057627309) (lf 918823944382414872)) (node (node (lf 161631833489447) (lf 141303754096758) (lf 161631833489447) (lf 161631833489447)) (node (lf 5436465169) (lf 115462277578826) (lf 5436465169) (lf 5436465169)) (lf 136905775554745) (lf 900815593925050414)) (node (node (lf 7852171315) (lf 141303753916466) (lf 7852171315) (lf 7852171315)) (lf 122609976533143) (lf 3490073) (lf 1135020366734786638))) (node (node (node (lf 927837190414786698) (lf 8043600157037493141532) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228243487) (lf 107763280740390) (lf 4228243487) (lf 4228243487)) (lf 2105553) (lf 3277173)) (node (node (lf 8043492070650799079562) (lf 963870384271835190) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 50033081294923) (lf 7453232287984164061210) (lf 50033081294923) (lf 50033081294923)) (lf 111225898279994892218925104) (lf 954870333855924252)) (node (node (lf 1044931881915957384) (lf 10805788698) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 16174948497) (lf 1107993271613702182) (lf 16174948497) (lf 16174948497)) (lf 8523833451) (lf 918833290969448500)) (node (node (lf 93696104730989123407855638) (lf 1157554860700041298) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5973286937) (lf 3309867) (lf 119859854688346))) (node (node (node (lf 115459056910483) (lf 8043564129339985739806) (lf 115459056910483) (lf 115459056910483)) (node (lf 1548473) (lf 1107963581846962190) (lf 1548473) (lf 1548473)) (lf 1621361843598065704) (lf 3473789)) (node (node (lf 34636696838159) (lf 1135023662786642004) (lf 34636696838159) (lf 34636696838159)) (node (lf 130305886871749) (lf 1107970178916728858) (lf 130305886871749) (lf 130305886871749)) (lf 139104664576181) (lf 1116982328389730334)) (node (node (lf 1433647) (lf 1605793) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1062960569982205994) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 14093889002893577273406) (lf 954863187500105782)) (node (node (lf 3825639465) (lf 693636815114158102) (lf 3825639465) (lf 3825639465)) (lf 67626072694811) (lf 3211591) (lf 1134986279391297552))))) (node (node (node (node (node (lf 1335443) (lf 7895909108658213191704) (lf 1335443) (lf 1335443)) (node (lf 8120639513) (lf 891795198718820374) (lf 8120639513) (lf 8120639513)) (lf 120410684874907) (lf 3457353)) (node (node (lf 5704687641) (lf 8043699237328807100446) (lf 5704687641) (lf 5704687641)) (node (lf 1515681) (lf 10066673686) (lf 1515681) (lf 1515681)) (lf 136355549880520) (lf 3408255)) (node (node (lf 86441664369572614550798358) (lf 1135024762298269782) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1062963875027697860) (lf 135251071254566) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1135043461982863572) (lf 810740302842593320)) (node (node (lf 855780697969049742) (lf 17248878696) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134704470319301) (lf 1108019656671526954) (lf 134704470319301) (lf 134704470319301)) (lf 1056889) (lf 1116992774085738550))) (node (node (node (lf 13624270987) (lf 1134990677437808664) (lf 13624270987) (lf 13624270987)) (node (lf 8254808107) (lf 1044926382142717990) (lf 8254808107) (lf 8254808107)) (lf 6376087583) (lf 3424599)) (node (node (lf 100615985488019) (lf 8855220876281263800364) (lf 100615985488019) (lf 100615985488019)) (node (lf 47834058006599) (lf 1062931982679621654) (lf 47834058006599) (lf 47834058006599)) (lf 68727060930605) (lf 89619862372368)) (node (node (lf 270365) (lf 141302814539880) (lf 270365) (lf 270365)) (node (lf 122609439694991) (lf 16375513138) (lf 122609439694991) (lf 122609439694991)) (lf 136356019716310) (lf 900827139401121836)) (node (node (lf 11879686313) (lf 141303082745898) (lf 11879686313) (lf 11879686313)) (node (lf 135804250415315) (lf 115461875253330) (lf 135804250415315) (lf 135804250415315)) (lf 3408145) (lf 954875282128011340))) (node (node (node (lf 43432789811215) (lf 8043555121041219354652) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992669) (lf 135249058021494) (lf 12684992669) (lf 12684992669)) (lf 761937) (lf 3342691)) (node (node (lf 972878685320454280) (lf 819754096684089396) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 110514274869385) (lf 7748542320551616135190) (lf 110514274869385) (lf 110514274869385)) (lf 1135037413930401964) (lf 963859940656201752)) (node (node (lf 100067236438178) (lf 141300398669838) (lf 100067236438178) (lf 100067236438178)) (node (lf 5436416017) (lf 135255500439656) (lf 5436416017) (lf 5436416017)) (lf 136905641238713) (lf 963865988708352046)) (node (node (lf 16376103093) (lf 115461874925601) (lf 16376103093) (lf 16376103093)) (lf 9076798002144061472918) (lf 3408159) (lf 1080980469741125716))) (node (node (node (lf 1225023082331373585) (lf 7896161312436369653788) (lf 1225023082331373585) (lf 1225023082331373585)) (node (lf 12819226783) (lf 129755526561900) (lf 12819226783) (lf 12819226783)) (lf 1925315) (lf 3408249)) (node (node (lf 6241361947) (lf 8855355999663247949896) (lf 6241361947) (lf 6241361947)) (node (lf 8634058124478226456770) (lf 945840589646479386) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16577896691) (lf 774708756708950046)) (node (node (lf 1417261) (lf 141297579343898) (lf 1417261) (lf 1417261)) (node (lf 185823237144659) (lf 7748542329347709157414) (lf 185823237144659) (lf 185823237144659)) (lf 114852675792889672658288700) (lf 963877534721294388)) (node (node (lf 135801968320663) (lf 1157559260491448428) (lf 135801968320663) (lf 135801968320663)) (lf 14564384921) (lf 3277107) (lf 131954482593904)))) (node (node (node (node (lf 110511187435657) (lf 8855211858086892765208) (lf 110511187435657) (lf 110511187435657)) (node (lf 16711622839) (lf 11141185574) (lf 16711622839) (lf 16711622839)) (lf 122060489179290) (lf 3244363)) (node (node (lf 30238650343447) (lf 8855419026968287068190) (lf 30238650343447) (lf 30238650343447)) (node (lf 2105505) (lf 111060741341206) (lf 2105505) (lf 2105505)) (lf 1925227) (lf 3539327)) (node (node (lf 105014032031895) (lf 1117012562812010586) (lf 105014032031895) (lf 105014032031895)) (node (lf 1695823) (lf 13288128554) (lf 1695823) (lf 1695823)) (lf 1135043461982617780) (lf 927833893154439208)) (node (node (lf 3288719377) (lf 17248993398) (lf 3288719377) (lf 3288719377)) (node (lf 134154915848402) (lf 13154336818) (lf 134154915848402) (lf 134154915848402)) (lf 2105585) (lf 918844286085726280))) (node (node (node (lf 95118293049483) (lf 6641539521041959993372) (lf 95118293049483) (lf 95118293049483)) (node (lf 499765) (lf 127552476479530) (lf 499765) (lf 499765)) (lf 8523604047) (lf 3375457)) (node (node (lf 819742003801809042) (lf 819749698637578284) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 118211393167559) (lf 107762206261270) (lf 118211393167559) (lf 118211393167559)) (lf 13429788193594314407980) (lf 774708756306296856)) (node (node (lf 1319069) (lf 141296774774798) (lf 1319069) (lf 1319069)) (node (lf 13893165199) (lf 13557596234) (lf 13893165199) (lf 13893165199)) (lf 135805928128694) (lf 963864889196724268)) (node (node (lf 16174686377) (lf 17247977514) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415255) (lf 945864781586907206) (lf 135804250415255) (lf 135804250415255)) (lf 3522833) (lf 1080976071694614604))) (node (node (node (lf 1216014783430656015) (lf 7527082315773431414812) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 516151) (lf 107762475434010) (lf 516151) (lf 516151)) (lf 1827033) (lf 3408241)) (node (node (lf 6107144219) (lf 9298113875234985246772) (lf 6107144219) (lf 6107144219)) (node (lf 119310502109321) (lf 1107967979893473302) (lf 119310502109321) (lf 119310502109321)) (lf 16108044494) (lf 89620399243288)) (node (node (lf 10920940896786848227366) (lf 1157560353694859278) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 16174948559) (lf 16509780086) (lf 16174948559) (lf 16174948559)) (lf 9445854497302812360888) (lf 1116988376039227438)) (node (node (lf 34638307680279) (lf 141303620337780) (lf 34638307680279) (lf 34638307680279)) (lf 5973401673) (lf 3522847) (lf 981902377450422358))) (node (node (node (lf 7674566190327676371080) (lf 9150566931048665137180) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 466993) (lf 9076491716680959082510) (lf 466993) (lf 466993)) (lf 1597603) (lf 3506553)) (node (node (lf 103364831715482) (lf 9298239987019668127816) (lf 103364831715482) (lf 103364831715482)) (node (lf 8634058124478159274122) (lf 945863684222763034) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727597867093) (lf 900809546275553310)) (node (node (lf 130304812884109) (lf 141297579933722) (lf 130304812884109) (lf 130304812884109)) (node (lf 118211795902611) (lf 1107976775986495526) (lf 118211795902611) (lf 118211795902611)) (lf 140754468897004) (lf 1116991674574110772)) (node (node (lf 1107986675685179542) (lf 141303753949302) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16711885001) (lf 3375425) (lf 138551552360572)))) (node (node (node (node (lf 109961364504713) (lf 7896017195049270280216) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416524441) (lf 13557104714) (lf 12416524441) (lf 12416524441)) (lf 6241820749) (lf 3440973)) (node (node (lf 1252047979033067543) (lf 9298239963929923944478) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1663171) (lf 747680004334469142) (lf 1663171) (lf 1663171)) (lf 8255266891) (lf 783715955024183312)) (node (node (lf 122608365592731) (lf 1135039055949430896) (lf 122608365592731) (lf 122608365592731)) (node (lf 114912858300559) (lf 16375513130) (lf 114912858300559) (lf 114912858300559)) (lf 66528440148023) (lf 981891932425502760)) (node (node (lf 7583703085) (lf 1157554857747251238) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003847) (lf 111058862293042) (lf 65426781003847) (lf 65426781003847)) (lf 3449251) (lf 954873085252239432))) (node (node (node (lf 112711552868493) (lf 7600770212876601507868) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094074925) (lf 127552476479538) (lf 4094074925) (lf 4094074925)) (lf 14967070879) (lf 3490145)) (node (node (lf 1253401) (lf 8855401020266358947884) (lf 1253401) (lf 1253401)) (node (lf 117661570228418) (lf 1062931982679687190) (lf 117661570228418) (lf 117661570228418)) (lf 139104127639725) (lf 819744752580083736)) (node (node (lf 1368103) (lf 17248583820) (lf 1368103) (lf 1368103)) (node (lf 5436465229) (lf 134153707094086) (lf 5436465229) (lf 5436465229)) (lf 113643749955257345633878072) (lf 94568939765804)) (node (node (lf 1482805) (lf 141302814277682) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 1108000965242306642) (lf 118211661586583) (lf 118211661586583)) (lf 3408153) (lf 981897979403911246))) (node (node (node (lf 113811198828687) (lf 810733703289798684) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228309039) (lf 1605772) (lf 4228309039) (lf 4228309039)) (lf 1777873) (lf 3506545)) (node (node (lf 120407060603027) (lf 900819989488533558) (lf 120407060603027) (lf 120407060603027)) (node (lf 8560262142083443769480) (lf 111061009776666) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15705161902) (lf 918823944650850332)) (node (node (lf 128105521160329) (lf 1157540563022135318) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432081) (lf 909834888009039910) (lf 14027432081) (lf 14027432081)) (lf 8523849851) (lf 878301994975412276)) (node (node (lf 34638307581975) (lf 1157552660871446598) (lf 34638307581975) (lf 34638307581975)) (lf 8120901717) (lf 3424553) (lf 1135024764781297750))) (node (node (node (lf 10403111059) (lf 1134992876461064220) (lf 10403111059) (lf 10403111059)) (node (lf 1564849) (lf 9530458126) (lf 1564849) (lf 1564849)) (lf 66528037642281) (lf 3375485)) (node (node (lf 17044242358287) (lf 1135019264740130892) (lf 17044242358287) (lf 17044242358287)) (node (lf 1495254456089575501) (lf 9076689881661633511450) (lf 1495254456089575501) (lf 1495254456089575501)) (lf 1675407239156768852) (lf 963859941058854942)) (node (node (lf 1062952877965025420) (lf 2105386) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8043744303020015894674) (lf 13154336810) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 69827243728991) (lf 900827140072210486)) (node (node (lf 3825655861) (lf 9530572814) (lf 3825655861) (lf 3825655861)) (lf 1794139) (lf 3506497) (lf 819734305474789392)))) (node (node (node (node (lf 9597722763) (lf 7822338305145354944536) (lf 9597722763) (lf 9597722763)) (node (lf 8254890011) (lf 16375677044) (lf 8254890011) (lf 8254890011)) (lf 8389369885) (lf 3195219)) (node (node (lf 118207768879251) (lf 9298140890235679752232) (lf 118207768879251) (lf 118207768879251)) (node (lf 112163609419970) (lf 9076545764274534137878) (lf 112163609419970) (lf 112163609419970)) (lf 15906726091) (lf 918823943845543952)) (node (node (lf 8191210140627843104910) (lf 10805583994) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 122609439695047) (lf 13288128562) (lf 122609439695047) (lf 122609439695047)) (lf 136905775538391) (lf 92369916510248)) (node (node (lf 11879702701) (lf 141300532297770) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 909835989533933638) (lf 65426780905495) (lf 65426780905495)) (lf 3383707) (lf 1117002669690388552))) (node (node (node (lf 918828891648401546) (lf 9150296715071022415900) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8389107741) (lf 129755526529132) (lf 8389107741) (lf 8389107741)) (lf 778333) (lf 3195235)) (node (node (lf 828750302635278472) (lf 9298077843139431333934) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1477237858288402505) (lf 1098986071285202966) (lf 1477237858288402505) (lf 1477237858288402505)) (lf 139104127393965) (lf 918841536568459288)) (node (node (lf 161631833538599) (lf 9530515470) (lf 161631833538599) (lf 161631833538599)) (node (lf 5436448841) (lf 13556990026) (lf 5436448841) (lf 5436448841)) (lf 136905775456473) (lf 900827139535339566)) (node (node (lf 12617973941) (lf 10805526578) (lf 12617973941) (lf 12617973941)) (lf 135804653068439) (lf 3522841) (lf 113260637438030))) (node (node (node (lf 927837191354310794) (lf 819740902544556060) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8523341871) (lf 13154484266) (lf 8523341871) (lf 8523341871)) (lf 1712289) (lf 3211639)) (node (node (lf 981871590655615122) (lf 9298239977124063477814) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1486246156383649867) (lf 7748380193164053757978) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 16175177961) (lf 963859940924637212)) (node (node (lf 1044936279962468488) (lf 17248239642) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8855378520966094717072) (lf 107763280592934) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523833435) (lf 927840490224205876)) (node (node (lf 93696104730989123407757334) (lf 1157560358258262098) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8120901657) (lf 3326251) (lf 1117024659922944112))) (node (node (node (lf 3557007385) (lf 8043591150937750011934) (lf 3557007385) (lf 3557007385)) (node (lf 1548465) (lf 84672461881366) (lf 1548465) (lf 1548465)) (lf 136905372803273) (lf 3506557)) (node (node (lf 52228882882575) (lf 9298140915524447191126) (lf 52228882882575) (lf 52228882882575)) (node (lf 112713566560397) (lf 11140415526) (lf 112713566560397) (lf 112713566560397)) (lf 139104933028053) (lf 1134996726899245086)) (node (node (lf 25841409253391) (lf 2105540) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 1107996566926999594) (lf 1744981) (lf 1744981)) (lf 14093889002893308837950) (lf 963870386754863158)) (node (node (lf 3825639449) (lf 10067443734) (lf 3825639449) (lf 3825639449)) (lf 67626072629275) (lf 3227975) (lf 5829873772398985314328))))))
set_option maxRecDepth 524288 in
private def p19513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194a2cdc28d050605ca2cbc53707af0afc1e8c66d0caa181a01cc0870102215a01bc0390b1a163c01b848682030a2414181be8073163c470858d11c600dc46b8475130d00de2c688e30b1e23841468289006e11cc23b889d02c2163c470858d11c600dc23b889d0b1623942c08c530026004440d87f702520d2401c88d9094a019c2d6859b0cae136201cc58f11c21634471803708ee227400887f70026206c62a8c53007204020bdc029001504062c588e50c9e163c470828d050624e4253817b115d00e62c788e10692163447183df0252193c2c588e50f161e342c0828f0506019c2d385a90b5616542cb85990b86178433c85b90bea18d405c810110be00e401880ef115e002c03d84a7047a05a45f089b9044e1592080c08d0b1623942c08453051e09ec20f823f089a03ac13881010192047444140378c9e1634471858f11c2162c472878b0f1a117422c8929094e129445788d911b60f5c6288307061a008c01b80390fee217c095819d083e08fc46385a70b2a170c0758c4b071a0f4446e836f0015236e2c688e308b20a3c144820718aa310a1ebc58d11c6236c1eb858b11ca13bc2c788e11252129446c84a7115e193c2c0828d050614dc33485970b52315c4c587f7033a278a62bc58d11c6236c1eb858b11ca13bc2c085370cd2165c2d4858f11c224a425288d9094e22bc327828d0506314c4f1c17b118f00dc3fb812b118d24a6327892913c60b444e54c55840a081c44e80131035314e0cd819d113a00443fb4c518c9e163c470858b11ca0a6c46c84a512520b444f14c4b8192193c2c688e30b1e23842c588e50b02117422c828f05060e4c07784ed10be14dc6258669094e12942cb88af11b216a418680370fee313e0ce88c78692019a327c49d0b1a238c2c7858b08b21304463864f07ae0f6c46d88d705360e32626c19d0692137249dc2390ad5193e463858f0b16127426084c3051e0a0c5f0864f10be00e4079464f9276128c2c688e30b1e23842c588e50b0211641478289083e08fc2b58c4b0cf209bc10282070b2a227440d864f018e1374009834511ad2f862c688e30b16239422c84ed09de2f82625c23f083e14dc2b58c498cce311633d86789887031c40d498b88ba0a3c146803700e9231e2c7858b093a130c3c5878d0512310c463493b893a1e2c3c6893b1316310e27484709317162c2c78289093a130c463c1c10b1a238c2c588e5118e13c44c5493b8b1e23842c688e308ea235c24e858b1886130462283050536162c472858d11c6236c277893a988b0a2414181c91889311e2ce85be988b1634471858b11ca231c27889ce9887311422c838d0b1a162c1448283188531162c7858b093a1304470858d11c611d446b828905060a6c621c1bf0a1d31065f48666987f0a3c14180f2987b00940724c3b8b1e162c24e84c09873089c4dc4c37876e30ba61ac07b004a002a5e1c167178530ce2408554828f307c0a34849846a08c442444238b0e0f44211844c986309c429a8c110be530be14a82b6982f114c60b4c2d84f6114c08f4c2b804200fa208c5830822157c226857b17fa18ba614c12f18511a0e34186850ced300611b8c009847098c2f2440b9846102a5dec28504ea2ef2614c43508c103861f4838e81bf038400080de926f0a4c1a684351836118417283e9054513962c7835909c924d649a893705210c2614d8308984f163c2724c2585ca0cca2f8c5f104e12f0e2318bc302c9306e1a68c1b08c1308e2078376828f051c0ac4c2185260a825ffcbff04e1307e09a8158983b04d40a34c1b85860cca60cc34d08c1305e19984a109a1305612181be9827167431d45e5828207a22d8c5e50b6130462cb8668981f11342e1867b0c61303633d85e08c6f166c31b844c98171134317859f0d062faa604cb3916870e645a14c07889e0cca602c12f01dd186e31c861a980707dc28c8c0184e22fac5ffc5ef17fb1a143414bfb968a0fec59f4bf987de154a5fbc22916e12fd62428554926324cc498829097e7069c12081709327264c4ca8290838309040e040bf826202fa5f8c36b0c3f187c2d8466189360592062c1310189188614984708bff183c31045a38bfe19842d1457f8b0610ac2bf4bef85ba0bd25f6c583085e15fa5f5c5830afd2fa633d85c2917f162426d82710ca619542fa42b185260b14158464b8ce6192a453c5d1027518fe31f84628c07162c45388be8ba7174c15446018c5a18022efc30f0b21164e2c985de8bab175415685930c05168633a85a097c70c445f145d38c0218b42e94be78b1e133a5f2c2ad06d617f62fe861f8cea187a5f1c4930b21183e330860e97c30e3c46d4bdf852e0bfc15146258c5a1892321c64308c50da623183690c87190c311c64d0c452f7616284868ba3118c2e886750c7d2f6e312862d0bd1179633a85e497b3190c23145e78bce118a5ebc1bf0a112f065e0860e8bcf190c32685e697ab0bc45e945918b220b8a454c61105c5229e2c7858b1152229a308c62d0c212f4e17085918b22183a5e8cbc50c192f3e2c683b50a4d230600f806900b922a62c7858b095212ac46048a7915212944534bcd88d2119c5e5c01f00152f2623182ad178f18fc5e2c6750bf9176e33085da8b231644320c64108c52f0e2ed8bc18cc219025dfc6750ba12ef609a818697770d140cd847909b5) (ReplayFast.packedGroup 6 0x13b42c5858d123200ac2c08129040e0f7c29b86690cd616a42878c4f0ff9143e2c68101006e06dc2c7801109110b561e389068203162c2c68919051e0a2422c80c7104e0f7c10384ed006e11cc2c085370cde18e42de81290202023405c4101836e00dc16a82c50202206a16ac1b70b160a3c1448459018e209c22e82d50b2a143a2cbc58d0a4d143e22c84530782163415784e70a4d0abe2c5828904f617020dbc58d006e163c24340378b16163448c802b0a1e00dc4788475124d00de2c5858d12320a3c14484590a1e031c41383df040e0a0c0db80f301de008427687ed0fde00ac2c0845d05b20b5c2ca800b0072035c03b889b122200dc28884e70a66141c293866705360abc33d88f711f218541a0841317dd143e141828f036e03cc0778021019213b42c5858d12321fb43f7802b0b0211642298289001601ec01c80d700ee226c48880c3006e094c0928427104e1444273820707be14cc2838665071a1a142e28597020e23c404882c70a1d06de2c581b7020223522cdc205040e229400988268a1f0f0448341b78b1621dc276858d123200ac2c081b70402206c287807f104e165c478829b0c0e166a2cbc34508ea0f6c2cb459b90360a3c1448459018e162c2c6850f0536003c2cd804103e117060f685c111c900de2c5858d12321164229828904f60f0c0f68907006e145c04a895a8bd70a54163829e8b83162c46b85c1120d173e27384708b870b1c00d45c18126256a292c52510e60344421459f8b3e1704114822b133517064d78225138116e60be84d48b3b16742e7459f92c625bc113896683e3163c2c581f11139149606780cb112907c626488bb1271034e023894a813708fc20f8567189214ca015c02b051a0a24141827b126100ae2c7809b104a040446980d303e2163c01588990136209409487e50fce0a3c14180ef01920084292800b0cee035c129859f1216171421381068a4b162c2c789170b1a245408088d309e208e43f287e70b02008400580d7121610542ad856683e3162c2c7858d0202234c0158899013620943f287e7051209ec0468091011e241401b81ed0a4a01fc43a85b90042002c03d850903e116e6147828301dd16562c6858b070e13a4283452d80ee093e010800a813b09c405c85f3005b19ac2dc402b813a163c3f287e7051209ec016802b03da029c005402b813a163c3f287e70016163c13d8453051e00b401581e7023a0324288858d122a026c412820707be04a42c589170b0200e403d887503e2107c11f84ed01d63104299402d8b1e026c412858d005a14a427384eb03e3163c22c82890506070c1c78bda805b00dc04e858f0fca1f9c016800a81a701fc43a40a98be609c2016c58d0b1e245422c8453051e09ec0168517120a02a41e1807b02390276147801f11b500b62c7809b104a1164229802d00ee01ec4ad83c317c100b6229828f04f600b408e4039851e0a0c06980ee805b023401581370b1a163c48a809b104a081c1ef8581007213b429986650b3e17ac12781de8057163c3f287e70b1a245404e802b001601dc0168899014e02a401b89050a5a145c4b589bd045227ba016c58f013a026c412808d0b1a245410383df025200b42ca85b7017100b62c5858f122e0a0c04e87e70fca00ac0058077051e03bc43a823f083e026c41280790252114c2e180eb019a1034485402b8b1e162c147828d04f6007c0108951030e30b44618899008a1fec016802b113a132445d89a71782265a01cc58f08b20a3c144828300f201dc0e1838f01de00e447d409d8b1e026c41287e50fce0a2414189530b82254400581f10386163c2c6858b08b2114c144827b013a07a42838037012624141b788dd078507c62c7858d0b16234c0f8858b0b1e245c2c6891509e2217a0f8c509013b163c22c8453051209ec27384e903e20f0c04e4be1812624125edc8fb010e234a4a8c58b0b1e245c229801f0042008c20789510ab6242a2e0c9530b1e026c4128453051e0a2413d80430242170444c4bc18b1e0a3413d804302fe061c46149bb8b1e117460b84d48fef163c2c684868b83023c0f48036813f16e433585a8813b24140498036813726e42e0858f0b1a245404d89bb013e027403b889910ea241401b852d0a2e032c4b545c1937202342c787e50fce0a3c005801f0042008c3fb8c2d10ea22645e08037014a241421680cb0b16163c48b823f083e049c07585c10b3e171412981069783162c2c78917047e107c093845304b2032c07585c10b3e17140838427081e242a4f1c6850bd526ee1478283137201dc07747f7851e0a0c3fb49b9851e0a2422c80c29333303c075498b804e002a4acc58f0306134249dc0a5018924a6278893a90bf26ec4cc828904f625640f4885e91e7238c31745998b3216aa471c6850b89197e33a865e91c30d9c5ed81b491bb163429448db804230b2463c48702b522ee2c7858b1176231c48b48d98782149a46bc58d0b16246428b8906918f12a445e48bb8b1e129425588ba9167163c2c6845d08b20b54243489d9876163c479858b11ee2274253859b116522be0f3852c913b30ec4c448838b1e16340a9848890bf074401b481b8b1a162c22c85090a1e13a41c647f7804203ba3c6c58f0b1a122231ec63d08c519e62318bc105bd193e03d838e8c0f163c2c6858b0a12119426045e18b32)) (q (ReplayFast.packedGroup 6 0x17be2f782708bf709c42fd85f88f1b007c034803e856f0a5415b468580ee043461e42b7865e0ada337c497093212445be4667872e199a336c883116519a629481e711b1199e1fc8be48cc70e645e4464f97a20b8a314c64f0031187630e86550c51196620382ee8ca7193433146478c8e26aa327c149114d191e4d18397133d182e2c6802b121e11dc450460988a6103c03d84088c0f163c2c5802b0aae24222ecc3f706d5174e2e9813e8b5f166c2c585ae8b8b0ff42df45c18b820e5c1cf89568b730c3c2dc45ab8b1e16342c585aa8b83277c1cc895a8abb01dc08680b48ab315642ae802e8b7f190c1b545bd8ba204f22ddc5d5027d16be47f8557120116b632384628b57244c451847b11dd166e2af855b005d165e5e184c28b03126c33c44db8982109e17886788847155c45c4393892e2f4a1b9c463178e0aa21b7c1a900e10b561ae81b100e50aee1258574855f0d2c612428f86a6118211fc58909b508161ad80708387162c10a85010aa103ce09780f282a308fc2b440ff91c616d207ec3e308723062078c49d09ad03be19f82f681c31134479810a81af03442ad81b315d500e61ea82ba806f0f9c061402f81fa00bc00f80430b161fb43f7802b051e0a0c01b806900161ff4078812b033a0d2403288770b4a03bc01c80d70d0a032444d89110b8a094c2138108806f00dc14482830b161164070839311fa163448c8151006e24aa07ec58b187e21dc078c0e1006e162c22c828905060e4c47e808901f9038601780430b1600ac2c7858d0b020a3c22e828d050603fc23980e1003e009401380f110ee049c0e180750ffa06741a482050946313432b86390b5a0192102c45d051a0a0c0bb830b03e1070e168848681c3162c3f687ef001603fc2c5828f08b20a2414181c305a2031c413820511fa020443b80e101e5081601b8459071e0dcc1b780790b2e0aba0e1c7f701ff00dc2c5858d123200ac22e845905120a0c07f81c311fa081423a847711e2229416b8013104e021c07e42058b16070c47e858d123200dc10289e48387261c0e180ff005e010c01b858b0b1a24643f687ef0056117422c847508ee23c445282d7053600442df88f700161ff41a0812b00ca16bc2fd863b071e0dbc1b889071222104c21141c381fe00bc2c5858d123200ac22e8459003e16ec23a847711e2229416b801305aa209a07fc02b0b16163448c80ff11e211d401b87ed0fde11642dd82a10016193c015858b0b1a2464478847512d2166c4db40ff805e162c3f687ef058e03fc00580250b3d03fe01b858b051e1164144828301fe01dc03d80c303860e3c2d540ff806e162c147845905120a0c06380ef01fd16ee4db802f004a25a42cdc22513490b2e2c7858d17b900be017859b0b760b2c16280370b160a3c22c82890506072406383930b5716ac46a45bb8b3600bc01b858b0b1a24640158459051a0a2414181c9130e235423b88a502c20b1c00983930b57209c04388fc8b37162c2c68919005623c423a87f7130d143e4a689490a62253a102c2890506054627980fc81d313ac5e7402f806e162c147845905120a0c074802f018e03cc07fc205104d034e17f8023007900be2c5802f051e03a422c8289018e03fc41340318b5e17ec305402f8b161fb43f7803101a6226c017800a81a7162c3f687ef051e114c13d81210a5a047a018c0e9006e162c3f687ef051e1164229828301de14b403d80d7071e0f04488892511fa0d8c483402f8b161174146828f01d201cc3fe802b0b1e114c011802f00620ccc45e84c911ee23e425480d281c300dc2c587ed0fde0a3c22c82890506031c07788270042002c03d80e1038623f404388d481d3162c2c689190fda1fbc015828f08b2114c141827b02a211d423b88f1114a16fc0098011104e1ff4094820707be0d2403385ad0b5e16ac31c85fb0caa17dc31d85bb01720234090889b0122241c1e080e901fe03bc1ebc07b049d03fe01b858b05120a0c10240fd83922352074c58b08a609ec147808d0242226c2c08283125e03cc07e80ff10ee09c4074844c85ab00dc2c5828f05120a0c0798205839221dc03f88d482a3162c2c6891907ae166c1eb85bf02a20b44102858b0a1e194c32a866d0b1a24642c082d5114a004c41383df0b7a14da287c02b0b02136a16ac1490f19081601b858b00560a3c22e8459051a0d241a087fd11ee01c40078035104e21dc040850e82a30f5c2df802b0b161604147845d08b2114c14682d302a2136c1a4833b06821ff447c88f700e20bfc199415187ae16fc2c5858d1232194c32c86550bf6176416a882700262294102815085ab16ec336891d13ae162c2c689190b021164229820707be14d405c8511073e023416a45bf8056162c0cd819d114a00443fe43d78b16163448c802b0b0223c41a283db07ae209c15f86090c72195c26d8bbb033a229400687fc87af0f5c046858b0b1a246447883db00560d140948207017216fc2fd860b057d16f601b858b0b1a246422c8289050607241c988d509e623f21ebc58b1372209c229827b051e048444d88f112a6162c2c6891907b600ac23a83450b02116422982070122241c1e3851107ae14d2287c39311f906de32b81018c7216b201bc037020206dc239858b005616042878827001e1ff4095819d0692019c2d686390cae136a287c03708e6) (q (ReplayFast.packedGroup 6 0x278426dc3d70b3d133615c82b300560ae418784c313da276c249823b0cf112c60ea851c895f09842be44ad851a0a24141827b13250d16288857a85c303cc06d423b85e20a7c4ea41978b5a118c2c986110b2d00ae17081970b1e162c229802b081212c2074c12704762662015c58b0b1a163c0cb89130fc60ae43f08345092203a4015847109d218f432584ad05e20a7c4e98531139d00ae232802a849f063c26d402b8b16163c0cb87e30fc211c423983450572163448980e90922114c13d859b0c7a24243258609081e12b425782f102ce00ac15a82b309920edc19784cd0a0e048412786030a1e225c02287f880570ae42d5858f0b161f841eb88bd0b1616342c7891300560a3413d89bb030e050446f8515127903a62c5858f0fc61f8415c858d08ba116422980e909d6149c238859b121218242648c21138a270c5f188f3179a235a1a2c1970b1e162c17083450963166c48443458b1616342c7819705c2244c01584c308a610241a289e90a62144c4f3890309d21324283434588a6102415c84c30b1a13ac29384c91842272a170c1970aae00aa0cbc9830572065c2618345134e0b84178889885c3125c231861105c10d1623a84a70ac212942ab84c308ba114c44e8307068a165420488f8868b16e44d441979306125c23a82b9098616342c5845d08a612c40cb84a911ea0c1c6108345081224341fc86410c1e0b844d1434586fe1174261858b0b1a23d418384970b2a18f432086350c1e13dc4d482e18b360b820cbc2b908ea260c44f84b1032e16342c58497068a130c22e8bd909b2191432b88e511ea0c1c610859506fe13dc4f348e58c36130c07784f713ce16544e54899853e272a258c4b11131227e261858d0b16114c4ee840907f2243244cc4c30b72269a258c497113e2264258489f85e20a7c4ce85b9892e16b432085930c1e166c2cbc58f02ca16e417144db821201942cc85ca8993114c1b684088987136c26188e502fa163c2c589af093619042ed816502ce13241788679061e163c46e44c389b6130c4ed44db89b61264472817d0b1e162c24e85968c17227c2cd860a913f166c2c5860711f611dc2ab889e91f716342c58557121923e62c6859b121d136e2c7849d099e0c3c26189a1092e163c2c584da91db127423848eb8b1623b42ab88ea91ef23dc26c48a98b1e0a3413d81870652133a329c58f0642133a053c0a70239093e14a845d051a093c03845dd915217722f3c227136516fe1fc85be8a37146c3298bd8836b179c0da463b85ca102223ec63f0c7611f247bc5e10d1523ce1468289050609ec49a48f1893e008c18082ea8987127c2c7858b051a0a0c26184c1060205c2472c58f093a134246ec49d099d236e24f82ea91b3083c2a9411f84ce047a46bc945128e118246ac263041a07aa469c1a300e9230e613827f0ae10f5e14c83d6917b0a6461a48bb823a017a0c2ca791362061414848b987da030a459c64108c6183c300808a914b0d3c15948a397fe15f243bc2b9072a0ad218cc31910ed0aa6107855083e7228c01e408b8622022a0f7c1f304ea07ba045c08b0551228e1238172914308642a8489b85e20a8a44cc64b0c79220e1c382a290ef0b041594875858a0aca439c5cd04e107660bf813e839b07640e685f890bf30841f08460908707ac10680b0904f05fc0b2482586fe0a8a16fc2df08c5206e14f82a305720dfc15587fd8bfa0d9a3fdc10d00b119ee60e81430226082c0f64675837a06d2339c24b01e519ae0c181428cbf14c428ec63f0cbe14722d8c6370d190b7e312836681170b7c15c82f1053d02160458085036a16c404b465d852a14b232dc3110559196612d8c0288230954208409b8b0a026a32ac20b18451936014865880730cfc01c40ef882e03ba0a8c58502a119262c389288c73163461945e584161792316c58d17e914de2c385368a6b161c29a40eb824e03aa2bdc5830af515f62c1857c8af3160c2bc40638256018a299c5870a6515962c2856480cf04ac03344dd8b12137205cc1290171159e2c285668ad716142b545698b0a15a226cc58909b118ae31c862a8b9b18e42e645b38c5a16ca30cc6550c31178e32a85e28c4f19ac31346058cd618122f6c66b0bd9185633d86148c8b193432e463b8cea192231ac6730cb5118e3228462889b18ec22646338c6a1132318c633089918be318844c8bef18bc22642718bee09c22fac5f504e11fde1498bca820b04940824107824a041a084c1250211040e092810280cb04ac032410b824a042a157c435055d1fbe2c68bf88577162c15d436f82660dba102c133040900de09880368fdb1624626430986a60c220e0c211038101d6099807480df04cc0374073826601ca14fc293053d01c6099807085d70a5c1754121825a048208ec12d02390a8e14982a286f30a641bc437785320dda1bac29906e90b8624d82e0853b0a4c14e42b5852a0ad2159c29505650dee14c837a86fb0a641be42e7852e0b9a177c29705dd031e09880c6818304c406040c38262030a0a1c13502850ba614b82e885db0a5c17645558b1a15520a2c1350289154e2c685528aa316342a8454f8b1a153a2a6c58d0a99047e096811e8aeb162c2ba45738b1615ca2b8c58b0ae115be2c5856e85ab04cc16a45f384e217cc2ebc66b0bad17e6138844d182617e23f3c2b90551) (ReplayFast.packedGroup 6 0x1a0414081c10ae21414040888a9057158c03f86788383158c11980cb0cda04b40978729112605442b384f1094e13b443f81c10155209622f828b0906309a406c34700cd1f8e09685890b0e223c33488908ac70a0409785630aea21c22b1c12d025e20ec1298679046a1f8c437820707be161409781330fe604b441d866d0246117c14589eb0a4a10c42b18473184e21b40ce88a28ac704b4097883b0862161409987f302462034436819d069217ec2fc86710ac614da406c12d025e20ec218858502661fcc091857d0d121a343478c110bf614dc0c78563109618dc265833d10c91f8e11a8585025a04bc41d825302661fcc33c866d08b60a1c091845f051614943f18c270aa61554436851109da06742bc86870d1e31142fd856703fe106442a87f98a0621a23f1c66d125a04cc09887e3090a00523f1c1330262005a3c6c86f01962242394c0cb083e224a33cc12d025e04c440680cb101119b61408575025a04bc32985248cd3117c1458481184d199e04781fb10e6042a329c12d025e157c2ab828284770a2c140812f026608ea325c3811665191e1f680c68c8b006c03943898712071a321c2fd05d918f60f385968c6b0ad41a68c2e848309040df462d85da0d2c1774623858e0ad2307c1750e510a8661083530541182e14b807b0c9a101c232c46506f90ba617f82e88c131284177460788b210d41764603858a122a2ffc7e7053d17ce099812d0646016a0bcc43104c204220bac17504fe05e22f5c01b002a0f8c1ad81c6879306741a4823e813f081c1ef80b9013e01921e2c3c9089e0f122f3c04504ba042a2efc343082e18c2299c2070a6517061f483e1056916e6013832305d516be27288a5184d16b6250832905d516ae1cc83668b3f133c26b81a5184d0a8621981c707c60f84150459b856630bc2c5c4330b15047e21d811e8b2f060c60e45958a5214bc1f285548ac30fe42b0458f886a10e41be458d8be605320a9c1530285162e1f1828e8ac30b8c2ff836a8ab3236429084708a3b0b0c0e344f784ca02b421d812089b710f426b44cd87322f92264c439038d130e00f80690f1a00f4256c2471809123e267805509a1122629182a888c30f942a94169843218b2075c41f188a2fa4606856901d608ac0b4445d8142030a22cc2fd11b5114e1f9821b018d108e0d8807487270f8c1f880b286cb0fcc061430b87e6155216cc305053d0b2e26f84ce830b137c262401180220612148c01110bd0a3e008828e81fb004407e428d802224da144c011185109ee0088c1a838f004423041c580220a42017c1c704fa0712008c011132a09ec232865317ce0c3c2cd8289133e00bc4d584eb13462f94144827b005e26ac27589a308ca0044329899f0b1e13444548395073216ac4aa402f802209ec2328be70512194c4cf89950b360c3c288802f1346191c5f2402f84f6119400886530512267c5f384f7132a15642cd830f0b1a162c27489a90b3e158431f8407005e2f14486851305590a264ca822712f50a0e2ca889284f7004414b858f0942134423881351151004600884ac83e30e041b441b7886209842fc417797fa15f20a0c8630196221a055c82b019e21ea015c069002d004600880ab059625fa008c9770b36165c24b84530022103c20486410c1e0b8c187802b11e60f5c2348be6805700440558597092e0c2c320860f05c60c3c61784c9113500460a081770056182c475845908ba0b6400884c3060e130c479828d050605cc61584cc82ef0a3418582f1036e0a0c26181770b16181c0f8842304f506de055830b05e217ac0db8141051a0a243058c1f09b50c2e1c98596836f0bc441281b684f7130c61c41b7836e089c4da41b78b2e125c055864306ca0e542ef8c2e8283050418789c901560acc16389268283165c24b81410b360b8a0a0c60f0b2e125c32040ab828202ac09b858f08ba114c146827b0666061c26a4197847e06dc0324141832e261c141828d098605cc05581370b1e163422e82890912121c0ac82d1060e1e3449940ab88ba114c0a08333061625cc4ac818308ca30742568609091e147403c80ab03ce191c2d7451d933e1824003851d117a167a28ec45908a60f0428e85c10b5d123e499845d08a60ccc4ac8183183a123c2328007051209ec0f6851d117a1332247c009000e14b4266430b861611742298141066625cc09a866d0fee24ca0a0c1410617065c4c3414192e6163c2c68487057212242cb84d517ce060c0a0848f08ca14a42d6899f0616250a2d6c135126612b44c78597130216b4333822b130a0f5c4af45ad93020c444a045ab8b1a22ba2cbc9a10bce276a2cac0cb10e1108e2548422806300c415e451d8b1a116422986688a1f00a420382ec899b12b4115895e86e7008c00542d780460bfc175423b82e600ea0cbc02b08e6260c27b81971266260411d82f105ae124c4a0830b86220dca11dc493047612b216bc01f0986117422c828d05060a7c16b806902e600fa11dc59b17a5065e4c184f700561174261830708b211cc169823b0616267424981970b362752185c58f0b160c2a11dc4c3051a0a0c11d84cc89ef130c4c444cd82e622c2185c4a9095623ba11dc58f0b16239c25388e88057133401582b9098611744ed89d5047630841bf829f0616130c4f6849313b22f6433c8623061e0a9c5f3836708d2)))) (q (q (ReplayFast.packedGroup 6 0x15c425e8863083609b425185b7188a05a42b4409d825e010437086e303820a1c14080e7013a08c4117884710aa12dc0e484fb08e10276096812f01be0104073809f107614942c180eb01f603dc12981311012116c1438123013a14140a885ef01522ff4016857b017214441ec855109fe21a2075c12f008204b441d809f01be03dc0738253026220240918281043e15cc29285830b62141404ec3df040e027204fc0e7028204bc02080df025a20ec1298131101204cc3f981230502027c10f85730a4a160c2d88505040e17d42cc8064813f039c0a0812f008204b441d825302661fcc22d812300ca0404075809f0a0a05440e18855123e08bc138409f825e04cc02087f3028204b441d813110120a1c13c809f011a023c0f6885c81d704bc09980410fe6050403285a517fa0404096883b04a604c440480df0a2203ac282809f01f215ec29240eb81ce04bc020812d1076094c0918151123e09c411780ea82a304c40978041101207fc075c0eb10a9039e0a0812f0082037c096883b04a604cc3f980e7087e05a4292815100ca16940b58bfd068905ae0b4812f00820a0c11a8585025a20ec129813110120704251845b050e048c2d38101188a09c42b2820709da15442824151808204bc096883b02661fcc0238865008a212c06f852502d205040e084a30996112447b857081cf04bc141812d01be039c0a84169825a04bc06f80e7050505460978041046a16140a0812d1076094c098880901be0704251845b050e048c2b486770cfe1a045fe85fb040e07fc28288550a4a10c42bd86370a220f643fc8550828304bc020812d1076094c098880902661fcc37086e301be0704251845b0246112c2238343069205042b884bd096a12e4141884902a215a434085fb040607ec103884510ba1414240855882a3037c096812f01cf155c292404181be0544020826b01cd0106099812d01be032c0e0812f0b1216142b88893097212ec020891a82a304cc09680df01961fd40ce8571038204bc0ca80ab09760a0c19e89ad044a26fa073c12d01be032c1198679024604bc14080e7088211141ec83df07ba222c282888502d214942fd82a90ca613fc2b940e7825a037c06586790382128c09780e703f6081c0ff88810a0a21fc29280eb05061ca432981510cfe19dc5fe816b085622342918563044615c20b5c133025a037c06587f5024618dc1a4857b0ae214442b140eb850214042b940e781be08cc09185f50bf617c42f185e10d0203ac0b580e70bf105ae06f80cb025a08cc0e084a3087e13642b8816b05060cf42b4416b825a037c06582330382128c09784bb02d602aa075c133025a037c06587f504660704251812f06860d240a08571097212f414180eb015513f609781330fe6037c0e08195033a211c25d857089f704c4097880909f613f42be4669838213b406f84a3025a04bc06780d10a4a157c21282550cd2210411a856502ee19da334c12d026204bc3ff84ff0a0220e4043882e8b6304b409780df0a4a19e432984ff0a0215f6434808710a915c6096812f10da032c447456388b60a1c2a984df0381156e24e85ce8a0b141406f428381be04b409782828a0b04b4097878c8887008c17640df825a04bc06f844312c1140e24e84df09a112be1948608888704b409780df0886259222fc49f00460c041764443825a04bc06f822712d90706097812d01be07044ae43c9840e0f7c618433d8ab6155c44a41c188b60a1c099812d024604bc14081310cda070406880cf0ffe1fc419e883d0b1206741a483c90a4a09542ba857d10821a1c3458bfd082a08d462285e10bee159c11f83df09da11cc2aa883e87930704096812f07910cf60e0812d025e0cf41e4c4250a490cf60e080d1019e110c19e812d025e117c1458c270792210411a84150b0a11cc33681230c6e18c433f86050ace12bc15f8832895f13b4096812f079221041438281095e20fc27881c9105d110e0968131025e1ffc1ee83df106612bc41f433d825a070406880cf025e0f2442082350b0a04cc3f881310ffe19b40918443067a0d1c41b8833099612bc292882d107e09540c78207114512be22f828b08fe309a224c431095d0f261408574838319b4099812d024604bc33c8563019608cc3fa81c10882112422283d907ba0f7c4458885112209ac29282a902d217ec0cc819d10f22094447416988b604b410181ff10f221fc28181688553116c143812d0d1e1a042bd85110aa213b427f850484d704b409782550a4907060968563019619b409781c110f2149433c8203026604b406587f5033208cc091858304aa17ec138868f0202019c221857c838304b42b180cb02661fd433c866d024604bc14087e3038209ac0fd820703fe2204448887f0cd2223c1a4852504461444291888d085615ec34686370e5214042b84223825a032c09987f50466116c14381c30aa60aa4394889308e613b42b3867d0bc20f220e0c66d0382088c4d641c18ac6032c3f18133025a1fd43368123025e0a040e0818f033a21f44478825099622144448525068e10bc2ba857d0e5216c20e0c56301961f8c099812d0fea08cc336845b024617ec138868102022034442882b10fe0704448816909da140439485058ace224a0e0c563019604b4415887f0cf204cc3fa81230fc608cc1388101101a2214412888f0bf6) (ReplayFast.packedGroup 6 0x4bc09980d30526008430b4131924225f41438133051604c400a82d102b509e61438281051609e44984041826604bc0204561804e16b2081c4970ac103fe07f810285a304cc09882d1002d115617e829e881f0b146104041807a0086010804082cb17740b2404188aa103c0204037842e00da416c3ed018120ae40480c29053009c02f48258aa61184406c3eb06f120261f383ed06f11ffe11587fd844e2b52341c3e1038d17e610980c28acf10ac2ab857b0d06159a1edc29f071900c61ed847b006201921ffc3ff15e617e45d443ff8ffa2ebc1ff8af48ffb0fec1fc8af882f70a5c0bd4313854e0c4a3fcc13503d11fd635781630d611fce12381708fe3069c0b844b184c612c20d4c1a902e11bd64ba8991044e25e2379c6f50de6002a1b7c03306dd1fb662485368cff0d7433f47e7938e0e044e647e3848e07140d381a900291ec610687b0828b079c0a247b187ce24ea3c6c78d0f620fec1fe8ba48f632e9c1ff8ba28f1b2bc457783f915d91ca63948adb15b20fe456b472997f60ffc1fe8b3c8bc317845b68adf07fe2d9a2f0c5e107fa0fe456e45e18bc22b82345cbf101311a1e5ac838116b50f0e1e283c307c60aca08ec059023a0172340c22f03fa17ba33fc1b100e119e613181a5038919de1f7854c8ce3131426082490ae5183e1f08433038d162e2c58c20894f1ec430784a70f5d19b62a483f3016602c4334c26503d5162e151858b06f5199e3ac875f054e1d9232dc13515fd178e06d843701c5127e17f829e8597096416542a988560aa2136c26d0545125624a85e28467127c1194405880a0bba32cc22716c916be0d785ae8ca70c84617464f80460d92326c4390a5d190e1fb8608833f009c0cf4639826a187e14b898a8c2f04d4005460789be121a2fec3e10a55116e15c845a8bf717ec5d5849b16f517ee24c849716f117e61fe8baa8beb082c0f545f38036005c0d6815a8be32a1403b8ad08b4f139c2d345e58bc619bc5c245e38932126c5d945e187f62da22d3c38d0b4d177e2838245037d17661138a208ba32a5403b8ada8b632fac2d5c10b0b3b167434745a78a72142a26ac32f030613521b2c4a106c9168e112822916350f460de8b36813b07e404e42bd8a6a0f4415e457d837a06d22b8c32d0636071a2b4c27702e507662e881d88ac70b2415a432384c6061a0cfc5b90646067c2b1456587560ad22b1c59b05dd1566107855489fb13f403d8079150114ce188864f0cb51496292807b00f229fa292cad900ee2a4228ec6190c65141655480791705140615f86050c2d13f655a807715cd047621e811c89f7116c2fe85aa825b06b409644e18356309a07bc49509322d2a026c48901ee0132256c30f095913665bb8af1044a2e3a25bc63f06d22f141bf84b6899330741058142809b168c02644bf95aa01dc54444bd828630741058160896f1f9c14e44b5859e0a72226c44d002912c60d181c4895b05f4460448987320ab222ec2670239116e1cc82aa889b02fc06183f1003100ee602803a88970edc15a4449886610320dbc125036d0bee17d81c6888b12b401f44418a6212c2212c2ef0c5a1322211c4e1099d105601e8247007d104e13381208823068c03943df8b3a19c20b7c16f02da07121e4c61f012d0d9619082ef0b360baa1a4c3eb0a990d16156830f0bb20bba19ec3f9092e0da2185c53f0a4d0ba60d28186836f160c0db42cb8252199a154c5830cb10a8609483c881d310740744283884a104204fc1f9013d0276095809c84df04ac2ef426d85260a82135c2c10a39048e1a5812284670bf430342238a0203aa0afc49f0c8505760af828502b9087e1ef85328407008c17441df841a11720e4c49d0595070e14c864c8383086431c419f804e17ca0c7c21b061505ae1f2848882d30d74211415184360d920a0c3970ff904b61a8807082470d3414f40fb84ee0a140f440f983ce3072075c2450ae5037e0cf818681570a1413f81be813f097c1e980930a3204e405c81df13c616d2020c12d025e037c0208524813b08c40ca85fa8083027406f8041019e04b4098812f01a21ffc10383df02661fc42c381c10946048c2af842504aa027c4208415046a15a433f86810c6e17ec1a18349032a20d441e84bd0155027e12a8041084a157c04e80df019e04b4098812f01a21ffc10381330fe2161c0e08123013e104c41a84b9097e20f4055819d0462228a04fc1c101be010406780d1013e0954212855f013a04b4098812f0ffe081c1ef8587050e048c13c85f7089a2ff4623857b0a22145441880b9011a07b204fc12f026604b43f88343069220d425c883c813b010406f80cf0082037c04f809d050e116c02086690aaa11cc06f81c1025a04bc068882901d6137c41e40eb825a04bc06f804101a204cc3f881990382128c075409d81be010404f809d050e116c02086690aaa11cc06f81c1094604cc096812f01a21fc441e819d01d70d24073c7ed0cae0404033409f825a04bc068883e813b010406f845b050e04b409780d1107e19a431c404181be070422d8287026604bc02086e30dc21fcc04e8199033a21142b8809f0a0a18e4240855b0aa5027e020809d025e04cc3f98199108a063c425826f025a20ec098880904f20f7c04f80b9011a023c2f2885c813f010404e84fd050604bc09987f3032a211c0e080df033a)) (q (ReplayFast.packedGroup 6 0x131425489f48a8f07540e88a288a7b146454944e59426074c504441f83661a6a1ffc0870e210fee043877c87b304d450743d38e1e1c2c15387128683282c501822b13f90cde1ec83dd0f29027e04f82f6865b04d432d822714550bde50885d914250ba615383fe84af0a7c50a42058e12024c389410793fe0246048877f011e1bda048c09101261bb206bc6b30fc61b0a04fc53d0a8e15242768007026a086410a820f043607d413e8285002a006c1ad81c70842081427f825701ae0b4c14d8387020e02cc04f82e905ee1f5c366871d01260f4c11080b9027216d43a888e3177a014402186ff04b2042a17bc01b002a09f4142823906820cb435e86c108360cdc17b84a3094a12ac2728173101d0d063da87a908360cdc1a082f78ad619f430c82f6868309f414284a3094a12ac2728173116d0cb6094813503ea09f4142809307a6088405c85b7005a3114196841b083e1c3436b813901e61d040348bbc865b1614318856b0946139419687a506761eba196c33706821ee2174c6b70ef21e243bf877b0252106c19b858504720f4c3178c450ad6128c25284ab09ca05cc456409f800e000c234827d086a10f417680e5180a0c2404f86b700fe1b5204fc0070006039404f82e8861301545de42e98d6201fc36840d7803600541ad81c71062170c1c6409f813e1c7438a80d70dc9027e09a81390bc21f6c364809f0f9d095e00d801506b6071c0fa87550d661c1c3b8825705a60ba439c83090eca027c3b9430988d210e426b42e986b611a413e8285177a0154034819f02e20c24263859e84af161435981290eaa1084003813505360b1c1c3875d020e106c059876501260f4c05c802d044218c409c833706821ce43af84cb0ed9088654d8a9f072e2a72102c21b0432005410a820f03ea0884151820500d22ef412b832d05d20fec2c6c0870d6d0fee1fd80870a671ab409c86b087f704d4581432d8112020435942e98eaa1ce438386d3027200cc32d81630e45095e00a81350efa1d8438886c30e8a04a40c6813904ae01fc36d80330e5a08dc4b8858c840b151c10d8219003600541ad8549042a088415182d3038e20cc234827d050a081407985b9065a30bc3c7843305d10ef639486e085d30a8c3c687690fc61f0a110c27d044203cc08d4221802a00d408dc11b0ec21b0c03f86da8237046c3f186d2823702043f186b2820f10ec05783c481a713e42b9409d844210c404e40d1826a17d204ec225044e041c2ce857a809f013c21a843d01a22c64003800301ca08941138afc809f11b40038135009e02746178b29023610dc08c811506fa07bc17481d10efe1e040698af707f62eb2069cb190732034a174c04f02360464417411b813a013c001805f106a2a4c09a809d0006013c02f883503de2ca40218421163207443768253044a089c08485cd0d1a15ec3c540d1800e000c072811a813b10ec2198b19000e000c072809d0236089457e409d887610cc58c800700060394113811a809f2c640038135000611a4027809d086610ec42284cf034a0c8c07280d105d208ac57b83bd15050ba65d883bd159d0346003800301ca034408dcb19173a08ac57440d1963207443c0878b044a157c57e409d88d2135c0278c2f1726113c09a8bbd023607bc56181d10efe027421b86ed0122030c35b409d88da001c1be8781175a0fe45d8404f809e20ec0038003072a10cc21d80e5013a0c4429986f10f7e157c0688afc813b2c6453e822b14dd013e422846d000e29d418887b5009e0df43db809d07f20e64567811b826a11a441b811b02770ba4267409d96322e6404e88370222034e1128afa813b2e6409a81ef10822b2a027c31102fa108458c883b026a0fdc21b80d30f7e20d437882530c1a184c2c18beb03de16845df85930d1e1dec027813b013a209a422c46909ad20f62368007107921060e8877a907f1dfc1538774907b0fa41f183789077126c58c4839860a0a8a41bc46909ae20d600381350162235405a483388da001c1bc843306f520c62368007076230bc21a837c905f2aac55c8115044a2a0a3f6c13502ba000c00682170176056c0e381a7069600fa3f1c089010e1aa23e5c351007913ce3f487cb09e61dc22efc46d005e084c2ef471b8e321c6c23a870a8f23069c60f478f800e000c08a80da8e53001c00180e30e511a0e3ff86788c97192c59846799656168c56d464987022dca100c2010c9213c43f6466f849212ec327c1ab02e5033e06780810d91185e11582271499183e5368a63044e29822f5c10d016117961258c048bbb284c0de8a1e8b5b10e414f834b050d00862748387004116461fc8590892b125433785e509262e02081c3110205008601083788b37175409d458b8f1e1e4423840218042162a258c021096115c60108682895f008433c4425804210921c4c0210c1d0d9601087e285f700842b842e380420bea168c0210c9d0a46010836482df00840b7428f80420e22146c0210b350a2e01085ea84db0084136426b804209aa143c02105210a06010828e81fb008407e427b80420a3213cc02104f5071e01081c6838b00840e2423b85820be414f4233804e12ba099c027046504c6058820d018d04be163844a8137155c04d40d389360b8a020c69b02721a5a010c13304f225f409780d300820c14010800104750086098827912fa) (q (ReplayFast.packedGroup 6 0x10762c188a2869313fc1a4429d87e6086c2a941f78432056a0eec41707aa18cc30c80ee824f19245ba40d381a6144411184b309ce13ac28f8521031e230c25184b90ae609f4125855507960fac1f7829d024e07dc0ee8089010e201a0eec7e70112077420e808710050776430885903ba200220ec417067e1074043880a883b160c21585b483ef1f9c125851d0afd049e093857b1199049e093885b10ce21ac40281dd83ee13e412d809303661a242f681dc824f16c403f8127103a208c40f833f0b0610ac20e85b584aa302a2d8c07f104115fe4298081102d147628e8857109e15fc426451d8a3a020440c451d8b0610ac04088130a3a20422bdc8151196214446288d1119204a420e825b0b0610ac2bd457f882e160c21582550af70cfc60544f984b615fa069c0d30a9e13e4259c4710966309c13f857a81a70a1413e8c270966034c23841778b0609540bb86808b4b10ac2c1825b0a322744605451d867e1f9c07784170a3915ee2b9857509f223b222cc3e307ca181a147c45108ae0f02099c2f9038d009e0998027051e0c5c22c45638762071a222c44500791536201819a8a970fb40e34547892e0c442c8430186a20c022a1c3a5038d109e18884270545150622b8c0681171804308808a89cb0ed41be8379185e18d421a85c1038d11f621a834b038d0a1e21c8286888f0b141da82b4887f0fac2fe442d84e609fc0c34411880e0be40148383038e039421d843d0c150c0602a84108247117c47884350602115409182a307d2071a1edc1a102b209d40c343b38a6211f20f0c04103c214aa1adc01b002a0d6c16943ad976a089c5bf4341875a158a189c20305fe0c3c2ff420588560812127c04504ba10fc223824e83eb0ce40fa42e98862012c2d842cb9496185c528429b95b61ff4569428984320712129c47f0fdd08fe27f8554842b0db41ed410984a60422074c08f03f602e2065c0cb085a03a2062c21b07e6031201cc26f0c0a00e2102c5190af507d62148312839f0f9c0e3419b89d60ecc1be415f86960a2209cc45902be09ec22a409f8706071a020c139089e027c107804108da10e4297854d04360bbc21e84690432066c00a801b061211fc268419b826a066c0248a0e8337041c35b4139808204e40cbc3ef069a071a09cc215041e04e43aa821b013e086429e41398082081404f8219042a086c0cd81c7066a0d441a6834f0b72122c2ee86990eda04e423c87588273066409a8a27032e04e439c419b800e0864107821b0a860f941f780b3003605c64ff81350a8e284a020c007026a083c10d81cf033601045098171038e150c1f28547016627fa0b8c0411426066c09a820f04360bbc4ff81d1141d01060cd8041039e081404f846d04320854107821b04fa0a1400a801b07de19dc0e385110842168461380f10a5e2ef402883b3008601a40b882e903ea1b043df872b0de2160c11b8193059507d60fa829b067604a4047823e86771b3c35786ab0b06096c5f68237032604945ff429b8086071c177842103ea0cec14d8a88867704a419d823f8e021b9c2c1825b047d0cee12c810b0b9a1a345f68087071e1f32174c6b30ebe1dcc375825b17da023c2d5419b8436083c35b8129042a1d5402081cf040a027c10c819b002a006c33b85a10a221dec0fa827d050a309c078878b177a01442c180690dda05c41308725047f2fb411b819317fd066e10782150b861d52020c1cf013e086410a820f0436152c2a081c705de01042d0847f003601240a7c5dd0ea9012602484e4808311cc10281350432083c10d81f500821dec507801b08fe1e140cd833b029e175c328823e808301040e7854b038e150410c820f04360a1417485b700350bbe00380af087602ca174c007026a01cc5118547140204640574041826a086410d8015141e086c10c8015039e152c0e3854108da001c0018469041e010402d85a10876046408a843708fe30bc177837d068201243bd87750efe0ba43c04049826a151c0ed8a38808308141078bbd0082083c1028bbd0b4a086c10c8015013e08542da873b009227da2dac5dd0bb116963bd81390e8514ce29986b686af0eec617429b83661ada0e7c21b043216e410282150b8616d43ac81cf06ba0d5c3b6848b053e11e451e41cf8436085410c85b90b861acc2da875907ba1d7c107875508ae0cd4102809f03ea1a642ec8199177a010c14d80650a9a284c2d285a90a222ff401680b9039e2fb43b945d98d321d7c09a80030e72017409c804913f1065e5de8043032d16e600a835b00350ffe1ac84ce8537138c245420584320ffc14d809f040a153410d82150e0e14f42dbc47f0b4114f600d85dc87ff081414d8219013e083c10d83ff0a79081610c820f04360f941f7801b04090ffe22b834d069e122c2a6429b842a0864383821b013e083c2a1829b0a7a0d442db429b8a8616e410d82190bb2006c1ad81c70e1e150410a87070d5a083c384846d000611a429783bb077e10ec21982d30dca0bbc38a808f151e0b74386829b07fd176610a82190e0e170e04f85dc8b73086410a8707013e086c2dbc0150bb908163568007016608144ff45b586b2168623484ce8b3b2ac41cb8ab48b2711b4297453d838e11b432686ad0e12001c0e3843d08721c7c05780910a7a1c4a04ecaab013a2ae22b5c70d0e32000c234803f0e06) (ReplayFast.packedGroup 6 0x17a11ec41908361e9a11cc46906960d3c26041a38346061a11bc46d07e614ac15a8a93167211b4003880916850886110823716c60e645b5423787360e7c5b0421b83a6076c2ce4219826a17ca04ac09501221aaa107cc21142907de45c87c083cb1d4c289874e83c71dcc289876e83bf0b34181829e8383144c28b878a837b1fac28c8786836f013c564418f879a063c3cc41ab84c6135a0d2c4a909561f820c7c3d5079e1f020c0c31d038d05862ef850a812b03d41ca8091012a1ada0a6c4310b5615e208cc2fd08aa0fa4151410b842622e2031c4510942018a083c2c5090e0fac20740d380b6117402e40cf853213ac47640cd968206f4591407f957e0e0455e4015882e0052030c061116a08dc4674061847a08e4455404d889e18ea00ec0290819005619f82f2802310ac067400580fe071c08c807f01a6005414a829305a6053400c81b1020e12cc14c810b019a0a5c00e804d0446002400284670022098c13284d7086a0394030874b0ed61c5c3d687310f8a1be43ee818d046e07f419f841707aa06da0a6c0cb0029041e00a807f01a6041a08cc07f01a615541078010821713fc1c541078436041a069c219035e07040fb8553096606040698c1c809b06ac25d8c268023004400a822300fe071c083804d0539041e149829506b6032a030c29905260a5c3c6404d85320024149846b000a0a5c297843b086603943c6876b03661e0a008c015052a0a4c03f82d3001211ac002810706b6006410d818f053a01840d884b3184e09cc29781c7087210ec21983bf01e2039458f829905260a5c0088aaf15ca2e245c583110099041e1498a32819b005414a829300fe0b4c111875b019a1ddc0d982931639033600a8295052601fc16982230eb6083c46c8555047e1e5c06980cd020e06ac0d281b10e4e1cfc00c81631421041e10784b303ca0542066c29505260b4c06640d3841e06bc25981e303ed01fe00a83eb07e60fbc083807f0f2e033604386ba80ff00541f783f300fe034a065c293142901fe03f8549002a00241f783f307d60f941e5844f05320a540028467052e06bc61384b3097212ec0fb840902c2060460e826509ae03942a085e50056032c36e86f30f8a033416540cb81961afc04086d88197001400480e505320a4c14b833f0f1a1be43e887310fba1b8c2c180ca820f01fc2a4844f002a002411182990526001414b8107035e12cc0fb840903021dac60e878d04ca0392083c01507e60fbc069c2930036285203fc07f0446005400483ef07e60f94149854f0432083c00d80b30a7a1d9c35a87570126281203fc223002a0fcc1f5853b05320a4c2b9824b0c961b74362807f0ec5033e2c18c0a802b088c00a4063864a167a00ec4b9060d00560698135008202a42368007003a005405b80cf00c60fac1f7853b06f2308400d85dd0c961d82031c46d003a033c29780b7026a010400384690aaa08fc0e38063034a0aa407d4063800e11b41bc81c70a5e000c23484b304c6099426b8435064a018a067c041000e000c23483e5047e071c21d843310661094031c0e50bca0ef403f80810ec10056069801d002a0fcc0c78151038e0efc031401581a6007409a804101521acc06781a503620054083852300c61772083c015026a14cc50740cf81a61acc09a804101521ab40fe801d0a2219bc23680cf020e165429786b70a76071c21c843b06761b02083c6cf0a22148c083842b0d8d033e61384b901a604d402080a9003a001c0018469029a148c0f2810b00c602c40e284cb030e155412582eb00a217ac08c83eb0d5200542058a0d019e1b0a0a6c04108da0bbc2ca853b038d042e61384b9003a19bc020846d000e148c031855507d61fd41bc86c30546049a054c1af02b5018e236801d0a5e144433780410a7613fc0e38421020e02340f284b30362069403186990eca1d843b986b30e720f340ef825f0dd6179c17485c90ebe189c21a83a106c61da2031c4b3034a06bc0d88189011a071c210866f0006018c39b871f0ea61a9c367823703fa04ac0ef80590e0209742f3804511c624fc2f740638b0612cc0d781b1031202340e38421039619bc03187210e8e1c143a286970d6208dc1e681fd0256077c06386e90032098415c827101520d2431585d702160e8c0a680470ba5018e2c184b30362062404681c7084219bc12f82dd03be1bd403181fd0692300437385e70d290d262c188e30d01018e0d781b103120d2434986e50b9601142cc80628967309c2b681c4869306c40d786930bce1b9216ec007038e11a4154c4db0161041e020813502a21fe407d86b30d9e1abc126826304ca056c2c182370d621aac356818b024a2fac0fe8bfe803b19bc020846d000e04d414e834908c2154c2a78253104a113c33681ef003a132c08386c70d661adc36786af0d62146411b818b131a0aa2083c13503de30843378129020e1df439687c10ec21f343a2823703160aa2083c107010e1d92083c13503de041c04982dc820f04d40f7810705bb021c3aa4107810e1dcc28c8ac0803b04d40f7846d000611a408384b905d6102400e879b0b161e543ba87930d721e6416e836301262b1a00ec00308d2041c25c82eb056a308400e86c70d921af436082dd054e2e7a083c4690b3d00762b68107036206bc00e82f6820f04d40f7815b038a03c400d8267020d))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c0bc819f8cb22d420bcc13508d2067c1d284090e9215245ab407580aa005c024c037003100e609a8049007207bc07d852300da0cdc03a834f0382121c21285aa80eb0cdc09a80fb03de148c0368439038e0f2c1f083a700ea05e421484a5099616aa0bcc13503de144427480030e7a1d3c35880590d2e081c08983470ff20af4105841a80eb010c27480c9000e000c02a805300ea1cf43a986e90e8a30f406d803502f210243a085c705b60cfc20b861505e90cde09a80fb03de148c0368511008613a406480070642006c00b8c3d0caa082c0ad835107121d3c35887530dd211cc19b820702f20f7c29a406d887204d41f387b1041a071c036834f118e006201cc049087213a4003859f07ce071c18b83c1069e0d2c1a8859d0e761dd43c287790d36015c2c4878b187a1bb4218836d00721df22cec5fb0c5216722cfc439030201242d1813507ca167c39d8055094a005c265815d0b570b4c520459f8b3e015402986b1011e1ba22d1cab1154a089c562459f802e167651a81d1140d012621c84e9000e04d4234819f05f60c6c1d280d308120f9c0f78c3d00ae0c84024873a885311b42938529075e19521d1c5a315a50916122840a83eb10a415381f50c3a0e8a2ccc007026a210c0f745958006017c11f8439038d024604880950d8d163e2ea813c8aff06f4549457b85a615e65228227145d15b623484d08ad711b4003858e88f304d4216847889d313a42b4c5a3053507660e981d88957135c09dc007026a11a4255813a895f135c09a8469085a2ef425784ce864704d4191456784522ab2191c0fb0645159641f877a8ab3058c235454f890e04d400b815d05a628da18ac00308d20c541754543901a071a140cc2105460f8c140451d860a130a25ac4b515a913a656a8b2b096b08ac5854483800611a424f82ff05ae0bb413d82cf062d119608881c6888b149c2ac852e876f0edc03c81308047008c222432780f6119428742e789420b9c18a851c862f0c5c1934449804604e21ffc27b09ad0eee1c184b48757128417582ed062a0a32098c13101690dd61c1828c86a70e1c27483748643014c00b42e3805201ec07242c187620e9409982e305820a7a168c0fd093d0a4609a815c84770b0461040d387760eaa031c0d300ea234c13b88ba803b007411d80630ca60e24136401d803a0a440118a5e803b0b44190801d0c1200a40318a6b0456293a031c3210566128417382fd00c500763298353003a0d84224435380520a42186c4830b5d0b8e1d88542851b10040e3401d851a0b8c00e82fd064223c4532401d803a0b8e19084a10566194c1f183b107fe071a146c28d05c60c8403182b285c70c8425082e305d6008c159865307c60ffc2b242e38ca60c8415983b1074a0b8c1a9830c89b313642a7822b044e2b922a7cbf715c50a36190828d0c1200a4159806315de2e9c1158b7280c7153c031826a851b0c84146801d8642128417382eb0ca610cc00e4565838e0c3421982e68a9f0c8443a402785fa04641518027071d0ece1d988770cbd0a260d382888a932d7c1fc8b588a7b0e5c2e2409987320262299c00d0d66002a298c02500bd061624e81848a430c3c3214373852e0dca28dc5310a350c9e19381c685870b0c1d282b48a3f0bfc2b0451d864a071a289c2c30ac913e660e84c9097a09dc0f644f583e60062259c30f0965029e13280a689cf0d6423f8004858f188c1638319050e0aca11ac2350acd07061a681c0829b09840a64031868e00c2145c37f0515104603d8410831f0dfc0c7404d809a11f212dc0770bd5081612d820489830cbc15940b180ee02c20f9c175034e07ca147c52f0a520a3c21d84bb87ca071a259c0010306017a255c26704c602ba254c219094b132c2434481842206fa0fdc1fb040e1e1a23ccbbd037d11de0df850a88d71c8c35780870e590c1e09281290d550a2e14584f309de1dba172c2e5060d119e1bd83c288bb16142c387e8851713d427941c186a20d2c1a781c0839f00641458351039d1166376877b00961cea212c13502ba1e44020848685a70b4c38d441b8e7a1d3c23d8704881b0f8c1f2813502ba1e4422c848704fa193a0b2c49b02c900e61ea803887570eac0e3406f838e0f9c038806f035a0a2a0d1c13503450d7e0e8807f03661d82174c0030cde12e401f42cb890e0b2a0e0c017026a121c1af815d03820b4c174440b88da141c01743fb8f0e11ec3ba41918322067434b43d187c2083a1e6c3d1163d0efe01786c70d961acc35c86cd0d8213c415383d117210ef609a8c1f02ba06bc24343a1825604a4348429583a20a521cfc00701660e4c1cdc3ed0176083a1adc1350cd10d2609a865b0d0e1cb40b1874481af001c059846d0a560d6c06b834907170fec3aa435b8f821f8c3b2434981262a4a19dc52703dd0c0e61384d085e709cc2b442e9869a005c50d42c5826a11a426884cf063a099c1a5834d06a2061c0d0801904ad07061a6835100320b120dec1c1037a1f520e0c1c10fb214543bf42dd84ca0342169c2d30fbe11e43cf42d388ee11ec3ce42c5869615aa0d2c1a505890b3609a81ad001a05620f0c46d03c10b2e09a8217002e0572162c733094a1cd202ec31d000611a402e835d09a50aa60e88b28852b2e4c1cc8b9884bf010409a8481015109761ae8359003108fe001805906a2) (ReplayFast.packedGroup 6 0xde4110825500221dd428c82050112089c0e88aaa802310ac2c1826f0c0a0d0c095841708da14bc05c81bd002102e614e8473057d02ae236802b00da001c1bf8379031e00b40188057042e0b34234858b0ef21a7c3d983470a3204ac14182370f56071c18a8408811f00c402b8217011e22e43e6408f80da00c402b8217011e22e43be408f80fe00ac036803100ae085c28c82370185022628c8b8c80ff11b4015806d0a5e00c402b8217059a1dfc3ec81f70d461e641a387a9053e063c20b807f0e5e069c5f987f30eca022436f407f8b0604ac09a8195046229a452e8a6b0aee0732036c031005611b409a81ef02a2149a00ac5010029015e015803100a60304015803100a600641a88055805a071a029c46d026a0fcc246852703de06f411b87130faa1e6423d8b46806f04d40db8a9e806304d4029803100ae06b40ad815906a200dc015802d038e01fc0f78055017200b40d68135024204b40c3806c80ff11b4185405584e6015c1a8802d038e04d40298031035a056c0ac803700560ad4274846d03de0154254848707ea09a408983330cfe137c241857517ae0e4202ac13503de015c1a8802d038e014c01881ad02b600dc015825f07d61514610856d00aa104c048807f15261f043be85190f99015e0298031005604d400b8c1f01f6164c0298031002e307c09a80fb035e0624148847300ae023c0558072811f005c0b883a10e761dd435b869b0f0a0d1c0ff8251045e22fa029c031005611b4020820b0a5606f402980171472291c1138a3080e7005c0b8875480a700c403a802b0082082c236852b037a0a14094815700e6014c5188091011d04a60158041005a00c4105827508da14ac0de8037026a057405c812101d3024454940b9805a13a40038003064202e203ac041025100de018803701d201d4094c34f06a20b2a03ac03708da00ac01880e9041614ac108800706fa13a420383790ad60ad419981c7070a01d40b8814e80eb09f42748007000601d2074c037000e00ac236837d09d2101c2b58031056a04d41de801706a20ccc19080d38a4e07bc048857e806f00c4015800308d2010412f803706960d4414f8017183e1e4413f84c5007e15d40308a3e817303941948408811f2ae41138ace806f11b4003856b0a8500c600d82f6805b13a40038003086a10f4072402b887200ac0168037038e0f941f3848d0036023c16a82d30061023e015802d087200dc0e383e700360f9424680650996021e018841b142204d4507817f13ed019600d848d0af6153a01bc02d06a216b400c8a14805b00dc016406188d213140d284a6805b00b4015843909d2001c09a800300c2071c1a7834b06a2005c1ed8291084a121c01f8041028e09dc13f812105c101861f083e508ae00b401585ad087211b403283bd0432005c2548473011e04841268273037e142c2b9811b08ba11b428584e9000e03541b7837b08d6021c09387450f9a1f24361877d00c2062c28a82a0810f15643fa8745010e1ce2047c43907ca01941de82190056115c00b806f02aa12a4016806d89d2001c00180db04d202e2032c3e508ae00ac2d6843909d2001c0018275050a09f409080e501b603cc03280730522121c26f840d05ca00fa032c27d07c20f9423682110a1615cc001800709d2036c0798bbd050a115c234801702ae0dbc01a84c7060500b60a4802b0b5a10e41ca830f09d211bc2368007026a000c0e5832309ee07bc07d85230416039406d851102b2056c2398487069e071c069838907960f9c1d382af002e181c1b782bb0a0e30541a4858f079a1d64299876f0eba0cfc10382bc805713a40038135000600b40f780fb0a4601b4047820b02b21fe4190802b00c9023e09a802d03de148c07d806d08720c740e3801b07a1019613982e0805b10e401683e5030100b601c802d01d1017624681710e120fec018c579142500b602e843900ca071c1f2808f077a00b4021805302520a940b88709031a1dd43c3870900621a6a094c3e507c20f9c274846d000e0f141bd80d5023603fe12281be81d3023c02e802d02fa13a4003800308d2016406d826909a206c40b480b981da0712047c43900ca071c1f3802d02fa0c84134805d087201940e383e7003608640aa81c506420f841e5802d02fa010c2d684e90192001c00180db06ca090c04780b900920e2a05cc00700061bac04386f2811f005c00d846f000e000c35b85330fea06cc5b8405d805a05f421c84e9000e000c13e82f700ba01940e383e700eb0c8401582e080bb10e4274800700ba0ca40e383e7074e0c842048c3c80cb10e422b831b078d00e62368528805b00b41ec80750e7a010c27480c900720c8435886e907ba012419b873a8093096404780ff01d100e621c83e7038e0d44024402d807210e41ca830f0b3605240e78395061e00e42cd85bb00ea1cf40e086b1005a014c374808f13fd00b61ee812903f2010c34b8347033201942d48101005a02e40e881d7147628b4491821d04e101d601c8395061e015403a85bb0b36052400c8a1303a227fa03ac13500ea0cb45114057826a0a440d084a50082056201cc03902f2015c194865b087204d4204819f074a0bea02bc05709d2001c61e4179807205e419781351449070621c83e7030105e601c865b026a05e41f382fb033d05e601c865b087204d4190823f0b2a)) (q (ReplayFast.packedGroup 6 0x19b201ec02d00ca006400a802b008200f40228239038e0fac120811a808b00b40328019002a00ac020801109d2001c09a846902ea0bcc02281c707ca096c05880b301be0d6c29f84e109a10116016800306961f2a01ec045047200f2022c02d00ca006400a802b008200442748007038e0f941f580b1016600fe1ad853b005e046a01ec4e9069e0d2c1a88074805b00f4016843900560f940e3834b069e13a423480ed048e092c2628061003200541a88017143900f600c8015005a10e401583e5038e0d4400b834b069e16b4020801109d211b4003800301e606fc01f84250916154c2aa8523077202bc1c6810f0a1a05bc2ba402d803200540158041002213a4003800308d202c4059811101aa0d6c016862d038e14fc1f58219041d00b600c8015002213a4058811104b60ad4199834f0589006602b802a802b00442748007000600f405180db00560fcc01e8439038e0d2c1a784e908d20054076824704960184262860e802b00ac1f9803d0872071c1a8834b0082000c00a80f3007e13d40634015805601040df80f308d200ac1f9803d0872071c1a7834b098a059c01684a3000e13a400880a3000603941fb8351066a02942d68041061e04d40b680c70032056c23980450d3a1a84352869f0d32107c1ea8067002a05f40b28b70808b04ac022819d01cd01163e387e50f3a1bec3d785830862077201ec02b07e6015403784e900060d3c1a58351003200f402282bb03e601d661580610c1d011601e806f06a200641a5829f069e114419a801100560fcc04684e9019211b40038469094608e4262802d049619cc11183790ae60a243f685a7049a043c23988350dea019c3e987e50f3a1bec3a686a5079e160c2158045049e0382033c19109ba195c080861b00ce1a7435080ef0d3d00f6037835100320d2c1a7800308d200f403a8239098a09243f840758022000c1a58351007a0a7c1a784e9000e04d423480750aea036c086842d09a101d60ba806114cd01be229802a80cb004427480070006044421a80dc805b0d2c1a7802b08d208e427f8670805701d4032807f036200b422784570056004427480070156006c1a0809d041608440ab80af0166309c08683e100de150422f80d5023502760168011015600ac00d806500fe06c42748007013a043c08681c5025a03b405c80b307c2091408d4095851602543b040b988da13dc29382dc813b01fc008802b0156006c2548149005a0d0418784e908da001c00180b1015e0e542d683e1075e0ea40e580d104e6036c0df850b01e600cc1a4809d0b1e0f32055c07f00ca00b4015801109d20b541e8825a813b1d8439c872302c6049a03fc02d00fe00ac1f3801707a101fe015801109d211b40038075002e096c05880b3021e01fc29382dd010f12340434075805a00ac1cd801080cb00b40158075013a006403283ed041d019604e802b00c9028620480e4813b11a4247802d002211a404e80bb01410276008802b005a01d404e848708d20864050c30109a1027622b8285017a191203ac02b090e00b4008813508d2057405d801704320c24268402d80560044274846d005a04440e3834f06a2019405180a10a5606f403a8217002200ac274802d0222071c1a7848706a20194051846d014214ac0de8075026a056c23481a109a101d624382d3168d019624380170a9e0a442bd402d80560044274846d000e000c04e828504fa00b406d80e5038e057c1a7835100ea01941068213016a03cc10a850b007e15cc11c8172813b00ac2748007000600b406d81c7069e0d44243809d0032031c032409d8056004409a83bd02b6086413f87ed01e500ae1a680550022001c1c983e90056082407f402b81fa001c008839309d20fc412d80b1021e00ac03fc46d026a2ef429381ea80570fa4236850b002213a407e83f10162001c1c9825b0a4e0d6c13e8573005601fc04ac28b09e613c43e4407f88da149c2858b17009a01fc0f2874680ff04d403f8b5302fe29ea03fc227169901365cd8bb9044e2e1a015c7650ec21ce40f187730ee20a2c1288419046900462368135002203f401581ef005a065c293402b802203f4236852f002203f4015807f07de06f2015c02b0022013403f883d152601b4164817080ff00441a68054809b00ac008834d01fa13a402686b700fe071c1f4883d0efa2a4c04a878b011e1e0406a808181021b52047c55f06c62eda03fc01101fa10f4074404d80220d34026406d826a0a54110402b802203f43ec801101fa00ac0de8057805a065a015c01101fa00ac018404d87e20152018c7cf08da14bc3bf81350abe2e745b781d1159d00ae00880fd069a10d40cb81c7037a0fc41f486c70f8200ac04086de805711b429784e901aa024404e86f6802301b40188057042e0b3401584e908da04d4001804d0022105461581bf034e07cc06188b902a2142c0ad84a3079606f42b98473046e1f5c3ea8765047a0802026c02d00da00c402b8217059a00ac23680070696071c1e583f310120fb40de804d1842177c11b87cf0a161e6435187d90f821f9c1a38282802311b4015806d0a5e00c402b8217059a0ad4003829f00fe023c1bf818f06f202ac20b80b900221a7434d833f0b4902e609a82210f16086c044cb8d03a22b02008c12b031e0d0c20b8583085618dc346813508da14bc15a800706fe) (q (ReplayFast.packedGroup 6 0x444224039808e00441ab84e908da00e2023c4e9000e153201cc111022e1fe4147402d89da00640178039005a1b0c0418760805b0064276803900c200bc0168381019a00640308041008e013c2a8406189d211b4003837b080612ec1bc404f803211b402381c7009e10cc297404f89d2001c001859308760392023c01107de0f941598c210cce2e82016c4ed00320044274816b008e02c4086802c8073010400383eb0072071c1c7819b0aa1011e00c8041002204d423481ab03d100e627483eb038e100c1c74019800a0044274846d026a011c00c8265007207bc0f48511041608242848065022a071c1e5806d012a0f841f485c10036013c1df85dd0ede1d6423d806080db11b42848067964e2d341138b1680cb04d40f7846d09ee149a030c0110cce1d7c3b78759040e0ce415e403989d2011c0868011005b11a42554019808e0044274846900c2011c274846d0032035421b81c7005a00e421f811a807300b40238019086e071c27480d5000a00e41c4811a807311b42848011185e06f406b83e9077e2a4c01a80930faa1f5c018c76509e20132016c047003210dc0e383cb09d20354002846d005e102c27683850712170421f81bd005a2a4c024806d03a21f5c3ec8557173900b635b87870f121e2c36a81fb01350066236801908da004400381c7007200b4617837d037a00c46048a92803314a400c4033848e00cc0d4404789d2001c00180e5000a011c1c4846d0a0e09b401780951665017613980f2809f00bc0088c2f0e0e0f4c1e6404789d202c4236813501a500b6008846d000e0f842334019826a07bc00384e90006039421d81bd009d005627480070006178a002c005002213a4234802d0032011c00a843b038e0f8c1f3805d00c30434255405d802210ec236852909d2001c1e1837b01aa017408d82450901017623685290036017202bcb1900a7089c5a7401588da001400c8529037a013c02b8019000a06f4023800708da0de40088c2f0a5200b427481c7002a014c285806101aa2a4c018806d0f161df40478780806300c43ec4061848a15d400884e9000e000c23480e308120bac25c88dc80a715cc075824b01ad005609a801507e215cc2b7805304fe09f4303815a80af006401684e902220e7c0e34047803200b42748007008e015c088854b0165015e00c8005005a011c0de846d0a522a4c00c8005005a011c0de846d0a5204d402781c707d200d41548b06809f00ac024804f075a2e52024c1350cb62d541138b6e808b04d45618b6303a22e4a01ac011185e159459c4019805a0064002801109d211b409a80450416083401a80470a4e07bc088810d0276071c1f4801b010d011e21d8570808b11b409a81eb0ff202b4293403588da09f4104850b0ae500b600c800509d211b400381350006036c1258573005a071c01a85710a16011410481eb075e1fe2022c003000e13a406d824b0ae600d414083e707c60f2c15d8011008a011c03080490f7614543df4049802204d423480490086012c02b8423030d018637e85150e01012627480c900c20124365406189d2032428a80490d9d011e1838003000e13a406d824b0ae613b415d801101921dec35b87870f161bb43be8775085e07ec2c38339008e04242e488e3182217dc29b841708ea0182023c6ed00221dec021804708b2068c34d4045800e02bc2368529000613a406d824b0ae60044276804501121dec35b87870f16087c12a866517fa2fb2030c77909721e12022c13516b900d623680070a4e166405a81bd002a03a2016c003000e13a400c80db049615cc15d802d000a11b4234844f0866100c29380450b3202d42fc850b105a19cc45c838d05b2003c01e8bbd07fd00b627480070006039200cc005003200b401a8061038d0116274846d026a02c429381ef00890186274846d000e04d4001806101ca10cc058833a80c313a40038003008a016e21980e480af1d4c3a785150e750116236852905de00ac04881bd006d00d601682730ae615d400884e9000e000c2278035070a011447880a0808b00b42748273000e000c170403584e615cc13a800508da11da016c01104e615d413380f0803309cc2b9800509d2006408b8015038d006613985730aea09d4002801109d2001c0018015038e006445c80e5086602d413180f0803309cc2b9846d02c1005623683ed02c1001600c8575000a139c00888dc800b00540088045000a00642ba829d00220722015c01109d2000c2348404800b00642ba8015005603cc0028545038e00b401a80330309015600882b302e21594503402d802215d409a8469002e0ba401e848b07b6134a002c0550446001c00a84ff003200ac0798575008204d42a9821908c20014336802d03de01cc0b8858d0ef9015600a8011008b14e400285a0807b00442748003022a016a016c469006a00cc262402b8446015400a4019802a13fc11184e9000e000c12580db01c610dc0e383f30235005600884e908da001c00184690ae615bc12580db01c610dc0e383e507d60de420482eb09721682008c4e9026a11a4008802b003200540168065007a015c0e383e5008a096c2b9856f085a140c00284d080af015c00c8015005a00ac01e822308d20d3c1a584c500aa15ba02bc019002a00b4015803d044609242b9805589fe046a022c02b0022001c09a83e50a76) (ReplayFast.packedGroup 6 0x242006c183099219ac2cb80a3001a0284198801c801b009408680e500b2024c006825a814719ac0c18025097a13e40d687fa8017060c01281530196002a050c67b0a61027e1cc868a803b102400e407387f201ca049c4330811023e1138b448107089c54a4081893622ca008c39705fa0042033c02900dd010e0008027027100d629e8ad2806300c4529401188aa0a8c15c837f02820aaa003c007165612645854007963e2c840088b1d1656128414b80070002019c0408035097e020c59340078942010c0038a728087118c300804314aa0b5c038831280cf0004250846300ce2ca2041c3fd03e1020623186250732198c290836a80232c8c58e84630022000404040118c022cac25080110969020652a8a1305fe0eec1d54011880e070c287830f08220044156401d804a1a1400e4069858e2c74163809480a32c4424c8b3e807b126c24c8b96801f003c01c800f056e0ec41d284d90632071a017c32f00a2060c078401d83da044c072400f803a003c160802e801f003c59f8b21006f089c588402f856a30bc18f826a803b003c00e8b2e802b13ac0174011872a0dda007c011002a003c03d84d8802b13ac1da8447002a144c2224011802200f40978037025e295a01ec01105b6020c00889f3006f00dc26c4011802200f4544402d844e00b404e403d952a089c543402d807a294a008c093002200b4040806916562ca45928b27092e076c32f83950c46284a034c011005a027c4c88b4f169a2d2404680688103024c0478b2b161602043ff408f81260044016808d013e2c244c88b1b169e2d345a481d50766023c32084410a3606d40be85db073a05dc0c98660813f08a414d8081807a02044f8409d84520a6a04dcb1d012b2cd41138b0c8127136401e8a568123089c59a408d8936021624b8b1a810730dc041844a805b00b4207808509c60232042c02d09c60212047cc1d0286072c0a483b2811b0e0c2b14089880e0b8a043c407064d0216158832b013e103a041c12f05860edc21e82788103188c16183190ac501a60e981b50cbe146c2de81bb03720954215814b0839013e04288e106ce020c1e4403b80d2113413a827d023a013c01d407f804a01d2037c29300dd01d6149800a80e7124c024407184f6127a037c077001501b623180678c4a18041cb834480cb0bfc16b844304f60a7a030c0790061016e1cc85be80ab0e64081405189821354186866a809f059c0be8660809301241b4404d87f20cf4024c37f17aa0a8a023c7ff15b5000e00180ce808b000c0bd40418006156a01fc003179500f600183d68073000c45e40378006197201ac0030b9d00ce001852c8063000c3fb400b8006002a017c00308e100b63018bdd020e2282015c003093a188200bc397002d00460088014803302bc08f80b2802f0c1440d401586a6220c161847d185d00461d883a5070e08ec0e3400f89d61392003c0030c3d00161b9800380221684003800309c60012003c003007e0d541ac8256800b000c09a835906ba097400b82170151000e27480070032000c00a802b000a02d405d8464800b011c001846d005600640a8852b001e00140038bbd08f2030c45c882b0a120fc404a8c21037a012401a835f173500ae0088469001e12ba00ac003003211b400a802b018a149a015c015000600640f080c7005600641f8820e8057000c00a81e10c8e006200ac003003213a4003802b07da071c00a882c8057006401580bf08da001400c802b018a141c09a81ef0006084c04a81bd009900ae0018007003213a410783f1038e0056088813080070064274800700060052007c01909d2001c001800f002b0f9c0e3843b00b5003e00c84e9000e00541f881c7022a00f400781310181005600c8005002213a4015804107e6071c2108015022a00f429882cd005a20d40a8402d802213a42988033008611b409a85110a5e098c25881e9045a090c046802f0b0a013c01c802d0dde1e8c2ab814c805711b4293801109d2000c018802b0226017a015c03104c600aa018c019005608341ad8598805706f400284e90aba011400c846d00561f54018810b0a0e1f04277804c80631f542368509006100ae274855d002230bc00c8007000608dc0e3802b022a00dc0728403181101160088c2f0f7a1f5c3d087890fd20a9c28b80448073004427480c90f7e1bc43af870f00721caa027c4e901921bdc3ec87650e5e1c4c01cc125020a09840fe819310e500be00887bd0f421f5c016c3cf03e9006600c804109d2001c001802f01ca00b402781c70072154c028801b08fe00fa028c019005e00b40278041000e13a400180e5038e00e42a98115022e038c2428155002e07140768070809f004423483ef0036097c267402d800e13a4001802f01ca004400c8041005a071c0888117087600e43fc8c2f007e094c0b8878b0f0215942af8a42807f00442d0402d800e13a4001802f01c600b400c8005008230541f5846d0a1a019a017c019008213a402a804f01aa10dc0e383eb005e00fc1cf402f89d2013c06a8019086e071c008846909ae0fac1f7804104ce104c02887f9002e046c017853b02e21adc040877c809f006402a8041002213a423480b100c21fe4027406189d2006402a80b1002211a40238263009f013c2674055886612ea027c01904be0104236852f0122094c00d8054808f)))) (q (q (ReplayFast.packedGroup 5 0x18a009cbdf0706016c17f831704060dd403580228023126c32085db098600ec17881490b0212b4453400f854630841678132800b0164002400b80160012003c00714e229dc1138a72800f00940038095000e003c00c80070026014400882270a8e2c42009c01309420bfc22482d70886015418783f7096d004e003808914a5001e00782a51646001c2a38b2a801f003c0098b3b0062003c58f40138026128414c8015000a00740148aff044e2c22014c01d00ae026c009801d005600cc02d802900de0172019c05503b20e8a015c0130136112404389f0803b004c00e809a8027026c0028035006613ac0158495002500ce01b8051009e00f40198b19162e074c33a808b0bd100f61c38426806f2bfc0408b04806b026c5908081161500ce0ec8052800b00140198b211656125c0128a7311662c72019c00500662cac58580450ffd00ce0028b1d000a29cc5858b23004a00cc5908311093616445954033800a0076250806514a900160028a71044e29da00cc01d1689001604a800500a20094009c8b300a200dc008c8b3167d00160088005008a011c5294011804a00cc008803508aa0bf401e804305460ae41bf8067028a004c00c40678746019c1128ad880cf13ec0414035804a001401a80670ad100d602a8a53011e089c0068a94802300940028035007a0e8c047801114b100d60128005006a00a40368089844e296a036c05509422c4c0368b18806b009401a8047844a011a01ac05516362c4c01a8b1880bb128403d8029080e070c192808901c60174090405581ee2c6c2488b14806728644f8829300aa00cc2b44055811a0154012408d800a27c2028c08d00a101565108a1700aa27fa043c1df02320bf414682e6808b01ec022403d805204e2012c03d004901d60188b3a807b00f40348a2100e3089c508401981f2079c00c405b85fe101c04382d10405001600284a100020b5c17f807105d9016602d8b2b161601643ff405b8ad2016601c800a809f00dc59f403d80d2284a006c39908c60b7c300800c8017002c017cb45164600761138b12801700bc005400d86fe116c610400b8016165c0e5803d001a0072018c227161d003600580310b2e072c01e804f001a03243ff404f8b2e072c14d8077009e2c4454383f9013e03d425984cc809f0a6c03b822709320164590403d96562c6c59d82250ba20e6402740318016060c2cb82330652128441480d909b6029a005c02f0016009659d801d961e089c58f400b80160a6c00e800b0d05007658d800d84522c2a005c025001601d4598400b801600c4586400b8c72002c006863d003a2c84595803d00b3016c544401d80fe) (ReplayFast.packedGroup 4 0x14017807b16122b441158afe8007000c0048b11002a2c2a004c003161a001c28f8a528007000c00485f1044a2c02001c011044a000c03b829a8013000c03c800a80072a2c001836100122a8c27e822b15750026004800300320d8400b8a970a0a008c0e58597000d005e001807b0d050026001807b053604dc0048225000601ec14d81370ace0022001c00300fa03240108525151e01cc54a4003802e04dc0048003154e089c56640178006008400b800b1542089c54b401795662adc55a80731575000e00180068013005c54c40038006002200bc01115450026546806913fd000e524800900062a4a004c017152201ec28e89fe800720e416c83e90012000c020838e80432a2c003851f149100660028019004a2c0200cc019004201ec04e402580222c2a00cc007007219e2008c0190021008e00c857c801b0064006401f803218fa00ec4630033014400c8b0d00aa048c529401980a2006402a8499144212640438b348033014402a8499166a009c0034015810a2c6c00a8b1307f201245864015805a2c6a009c069144100460038011163a004c28f8a5480272c8c590804d1655004600a8b1d0022003e009807900f6000411983290ac20dc420082f9001d00460088a54802b0a6401f8a548023018400f8b21142600e4008400f801e)) (q (ReplayFast.packedGroup 2 0x5f400180090732002c0e880010c0216cc15584890132025c15c830f01ea012c05b805f003627ea007cbbf003d002e0058b1c801b000c006800880170024007800906c2002c0128b51004a01a4511400f801a000a004c009004a00bc0088007002a003c5864015802200545884011844a00bc03d829a8013) (q (ReplayFast.packedGroup 1 0x13a403f800b000201d4005800300e2004a001c2c7142a00040348b2c80030014001800d0001000e0068b028003002c00181d1001e04fc09e801d0292) (ReplayFast.packedGroup 0 0x9b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19513 : (runProg 6 (evenMask 217) (s19513,get4 s19513 0) p19513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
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
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h29 h50 h51 h57 h67 h74 h82 h85 h89 h110 h114 h115 h119 h125 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u10 (R u2 (R u1 Z37 1) 2) 10)
  have u6 := (R u10 (R u2 (R u1 Z40 1) 2) 10)
  have u18 := (R u10 (R u2 (R u1 Z43 1) 2) 10)
  have u34 := (R u10 (R u2 (R u1 Z44 1) 2) 10)
  have u93 := (R u29 Z1466 29)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s19513 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z4911,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1426 32),(R Z6766 u4 4),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2332,Z3649⟩,⟨⟨(R u10 Z472 10),Z5253,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u96 Z1650 96),(R Z7296 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2672,Z3879⟩,⟨⟨Z743,(R Z5856 u127 127),Z743,Z743⟩,⟨Z1960,(R (R (R Z7490 u18 18) u82 82) u89 89),Z1960,Z1960⟩,Z2985,(R Z4250 u127 127)⟩,⟨⟨(R u119 Z1192 119),(R (R Z6368 u18 18) u82 82),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u10 Z2146 10),(R (R Z7666 u85 85) u125 125),(R u10 Z2146 10),(R u10 Z2146 10)⟩,Z3264,Z4494⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5036,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 Z1477 29),(R (R (R (R Z6805 u4 4) u18 18) u82 82) u125 125),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2401,Z3701⟩,⟨⟨Z544,(R Z5411 u127 127),Z544,Z544⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z7331 u125 125),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,(R u119 (R u113 Z2719 113) 119),Z4022⟩,⟨⟨Z775,(R (R (R Z5974 u4 4) u18 18) u82 82),Z775,Z775⟩,⟨(R u119 Z2015 119),(R (R (R Z7514 u18 18) u82 82) u89 89),(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3029,Z4314⟩,⟨⟨(R u96 Z1232 96),(R Z6464 u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2212,(R Z7734 u34 34),Z2212,Z2212⟩,Z3384,Z4582⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5071,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1556 96),(R Z6850 u4 4),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2457 48),Z3769⟩,⟨⟨(R Z613 u74 74),Z5582,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1845,(R Z7360 u34 34),Z1845,Z1845⟩,(R Z2781 u114 114),Z4090⟩,⟨⟨Z967,(R (R Z6116 u18 18) u82 82),Z967,Z967⟩,⟨(R u48 Z2044 48),(R (R Z7549 u18 18) u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3087,Z4386⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R Z6532 u89 89) u125 125),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,Z2237,Z3451,Z4650⟩⟩,⟨⟨⟨Z353,(R Z5156 u127 127),Z353,Z353⟩,⟨(R u32 Z1582 32),(R (R Z6977 u6 6) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 (R Z2487 u110 110) 112),Z3854⟩,⟨⟨(R Z668 u93 93),(R Z5704 u127 127),(R Z668 u93 93),(R Z668 u93 93)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7422 u125 125),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u119 Z2870 119),Z4170⟩,⟨⟨(R Z1041 u82 82),(R Z6302 u85 85),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2083,Z7598,Z2083,Z2083⟩,Z3163,Z4442⟩,⟨⟨Z1396,(R Z6652 u125 125),Z1396,Z1396⟩,(R u112 Z2269 112),Z3528,Z4714⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4916,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1440 96),(R Z6777 u4 4),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R (R Z2342 u110 110) u125 125),Z3658⟩,⟨⟨(R u10 Z478 10),Z5287,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u96 Z1654 96),(R (R (R Z7309 u18 18) u82 82) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2676 u114 114) u115 115),Z3883⟩,⟨⟨Z748,Z5864,Z748,Z748⟩,⟨(R Z1972 u110 110),(R (R (R Z7500 u18 18) u82 82) u125 125),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z2994 u114 114),Z4266⟩,⟨⟨Z1201,(R (R Z6384 u18 18) u82 82),Z1201,Z1201⟩,⟨Z2176,(R (R Z7689 u34 34) u89 89),Z2176,Z2176⟩,(R u48 (R u32 Z3284 32) 48),Z4506⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5057,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u29 Z1485 29),(R Z6816 u4 4),(R u29 Z1485 29),(R u29 Z1485 29)⟩,(R u48 Z2406 48),Z3721⟩,⟨⟨Z551,Z5429,Z551,Z551⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7340 u85 85),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2750,Z4050⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6012 u4 4),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u119 Z2019 119),(R (R (R Z7520 u18 18) u82 82) u89 89),(R u119 Z2019 119),(R u119 Z2019 119)⟩,(R (R Z3047 u115 115) u127 127),Z4334⟩,⟨⟨(R u96 Z1241 96),(R Z6484 u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2219,Z7769,Z2219,Z2219⟩,Z3394,Z4598⟩⟩,⟨⟨⟨Z310,Z5100,Z310,Z310⟩,⟨(R u96 Z1560 96),(R (R (R Z6918 u6 6) u18 18) u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2466 48),Z3794⟩,⟨⟨Z618,Z5610,Z618,Z618⟩,⟨Z1853,Z7375,Z1853,Z1853⟩,(R Z2786 u114 114),Z4102⟩,⟨⟨Z989,Z6148,Z989,Z989⟩,⟨(R u48 Z2050 48),(R (R (R Z7556 u18 18) u82 82) u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3094,Z4402⟩,⟨⟨(R (R Z1359 u74 74) u82 82),(R Z6548 u34 34),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,Z2241,Z3463,Z4662⟩⟩,⟨⟨⟨Z380,Z5173,Z380,Z380⟩,⟨(R (R Z1624 u93 93) u127 127),(R (R Z6999 u6 6) u34 34),(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,(R u113 Z2517 113),Z3860⟩,⟨⟨(R u10 Z690 10),Z5759,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1919,(R Z7442 u89 89),Z1919,Z1919⟩,(R u113 Z2927 113),Z4198⟩,⟨⟨(R Z1119 u6 6),Z6328,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7611 u125 125),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3182,Z4450⟩,⟨⟨(R Z1407 u89 89),Z6684,(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u112 Z2279 112),Z3560,Z4722⟩⟩⟩,⟨⟨⟨⟨Z186,Z4981,Z186,Z186⟩,⟨(R u96 Z1450 96),(R (R (R (R Z6794 u4 4) u18 18) u82 82) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2349 48),Z3668⟩,⟨⟨Z519,Z5304,Z519,Z519⟩,⟨(R u96 Z1658 96),(R (R Z7313 u18 18) u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u49 Z2686 49),Z3974⟩,⟨⟨Z763,(R Z5868 u127 127),Z763,Z763⟩,⟨Z1990,(R (R (R Z7504 u18 18) u82 82) u85 85),Z1990,Z1990⟩,Z2999,Z4286⟩,⟨⟨(R u32 Z1210 32),(R (R (R Z6397 u18 18) u82 82) u125 125),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z7702 u89 89),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3322,Z4556⟩⟩,⟨⟨⟨Z282,Z5061,Z282,Z282⟩,⟨(R u32 (R u29 Z1521 29) 32),(R (R Z6827 u4 4) u85 85),(R u32 (R u29 Z1521 29) 32),(R u32 (R u29 Z1521 29) 32)⟩,(R u48 Z2411 48),Z3759⟩,⟨⟨(R Z560 u67 67),Z5464,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1812 u115 115),(R Z7344 u89 89),(R Z1812 u115 115),(R Z1812 u115 115)⟩,(R Z2759 u50 50),Z4066⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6046 u6 6) u18 18) u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u119 Z2023 119),(R (R (R Z7524 u18 18) u34 34) u82 82),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3054,Z4352⟩,⟨⟨(R u96 Z1247 96),(R (R Z6494 u34 34) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2226,(R Z7796 u125 125),Z2226,Z2226⟩,Z3424,Z4614⟩⟩,⟨⟨⟨Z334,Z5120,Z334,Z334⟩,⟨(R u32 (R u29 Z1574 29) 32),(R (R Z6945 u6 6) u125 125),(R u32 (R u29 Z1574 29) 32),(R u32 (R u29 Z1574 29) 32)⟩,(R u112 Z2474 112),Z3828⟩,⟨⟨(R u29 Z634 29),(R Z5637 u127 127),(R u29 Z634 29),(R u29 Z634 29)⟩,⟨Z1860,(R (R Z7398 u18 18) u82 82),Z1860,Z1860⟩,(R (R u119 (R Z2835 u115 115) 119) u127 127),Z4134⟩,⟨⟨(R (R Z1015 u4 4) u18 18),(R Z6168 u125 125),(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R u112 Z2065 112),(R Z7579 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3101,Z4414⟩,⟨⟨Z1374,(R Z6561 u34 34),Z1374,Z1374⟩,(R u48 Z2248 48),Z3500,Z4676⟩⟩,⟨⟨⟨Z403,Z5185,Z403,Z403⟩,⟨(R u32 Z1642 32),(R (R (R Z7083 u18 18) u82 82) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z3864⟩,⟨⟨(R Z721 u110 110),(R Z5788 u127 127),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1924,(R (R Z7452 u34 34) u125 125),Z1924,Z1924⟩,Z2959,Z4222⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R (R Z6351 u18 18) u82 82),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2116,(R (R (R Z7633 u34 34) u85 85) u89 89),Z2116,Z2116⟩,(R Z3206 u125 125),Z4462⟩,⟨⟨Z1411,(R (R (R (R Z6717 u4 4) u6 6) u18 18) u82 82),Z1411,Z1411⟩,(R u112 Z2286 112),Z3615,Z4751⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4990 u127 127),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1457 96),(R (R (R Z6799 u4 4) u18 18) u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2360 48),Z3675⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z5309 u127 127),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7321 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2699 49),Z3998⟩,⟨⟨Z768,(R Z5872 u127 127),Z768,Z768⟩,⟨(R u119 Z2009 119),(R (R (R Z7510 u18 18) u82 82) u85 85),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3018,Z4298⟩,⟨⟨(R u32 Z1218 32),Z6440,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2204,(R Z7716 u89 89),Z2204,Z2204⟩,Z3335,Z4566⟩⟩,⟨⟨⟨Z293,Z5066,Z293,Z293⟩,⟨(R u32 Z1532 32),(R (R Z6837 u4 4) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2432 112),Z3763⟩,⟨⟨(R Z590 u4 4),Z5501,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1818,(R Z7351 u89 89),Z1818,Z1818⟩,Z2774,Z4082⟩,⟨⟨Z941,(R Z6084 u6 6),Z941,Z941⟩,⟨(R u48 Z2035 48),(R (R Z7537 u18 18) u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3080,Z4370⟩,⟨⟨Z1311,(R Z6516 u89 89),Z1311,Z1311⟩,⟨Z2231,(R Z7852 u125 125),Z2231,Z2231⟩,Z3434,Z4634⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5128,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1578 32),(R (R (R Z6957 u6 6) u18 18) u82 82),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2482 112),Z3832⟩,⟨⟨Z657,(R Z5679 u127 127),Z657,Z657⟩,⟨Z1870,(R (R Z7404 u18 18) u82 82),Z1870,Z1870⟩,(R Z2864 u55 55),Z4156⟩,⟨⟨(R Z1036 u82 82),Z6284,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u112 Z2073 112),(R Z7590 u34 34),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u29 Z3114 29),Z4430⟩,⟨⟨Z1378,(R Z6600 u125 125),Z1378,Z1378⟩,(R u48 Z2255 48),Z3515,(R Z4690 u127 127)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5203,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1646 96),(R (R Z7118 u34 34) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2647,Z3874⟩,⟨⟨Z737,(R Z5837 u127 127),Z737,Z737⟩,⟨Z1951,(R Z7460 u125 125),Z1951,Z1951⟩,Z2973,Z4236⟩,⟨⟨(R (R Z1146 u82 82) u85 85),(R (R (R Z6357 u18 18) u82 82) u89 89),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z2133,(R Z7652 u85 85),Z2133,Z2133⟩,(R Z3233 u55 55),Z4478⟩,⟨⟨(R u32 Z1418 32),(R Z6735 u4 4),(R u32 Z1418 32),(R u32 Z1418 32)⟩,Z2312,Z3619,Z4899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4912,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1430 32),(R (R Z6767 u4 4) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2334,Z3651⟩,⟨⟨(R u10 (R u2 Z473 2) 10),(R Z5257 u127 127),(R u10 (R u2 Z473 2) 10),(R u10 (R u2 Z473 2) 10)⟩,⟨(R u96 Z1651 96),Z7305,(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2673,Z3880⟩,⟨⟨Z745,Z5858,Z745,Z745⟩,⟨Z1962,(R (R (R Z7491 u18 18) u34 34) u82 82),Z1962,Z1962⟩,Z2988,Z4254⟩,⟨⟨(R u119 Z1193 119),(R (R Z6372 u18 18) u82 82),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2164,(R Z7670 u85 85),Z2164,Z2164⟩,(R u48 (R u32 Z3274 32) 48),Z4496⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5041 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1480 29),(R (R Z6807 u4 4) u89 89),(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u48 Z2402 48),Z3703⟩,⟨⟨Z545,Z5413,Z545,Z545⟩,⟨(R (R Z1763 u66 66) u114 114),(R (R Z7332 u85 85) u89 89),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,Z2734,Z4026⟩,⟨⟨Z777,(R (R Z5987 u4 4) u89 89),Z777,Z777⟩,⟨Z2016,(R (R (R Z7515 u18 18) u82 82) u89 89),Z2016,Z2016⟩,Z3035,Z4318⟩,⟨⟨(R u96 Z1235 96),(R Z6468 u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2214,(R Z7741 u34 34),Z2214,Z2214⟩,Z3385,(R Z4586 u127 127)⟩⟩,⟨⟨⟨Z300,(R Z5072 u127 127),Z300,Z300⟩,⟨(R u96 Z1557 96),(R (R Z6855 u4 4) u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2458 48),Z3771⟩,⟨⟨(R Z614 u74 74),(R Z5583 u127 127),(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1846,Z7368,Z1846,Z1846⟩,(R Z2782 u114 114),Z4094⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z6124 u85 85),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u48 Z2045 48),(R (R Z7550 u18 18) u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3088,Z4390⟩,⟨⟨(R (R Z1356 u74 74) u89 89),(R Z6536 u34 34),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,Z2238,Z3452,Z4654⟩⟩,⟨⟨⟨(R (R Z374 u4 4) u6 6),Z5160,(R (R Z374 u4 4) u6 6),(R (R Z374 u4 4) u6 6)⟩,⟨(R u96 Z1603 96),(R (R Z6987 u6 6) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3855⟩,⟨⟨(R Z669 u93 93),(R Z5706 u127 127),(R Z669 u93 93),(R Z669 u93 93)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7424 u34 34) u85 85),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u119 Z2872 119),Z4172⟩,⟨⟨(R u29 Z1044 29),(R Z6304 u85 85),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2084,Z7603,Z2084,Z2084⟩,Z3175,Z4444⟩,⟨⟨Z1404,Z6656,Z1404,Z1404⟩,(R u112 Z2273 112),Z3531,Z4716⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4920 u127 127),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R (R Z6778 u4 4) u125 125),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R Z2343 u110 110),Z3660⟩,⟨⟨(R u10 (R u2 Z479 2) 10),Z5293,(R u10 (R u2 Z479 2) 10),(R u10 (R u2 Z479 2) 10)⟩,⟨(R u96 Z1655 96),(R (R (R Z7310 u18 18) u34 34) u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R (R Z2677 u114 114) u115 115),Z3884⟩,⟨⟨Z749,(R Z5865 u127 127),Z749,Z749⟩,⟨(R Z1974 u110 110),(R (R (R (R Z7501 u18 18) u82 82) u85 85) u89 89),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R Z2996 u114 114),Z4274⟩,⟨⟨(R u32 Z1203 32),(R (R Z6392 u18 18) u82 82),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2183 u110 110),(R (R Z7690 u34 34) u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u112 (R u96 Z3306 96) 112),(R Z4510 u127 127)⟩⟩,⟨⟨⟨Z276,Z5058,Z276,Z276⟩,⟨(R u29 Z1486 29),(R (R Z6817 u4 4) u125 125),(R u29 Z1486 29),(R u29 Z1486 29)⟩,(R u48 Z2407 48),Z3722⟩,⟨⟨Z554,Z5436,Z554,Z554⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z7341 u85 85),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,Z2754,Z4054⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6020 u4 4),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u119 Z2020 119),(R (R (R (R Z7521 u18 18) u82 82) u89 89) u125 125),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z3049 u115 115),Z4338⟩,⟨⟨(R u96 Z1242 96),(R Z6488 u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2223,(R Z7775 u125 125),Z2223,Z2223⟩,Z3395,Z4602⟩⟩,⟨⟨⟨Z320,Z5110,Z320,Z320⟩,⟨(R u96 Z1561 96),(R (R Z6934 u6 6) u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2468 48),Z3810⟩,⟨⟨(R u29 Z621 29),Z5618,(R u29 Z621 29),(R u29 Z621 29)⟩,⟨Z1854,Z7381,Z1854,Z1854⟩,(R u119 Z2823 119),Z4110⟩,⟨⟨Z996,Z6152,Z996,Z996⟩,⟨(R u112 Z2058 112),(R (R (R Z7560 u18 18) u82 82) u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3098,Z4404⟩,⟨⟨Z1360,(R Z6552 u34 34),Z1360,Z1360⟩,Z2242,Z3464,Z4666⟩⟩,⟨⟨⟨Z383,(R Z5177 u127 127),Z383,Z383⟩,⟨(R u32 Z1628 32),(R (R (R Z7000 u6 6) u34 34) u125 125),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u113 Z2518 113),Z3861⟩,⟨⟨(R Z695 u6 6),Z5781,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1920,(R (R Z7443 u89 89) u125 125),Z1920,Z1920⟩,(R u113 Z2933 113),Z4202⟩,⟨⟨(R (R Z1121 u6 6) u18 18),Z6344,(R (R Z1121 u6 6) u18 18),(R (R Z1121 u6 6) u18 18)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7616,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3184,Z4452⟩,⟨⟨(R Z1408 u89 89),(R Z6686 u125 125),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u112 Z2280 112),Z3572,(R Z4726 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4982,Z187,Z187⟩,⟨(R u96 Z1451 96),(R (R (R (R Z6795 u4 4) u18 18) u82 82) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2350 48),Z3670⟩,⟨⟨Z522,Z5305,Z522,Z522⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7318 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2687 49),Z3986⟩,⟨⟨Z764,Z5869,Z764,Z764⟩,⟨(R Z2002 u55 55),(R (R (R Z7505 u18 18) u82 82) u85 85),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3005,Z4290⟩,⟨⟨(R u32 Z1212 32),(R (R (R Z6398 u18 18) u82 82) u125 125),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7703 u89 89),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3328,Z4558⟩⟩,⟨⟨⟨Z287,Z5063,Z287,Z287⟩,⟨(R u32 (R u29 Z1522 29) 32),(R (R (R Z6829 u4 4) u34 34) u89 89),(R u32 (R u29 Z1522 29) 32),(R u32 (R u29 Z1522 29) 32)⟩,(R u112 Z2428 112),Z3760⟩,⟨⟨(R Z562 u67 67),(R Z5480 u127 127),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z7345 u89 89),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,Z2762,Z4070⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6048 u6 6) u18 18) u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2025,(R (R (R Z7528 u18 18) u34 34) u82 82),Z2025,Z2025⟩,Z3075,Z4354⟩,⟨⟨(R u29 Z1255 29),(R Z6504 u89 89),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2227,(R Z7811 u125 125),Z2227,Z2227⟩,Z3428,(R Z4618 u127 127)⟩⟩,⟨⟨⟨Z335,Z5121,Z335,Z335⟩,⟨(R u32 (R u29 Z1575 29) 32),(R (R (R (R Z6947 u6 6) u18 18) u82 82) u85 85),(R u32 (R u29 Z1575 29) 32),(R u32 (R u29 Z1575 29) 32)⟩,(R u112 Z2475 112),Z3829⟩,⟨⟨Z645,(R Z5649 u127 127),Z645,Z645⟩,⟨Z1865,(R (R (R Z7399 u18 18) u82 82) u85 85),Z1865,Z1865⟩,(R u119 (R Z2836 u115 115) 119),Z4138⟩,⟨⟨Z1025,(R (R Z6240 u18 18) u82 82),Z1025,Z1025⟩,⟨(R u112 Z2067 112),(R Z7585 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3103,(R Z4418 u127 127)⟩,⟨⟨Z1375,(R Z6564 u34 34),Z1375,Z1375⟩,(R u48 Z2249 48),Z3505,Z4678⟩⟩,⟨⟨⟨Z404,(R Z5186 u127 127),Z404,Z404⟩,⟨(R u96 Z1643 96),(R (R (R Z7084 u18 18) u82 82) u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2628,Z3866⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z5813 u127 127),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R Z1945 u34 34),Z7453,(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2962,Z4226⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z6352 u18 18) u82 82),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2119,(R (R Z7645 u34 34) u85 85),Z2119,Z2119⟩,(R (R Z3207 u110 110) u125 125),(R Z4466 u127 127)⟩,⟨⟨(R Z1412 u89 89),(R (R (R Z6721 u4 4) u6 6) u34 34),(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u112 Z2287 112),Z3616,Z4763⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z5001 u127 127),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1458 96),(R (R (R Z6800 u4 4) u18 18) u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2362 48),Z3677⟩,⟨⟨Z539,(R Z5312 u127 127),Z539,Z539⟩,⟨Z1749,Z7323,Z1749,Z1749⟩,(R u49 Z2700 49),Z4002⟩,⟨⟨Z769,(R Z5879 u6 6),Z769,Z769⟩,⟨Z2010,(R (R (R (R Z7511 u18 18) u82 82) u85 85) u125 125),Z2010,Z2010⟩,(R (R Z3021 u51 51) u57 57),Z4302⟩,⟨⟨(R u32 Z1219 32),(R (R Z6452 u85 85) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2205,(R Z7730 u89 89),Z2205,Z2205⟩,Z3337,Z4570⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5068,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1533 32),(R (R (R Z6838 u4 4) u89 89) u125 125),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2434 112),Z3764⟩,⟨⟨Z600,(R Z5505 u127 127),Z600,Z600⟩,⟨(R (R Z1840 u4 4) u34 34),(R (R Z7352 u89 89) u125 125),(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,Z2775,Z4084⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6092 u6 6),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2038 48),(R (R (R Z7538 u18 18) u82 82) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3081,Z4374⟩,⟨⟨Z1314,(R Z6524 u89 89),Z1314,Z1314⟩,Z2232,Z3436,Z4638⟩⟩,⟨⟨⟨(R Z348 u67 67),Z5131,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1579 32),(R (R (R (R Z6958 u6 6) u18 18) u82 82) u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2483 112),Z3842⟩,⟨⟨(R Z665 u93 93),(R Z5692 u127 127),(R Z665 u93 93),(R Z665 u93 93)⟩,⟨Z1871,(R (R (R Z7410 u18 18) u82 82) u125 125),Z1871,Z1871⟩,(R Z2865 u55 55),Z4162⟩,⟨⟨(R Z1037 u82 82),Z6288,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u112 Z2074 112),(R Z7594 u34 34),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u29 Z3115 29),Z4432⟩,⟨⟨Z1380,(R Z6628 u125 125),Z1380,Z1380⟩,(R u48 Z2259 48),Z3521,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z5217,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1647 96),(R Z7125 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2648,Z3875⟩,⟨⟨Z739,(R Z5849 u127 127),Z739,Z739⟩,⟨Z1954,Z7472,Z1954,Z1954⟩,Z2978,Z4238⟩,⟨⟨(R Z1147 u82 82),(R (R (R Z6360 u18 18) u82 82) u89 89),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2134,(R (R Z7659 u85 85) u125 125),Z2134,Z2134⟩,Z3234,Z4482⟩,⟨⟨(R u32 Z1419 32),(R (R Z6738 u4 4) u34 34),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2313,Z3620,(R Z4900 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4914,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1431 32),(R (R Z6769 u4 4) u34 34),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2336,Z3654⟩,⟨⟨(R u10 (R u2 Z474 2) 10),Z5272,(R u10 (R u2 Z474 2) 10),(R u10 (R u2 Z474 2) 10)⟩,⟨(R u96 Z1652 96),(R (R Z7307 u18 18) u82 82),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2674,Z3881⟩,⟨⟨Z746,(R Z5859 u127 127),Z746,Z746⟩,⟨Z1969,(R (R Z7493 u18 18) u82 82),Z1969,Z1969⟩,Z2991,Z4258⟩,⟨⟨(R u119 Z1194 119),(R (R Z6376 u18 18) u82 82),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z2165,(R (R Z7681 u85 85) u125 125),Z2165,Z2165⟩,(R u48 (R u32 Z3280 32) 48),Z4498⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5053 u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u29 Z1483 29),(R Z6809 u4 4),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u48 Z2404 48),Z3704⟩,⟨⟨Z548,(R Z5417 u127 127),Z548,Z548⟩,⟨Z1765,(R Z7334 u85 85),Z1765,Z1765⟩,Z2748,Z4034⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6004 u4 4),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u119 Z2017 119),(R (R (R Z7516 u18 18) u82 82) u89 89),(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3041,Z4322⟩,⟨⟨(R u96 Z1236 96),(R Z6472 u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2217,(R (R Z7747 u34 34) u125 125),Z2217,Z2217⟩,Z3392,Z4590⟩⟩,⟨⟨⟨Z308,Z5083,Z308,Z308⟩,⟨(R u96 Z1558 96),(R (R Z6873 u4 4) u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2461 48),Z3773⟩,⟨⟨Z616,Z5591,Z616,Z616⟩,⟨Z1847,(R Z7369 u125 125),Z1847,Z1847⟩,(R Z2783 u114 114),Z4096⟩,⟨⟨(R (R Z986 u67 67) u115 115),(R Z6130 u34 34),(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u48 Z2047 48),(R (R (R Z7551 u18 18) u82 82) u125 125),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3092,Z4394⟩,⟨⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R Z6540 u34 34),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,Z2239,Z3460,Z4656⟩⟩,⟨⟨⟨(R Z378 u4 4),Z5167,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1604 96),(R (R Z6994 u6 6) u34 34),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2515 113),Z3858⟩,⟨⟨(R Z670 u93 93),(R Z5707 u127 127),(R Z670 u93 93),(R Z670 u93 93)⟩,⟨Z1899,(R (R Z7434 u34 34) u89 89),Z1899,Z1899⟩,Z2892,Z4190⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6306 u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7604 u125 125),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3180,Z4446⟩,⟨⟨Z1405,Z6664,Z1405,Z1405⟩,(R u112 Z2274 112),Z3555,(R Z4718 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z184,Z4932,Z184,Z184⟩,⟨(R u96 Z1445 96),(R (R (R Z6779 u4 4) u18 18) u82 82),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2344 u110 110) u125 125),Z3663⟩,⟨⟨Z512,Z5298,Z512,Z512⟩,⟨(R u96 Z1656 96),(R (R Z7311 u18 18) u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2678 u114 114) u115 115),Z3885⟩,⟨⟨Z761,Z5866,Z761,Z761⟩,⟨(R Z1976 u110 110),(R (R (R (R Z7502 u18 18) u34 34) u82 82) u85 85),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z2997 u114 114),Z4278⟩,⟨⟨(R u32 Z1206 32),(R (R Z6393 u18 18) u82 82),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z7695 u34 34) u89 89),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,(R u112 (R u96 Z3309 96) 112),(R Z4512 u127 127)⟩⟩,⟨⟨⟨Z277,Z5059,Z277,Z277⟩,⟨Z1519,(R (R (R Z6818 u4 4) u85 85) u89 89),Z1519,Z1519⟩,(R u48 Z2408 48),Z3756⟩,⟨⟨Z557,Z5450,Z557,Z557⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z7342 u85 85) u125 125),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R Z2755 u50 50),Z4058⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6026 u4 4) u125 125),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2021,(R (R (R Z7522 u18 18) u34 34) u82 82),Z2021,Z2021⟩,(R (R Z3050 u115 115) u127 127),Z4342⟩,⟨⟨(R u96 Z1244 96),(R (R Z6490 u85 85) u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2224,Z7780,Z2224,Z2224⟩,Z3397,Z4604⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5117,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1572,(R (R Z6935 u6 6) u89 89),Z1572,Z1572⟩,(R u48 Z2471 48),Z3823⟩,⟨⟨Z622,Z5632,Z622,Z622⟩,⟨Z1857,(R Z7391 u125 125),Z1857,Z1857⟩,(R u119 Z2829 119),Z4114⟩,⟨⟨(R (R Z1010 u4 4) u18 18),Z6160,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R u112 Z2061 112),(R (R (R Z7565 u18 18) u82 82) u125 125),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3099,Z4406⟩,⟨⟨Z1369,(R Z6557 u34 34),Z1369,Z1369⟩,(R u48 Z2243 48),Z3465,(R Z4670 u127 127)⟩⟩,⟨⟨⟨Z386,Z5183,Z386,Z386⟩,⟨(R u32 Z1633 32),(R (R Z7030 u6 6) u125 125),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u113 Z2519 113),Z3862⟩,⟨⟨Z705,(R Z5782 u127 127),Z705,Z705⟩,⟨Z1922,(R Z7445 u34 34),Z1922,Z1922⟩,Z2946,Z4206⟩,⟨⟨Z1137,(R Z6346 u125 125),Z1137,Z1137⟩,⟨Z2110,(R Z7617 u125 125),Z2110,Z2110⟩,Z3202,Z4454⟩,⟨⟨(R Z1409 u89 89),(R Z6688 u125 125),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2281 112),Z3575,(R Z4730 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4984,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1452 96),(R (R (R (R Z6796 u4 4) u18 18) u34 34) u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2351 48),Z3672⟩,⟨⟨Z531,(R Z5306 u127 127),Z531,Z531⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z7319 u18 18) u82 82) u125 125),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2688 49),Z3990⟩,⟨⟨Z765,(R Z5870 u127 127),Z765,Z765⟩,⟨(R u119 Z2006 119),(R (R (R Z7507 u18 18) u82 82) u85 85),(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3006,Z4294⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z6400 u18 18) u82 82) u125 125),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,(R Z7710 u89 89),Z2189,Z2189⟩,Z3331,Z4562⟩⟩,⟨⟨⟨Z288,Z5064,Z288,Z288⟩,⟨(R u32 (R u29 Z1523 29) 32),(R (R Z6830 u4 4) u89 89),(R u32 (R u29 Z1523 29) 32),(R u32 (R u29 Z1523 29) 32)⟩,(R u112 Z2429 112),Z3761⟩,⟨⟨(R Z564 u67 67),Z5492,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z7346 u89 89),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,Z2763,Z4072⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6062 u6 6) u34 34),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2030,(R (R (R (R Z7530 u18 18) u34 34) u82 82) u125 125),Z2030,Z2030⟩,Z3077,Z4362⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6508 u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2229,(R Z7817 u125 125),Z2229,Z2229⟩,Z3432,Z4626⟩⟩,⟨⟨⟨Z336,Z5122,Z336,Z336⟩,⟨(R u32 (R u29 Z1576 29) 32),(R (R (R (R Z6948 u6 6) u18 18) u82 82) u89 89),(R u32 (R u29 Z1576 29) 32),(R u32 (R u29 Z1576 29) 32)⟩,(R u112 Z2476 112),Z3830⟩,⟨⟨Z648,(R Z5652 u127 127),Z648,Z648⟩,⟨Z1866,(R (R (R Z7400 u18 18) u82 82) u89 89),Z1866,Z1866⟩,(R (R u119 (R Z2838 u115 115) 119) u127 127),Z4142⟩,⟨⟨Z1034,(R Z6248 u85 85),Z1034,Z1034⟩,⟨(R u112 Z2070 112),(R Z7586 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3104,Z4422⟩,⟨⟨Z1376,(R (R Z6568 u34 34) u125 125),Z1376,Z1376⟩,(R u48 Z2253 48),Z3506,Z4682⟩⟩,⟨⟨⟨Z405,(R Z5189 u127 127),Z405,Z405⟩,⟨(R u96 Z1644 96),(R (R Z7093 u18 18) u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2645,Z3868⟩,⟨⟨Z724,Z5814,Z724,Z724⟩,⟨(R (R Z1946 u6 6) u34 34),Z7454,(R (R Z1946 u6 6) u34 34),(R (R Z1946 u6 6) u34 34)⟩,Z2965,Z4228⟩,⟨⟨(R (R Z1144 u82 82) u85 85),(R (R (R Z6353 u18 18) u82 82) u85 85),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z2130,(R (R Z7649 u34 34) u85 85),Z2130,Z2130⟩,(R (R Z3208 u110 110) u125 125),Z4474⟩,⟨⟨Z1413,(R (R Z6726 u4 4) u6 6),Z1413,Z1413⟩,Z2292,Z3617,Z4779⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5014,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u29 Z1475 29),(R (R (R Z6801 u4 4) u18 18) u82 82),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u48 Z2363 48),Z3684⟩,⟨⟨Z541,(R Z5362 u127 127),Z541,Z541⟩,⟨(R Z1759 u114 114),Z7325,(R Z1759 u114 114),(R Z1759 u114 114)⟩,(R u119 (R u113 Z2708 113) 119),Z4010⟩,⟨⟨Z773,Z5930,Z773,Z773⟩,⟨(R u119 Z2013 119),(R (R (R (R Z7512 u18 18) u34 34) u82 82) u89 89),(R u119 Z2013 119),(R u119 Z2013 119)⟩,(R (R Z3023 u51 51) u57 57),Z4306⟩,⟨⟨(R u32 Z1221 32),(R (R Z6456 u34 34) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2208,(R (R Z7732 u89 89) u125 125),Z2208,Z2208⟩,Z3339,Z4574⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5069,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1534 32),(R (R Z6842 u4 4) u34 34),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2436 112),Z3765⟩,⟨⟨Z601,(R Z5508 u127 127),Z601,Z601⟩,⟨(R Z1843 u4 4),(R Z7355 u34 34),(R Z1843 u4 4),(R Z1843 u4 4)⟩,Z2776,Z4086⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6096 u6 6),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2039 48),(R (R Z7539 u18 18) u82 82),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3082,Z4382⟩,⟨⟨(R u10 Z1317 10),(R Z6528 u89 89),(R u10 Z1317 10),(R u10 Z1317 10)⟩,Z2233,Z3437,Z4642⟩⟩,⟨⟨⟨(R Z349 u67 67),Z5133,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1580 32),(R (R Z6961 u6 6) u34 34),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2484 112),Z3847⟩,⟨⟨Z666,(R Z5697 u127 127),Z666,Z666⟩,⟨Z1873,Z7415,Z1873,Z1873⟩,Z2866,Z4164⟩,⟨⟨(R Z1038 u82 82),(R (R Z6294 u18 18) u82 82),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u112 Z2076 112),(R Z7595 u34 34),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u29 Z3120 29),Z4434⟩,⟨⟨Z1383,Z6636,Z1383,Z1383⟩,(R u48 Z2260 48),Z3524,(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u89 89),Z5230,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1648 96),(R Z7172 u125 125),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2652 u50 50) u51 51),Z3877⟩,⟨⟨Z741,(R Z5852 u127 127),Z741,Z741⟩,⟨Z1956,(R Z7488 u125 125),Z1956,Z1956⟩,Z2979,Z4242⟩,⟨⟨Z1148,(R (R (R Z6362 u18 18) u34 34) u82 82),Z1148,Z1148⟩,⟨Z2135,(R Z7662 u85 85),Z2135,Z2135⟩,(R Z3235 u55 55),Z4486⟩,⟨⟨(R u32 Z1424 32),(R Z6764 u4 4),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2314,Z3644,(R Z4903 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4915,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1432 32),(R Z6770 u4 4),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2339,Z3656⟩,⟨⟨(R u10 Z475 10),Z5280,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u96 Z1653 96),(R (R (R Z7308 u18 18) u82 82) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2675 u114 114) u115 115),Z3882⟩,⟨⟨Z747,(R Z5862 u127 127),Z747,Z747⟩,⟨(R Z1971 u110 110),(R (R Z7499 u18 18) u82 82),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z2993 u114 114),Z4262⟩,⟨⟨(R Z1195 u85 85),(R (R Z6380 u18 18) u82 82),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2170,(R Z7685 u85 85),Z2170,Z2170⟩,(R u48 (R u32 Z3283 32) 48),Z4502⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5056 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1484 29),(R Z6812 u4 4),(R u29 Z1484 29),(R u29 Z1484 29)⟩,(R u48 Z2405 48),Z3719⟩,⟨⟨Z550,Z5427,Z550,Z550⟩,⟨Z1770,(R Z7338 u85 85),Z1770,Z1770⟩,Z2749,(R Z4046 u127 127)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6008 u4 4),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2018,(R (R (R Z7519 u18 18) u82 82) u89 89),Z2018,Z2018⟩,(R (R Z3046 u115 115) u127 127),Z4332⟩,⟨⟨(R u96 Z1238 96),(R Z6476 u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2218,(R (R Z7753 u34 34) u125 125),Z2218,Z2218⟩,Z3393,Z4594⟩⟩,⟨⟨⟨Z309,Z5097,Z309,Z309⟩,⟨(R u96 Z1559 96),(R (R Z6883 u4 4) u125 125),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2462 48),Z3774⟩,⟨⟨(R Z617 u74 74),(R Z5597 u127 127),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1848,Z7370,Z1848,Z1848⟩,(R Z2785 u114 114),Z4098⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z6132 u34 34),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u48 Z2048 48),(R (R Z7555 u18 18) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3093,Z4398⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6541 u34 34),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,Z2240,Z3462,Z4658⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),Z5172,(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,⟨(R u96 Z1606 96),(R (R Z6996 u6 6) u34 34),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u113 Z2516 113),Z3859⟩,⟨⟨(R u10 Z678 10),Z5757,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1918,(R Z7437 u89 89),Z1918,Z1918⟩,(R u113 Z2921 113),Z4194⟩,⟨⟨Z1095,(R Z6308 u89 89),Z1095,Z1095⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7605,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3181,Z4448⟩,⟨⟨Z1406,Z6680,Z1406,Z1406⟩,(R u112 Z2275 112),Z3559,(R Z4720 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z185,Z4962,Z185,Z185⟩,⟨(R u96 Z1446 96),(R (R (R Z6793 u4 4) u18 18) u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2345 u110 110) u125 125),Z3665⟩,⟨⟨Z518,Z5303,Z518,Z518⟩,⟨(R u96 Z1657 96),(R (R Z7312 u18 18) u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2681,Z3886⟩,⟨⟨Z762,(R Z5867 u127 127),Z762,Z762⟩,⟨Z1977,(R (R (R Z7503 u18 18) u82 82) u85 85),Z1977,Z1977⟩,(R Z2998 u114 114),Z4282⟩,⟨⟨(R u32 Z1209 32),(R (R Z6396 u18 18) u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R (R Z7696 u34 34) u89 89) u125 125),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,(R u112 (R u96 Z3310 96) 112),Z4554⟩⟩,⟨⟨⟨Z281,Z5060,Z281,Z281⟩,⟨(R u32 (R u29 Z1520 29) 32),(R (R Z6823 u4 4) u85 85),(R u32 (R u29 Z1520 29) 32),(R u32 (R u29 Z1520 29) 32)⟩,(R u48 Z2409 48),Z3758⟩,⟨⟨(R Z559 u67 67),(R Z5453 u127 127),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1796,(R (R Z7343 u34 34) u89 89),Z1796,Z1796⟩,(R Z2756 u50 50),Z4062⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6032 u6 6),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u119 Z2022 119),(R (R (R Z7523 u18 18) u34 34) u82 82),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R (R Z3051 u115 115) u127 127),Z4346⟩,⟨⟨(R u96 Z1245 96),(R (R Z6492 u85 85) u125 125),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2225,(R Z7781 u125 125),Z2225,Z2225⟩,Z3399,Z4606⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5118,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 (R u29 Z1573 29) 32),(R (R Z6936 u6 6) u34 34),(R u32 (R u29 Z1573 29) 32),(R u32 (R u29 Z1573 29) 32)⟩,(R u112 Z2473 112),Z3827⟩,⟨⟨(R u29 Z628 29),Z5636,(R u29 Z628 29),(R u29 Z628 29)⟩,⟨Z1859,(R Z7397 u125 125),Z1859,Z1859⟩,(R (R u119 (R Z2834 u115 115) 119) u127 127),(R Z4118 u127 127)⟩,⟨⟨(R Z1014 u4 4),Z6164,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u112 Z2064 112),(R (R (R Z7566 u18 18) u82 82) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3100,Z4410⟩,⟨⟨Z1372,(R Z6560 u34 34),Z1372,Z1372⟩,(R u48 Z2247 48),Z3467,Z4674⟩⟩,⟨⟨⟨Z401,Z5184,Z401,Z401⟩,⟨(R u32 Z1636 32),Z7080,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2520 113),Z3863⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z5784,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1923,(R Z7446 u34 34),Z1923,Z1923⟩,Z2958,Z4214⟩,⟨⟨Z1141,(R Z6348 u125 125),Z1141,Z1141⟩,⟨Z2113,(R Z7632 u125 125),Z2113,Z2113⟩,(R (R Z3205 u110 110) u125 125),Z4458⟩,⟨⟨(R Z1410 u89 89),(R Z6712 u125 125),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u112 Z2285 112),Z3614,(R Z4732 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4985,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1456 96),(R (R (R Z6798 u4 4) u18 18) u82 82),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2359 48),Z3674⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5308,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7320 u85 85),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2698 49),Z3994⟩,⟨⟨Z766,(R Z5871 u127 127),Z766,Z766⟩,⟨Z2007,(R (R (R Z7509 u18 18) u82 82) u85 85),Z2007,Z2007⟩,Z3009,Z4296⟩,⟨⟨(R u32 Z1216 32),Z6432,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2203,(R (R Z7711 u89 89) u125 125),Z2203,Z2203⟩,Z3333,Z4564⟩⟩,⟨⟨⟨Z289,Z5065,Z289,Z289⟩,⟨(R u32 Z1530 32),(R (R Z6833 u4 4) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2431 112),Z3762⟩,⟨⟨Z565,Z5495,Z565,Z565⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z7348 u89 89),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,Z2769,Z4074⟩,⟨⟨Z936,(R (R Z6064 u6 6) u34 34),Z936,Z936⟩,⟨(R u48 Z2032 48),(R (R Z7536 u18 18) u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3078,(R Z4366 u127 127)⟩,⟨⟨Z1307,(R Z6512 u89 89),Z1307,Z1307⟩,⟨Z2230,(R Z7832 u125 125),Z2230,Z2230⟩,Z3433,Z4630⟩⟩,⟨⟨⟨Z346,(R Z5126 u127 127),Z346,Z346⟩,⟨(R u32 Z1577 32),(R (R (R (R Z6949 u6 6) u18 18) u34 34) u82 82),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2481 112),Z3831⟩,⟨⟨Z651,(R Z5671 u127 127),Z651,Z651⟩,⟨Z1869,(R (R Z7403 u18 18) u82 82),Z1869,Z1869⟩,(R (R u119 (R Z2839 u115 115) 119) u127 127),Z4154⟩,⟨⟨Z1035,Z6268,Z1035,Z1035⟩,⟨(R u112 Z2071 112),(R Z7589 u34 34),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u29 Z3109 29),Z4424⟩,⟨⟨Z1377,Z6580,Z1377,Z1377⟩,(R u48 Z2254 48),Z3510,Z4686⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z5192 u127 127),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1645 96),(R (R (R Z7094 u18 18) u82 82) u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2646,Z3873⟩,⟨⟨Z735,(R Z5816 u127 127),Z735,Z735⟩,⟨(R (R Z1950 u6 6) u34 34),Z7459,(R (R Z1950 u6 6) u34 34),(R (R Z1950 u6 6) u34 34)⟩,(R (R Z2967 u50 50) u57 57),Z4230⟩,⟨⟨(R Z1145 u85 85),(R (R (R Z6356 u18 18) u82 82) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2131,(R (R (R Z7651 u34 34) u85 85) u125 125),Z2131,Z2131⟩,Z3223,Z4476⟩,⟨⟨(R u32 Z1414 32),(R (R (R Z6734 u4 4) u18 18) u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2295,Z3618,(R Z4848 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z221 65),Z5022,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1476 29),(R (R (R Z6803 u4 4) u18 18) u82 82),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u48 Z2364 48),Z3699⟩,⟨⟨Z542,Z5410,Z542,Z542⟩,⟨(R (R Z1761 u66 66) u114 114),Z7330,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,(R u113 Z2713 113),Z4014⟩,⟨⟨Z774,(R Z5951 u125 125),Z774,Z774⟩,⟨Z2014,(R (R (R Z7513 u18 18) u82 82) u89 89),Z2014,Z2014⟩,Z3028,(R Z4310 u127 127)⟩,⟨⟨(R u96 Z1229 96),(R Z6460 u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2209,(R Z7733 u34 34),Z2209,Z2209⟩,Z3341,Z4578⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5070,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1535 32),(R (R Z6843 u4 4) u34 34),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2456 48),Z3767⟩,⟨⟨(R Z612 u74 74),Z5557,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1844 u4 4) u34 34),(R Z7359 u34 34),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,Z2780,Z4088⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6115 u18 18) u82 82),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2041 48),(R (R (R Z7545 u18 18) u82 82) u125 125),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3086,Z4384⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R Z6530 u89 89) u125 125),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,Z2234,Z3439,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R Z352 u67 67),(R Z5137 u127 127),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1581 32),(R (R (R Z6972 u6 6) u34 34) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2485 112),Z3852⟩,⟨⟨(R Z667 u93 93),Z5703,(R Z667 u93 93),(R Z667 u93 93)⟩,⟨(R (R Z1894 u5 5) u33 33),Z7416,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u119 Z2867 119),Z4166⟩,⟨⟨(R Z1039 u82 82),(R (R Z6296 u18 18) u82 82),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2079,(R (R Z7596 u34 34) u125 125),Z2079,Z2079⟩,(R u29 Z3121 29),Z4438⟩,⟨⟨Z1385,Z6648,Z1385,Z1385⟩,(R u48 Z2261 48),Z3525,Z4710⟩⟩,⟨⟨⟨(R u10 Z471 10),Z5242,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u96 Z1649 96),(R (R Z7293 u18 18) u82 82),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2671,Z3878⟩,⟨⟨Z742,Z5855,Z742,Z742⟩,⟨Z1957,(R (R (R Z7489 u18 18) u82 82) u85 85),Z1957,Z1957⟩,Z2984,Z4246⟩,⟨⟨Z1160,(R (R (R Z6364 u18 18) u34 34) u82 82),Z1160,Z1160⟩,⟨Z2136,(R Z7665 u85 85),Z2136,Z2136⟩,(R Z3236 u55 55),Z4490⟩,⟨⟨(R u32 Z1425 32),(R (R (R Z6765 u4 4) u18 18) u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2315,Z3645,Z4904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19513 ok19513)
