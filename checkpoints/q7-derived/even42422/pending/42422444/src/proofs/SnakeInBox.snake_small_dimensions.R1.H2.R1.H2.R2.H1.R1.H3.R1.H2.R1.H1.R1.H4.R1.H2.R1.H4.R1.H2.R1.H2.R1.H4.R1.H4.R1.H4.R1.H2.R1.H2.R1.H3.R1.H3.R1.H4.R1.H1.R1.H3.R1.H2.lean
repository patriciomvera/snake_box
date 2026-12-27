import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s10657 : Store4 := (node (node (node (node (node (lf 1122313) (lf 8120901717) (lf 9298276025712291807322) (lf 1122313)) (node (lf 1279072875734892573) (lf 1974481) (lf 9127100424) (lf 1279072875734892573)) (node (lf 7583703081) (lf 3473693) (lf 13288407110) (lf 7583703081)) (node (lf 179226167279687) (lf 3187075) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 1663119) (lf 1126021967399051466) (lf 1157533965281181708) (lf 1663119)) (node (lf 29140078370853) (lf 136356019486902) (lf 137448349712396) (lf 29140078370853)) (node (lf 3825639465) (lf 3326251) (lf 3825639465) (lf 3825639465)) (node (lf 972891882211819656) (lf 9371765736944066543656) (lf 972891882211819656) (lf 972891882211819656))) (node (node (lf 9346855575561) (lf 14967038111) (lf 11141128230) (lf 9346855575561)) (node (lf 57727112241161) (lf 139654890217658) (lf 13288816710) (lf 57727112241161)) (node (lf 1126004373065261210) (lf 3457353) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1695823) (lf 9371765743541136310324) (lf 1695823) (lf 1695823))) (node (node (lf 14429708441) (lf 66528037642281) (lf 2105448) (lf 14429708441)) (node (lf 33538124898341) (lf 3416479) (lf 108862791794726) (lf 33538124898341)) (node (lf 1564833) (lf 3309923) (lf 1564833) (lf 1564833)) (node (lf 942165) (lf 9372026955618059157562) (lf 942165) (lf 942165)))) (node (node (node (lf 110511187435657) (lf 14564384969) (lf 9372081028500401651824) (lf 110511187435657)) (node (lf 14832607389) (lf 8255365235) (lf 137448081276936) (lf 14832607389)) (node (lf 11879653521) (lf 3195173) (lf 13556940874) (lf 11879653521)) (node (lf 13826064583) (lf 3506557) (lf 13826064583) (lf 13826064583))) (node (node (lf 1155085) (lf 6241869853) (lf 1319066) (lf 1155085)) (node (lf 1368103) (lf 113643749955258445950812216) (lf 93468018163726) (lf 1368103)) (node (lf 12416639157) (lf 3375425) (lf 12416639157) (lf 12416639157)) (node (lf 58829174317131) (lf 9150422822457658785832) (lf 58829174317131) (lf 58829174317131))) (node (node (lf 97316510998665) (lf 2105567) (lf 17248370730) (lf 97316510998665)) (node (lf 101166882300070) (lf 17114816759) (lf 16510042230) (lf 101166882300070)) (node (lf 8389107765) (lf 3342667) (lf 8389107765) (lf 8389107765)) (node (lf 52232104534031) (lf 9372026953419035902006) (lf 52232104534031) (lf 52232104534031))) (node (node (lf 14362787998) (lf 1621361843598065704) (lf 17247830084) (lf 14362787998)) (node (lf 1433647) (lf 3211529) (lf 111062083518506) (lf 1433647)) (node (lf 2105533) (lf 3309929) (lf 2105533) (lf 2105533)) (node (lf 1744981) (lf 9371927884122838220872) (lf 1744981) (lf 1744981)))) (node (node (node (lf 109961364504713) (lf 16711885001) (lf 1157502079175065608) (lf 109961364504713)) (node (lf 8191210140627843104910) (lf 68727597867061) (lf 91268860657676) (lf 8191210140627843104910)) (node (lf 1499191) (lf 3211559) (lf 16509747304) (lf 1499191)) (node (lf 44535120453701) (lf 9372026932528314974224) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 13758603405) (lf 14832853149) (lf 1318948) (lf 13758603405)) (node (lf 100617059377319) (lf 69827377979451) (lf 9530310670) (lf 100617059377319)) (node (lf 12416524441) (lf 3195205) (lf 12416524441) (lf 12416524441)) (node (lf 1486246157188972619) (lf 9298140890235679752232) (lf 1486246157188972619) (lf 1486246157188972619))) (node (node (lf 7674638256168252833928) (lf 1810593) (lf 141298653528106) (lf 7674638256168252833928)) (node (lf 1342130966160048171) (lf 1056881) (lf 557092) (lf 1342130966160048171)) (node (lf 4228341815) (lf 3408225) (lf 4228341815) (lf 4228341815)) (node (lf 8191291231262545068174) (lf 8855337977568157040698) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 10330573028833030774792) (lf 138554572898476) (lf 17247928424) (lf 10330573028833030774792)) (node (lf 11879702695) (lf 3293455) (lf 137450362978346) (lf 11879702695)) (node (lf 2105505) (lf 3482023) (lf 2105505) (lf 2105505)) (node (lf 14765719765) (lf 9372081006510169096264) (lf 14765719765) (lf 14765719765)))) (node (node (node (lf 1400973) (lf 8255135819) (lf 10805673996) (lf 1400973)) (node (lf 1319071) (lf 13798705064518622036022) (lf 111060070252556) (lf 1319071)) (node (lf 16577388711) (lf 3162411) (lf 137455463252086) (lf 16577388711)) (node (lf 57729259970569) (lf 9372080980121890029592) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 1216014783430770703) (lf 6376087583) (lf 141300532297764) (lf 1216014783430770703)) (node (lf 1384489) (lf 69827243499579) (lf 1261604) (lf 1384489)) (node (lf 1414197357364871227) (lf 3211591) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 42336231399437) (lf 9298275998224501112872) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 14228357272) (lf 9445732885817342951584) (lf 2105412) (lf 14228357272)) (node (lf 11745468587) (lf 2105585) (lf 950308) (lf 11745468587)) (node (lf 516153) (lf 3162467) (lf 516153) (lf 516153)) (node (lf 14027448465) (lf 8855419042361449857082) (lf 14027448465) (lf 14027448465))) (node (node (lf 12550643867) (lf 17047339182) (lf 1157562559697469558) (lf 12550643867)) (node (lf 7010555477762724118670) (lf 3473689) (lf 950340) (lf 7010555477762724118670)) (node (lf 178126521466949) (lf 3252619) (lf 178126521466949) (lf 178126521466949)) (node (lf 16577667287) (lf 9372026969911710318676) (lf 16577667287) (lf 16577667287))))) (node (node (node (node (lf 40134926016521) (lf 8120901705) (lf 9372063002007264231514) (lf 40134926016521)) (node (lf 10478164998020239958028) (lf 7986913395) (lf 93467615510536) (lf 10478164998020239958028)) (node (lf 7583703057) (lf 3490077) (lf 13288505414) (lf 7583703057)) (node (lf 179226167328839) (lf 3219847) (lf 179226167328839) (lf 179226167328839))) (node (node (lf 1400987) (lf 999920078253801626) (lf 141296640262156) (lf 1400987)) (node (lf 160531650773029) (lf 139654554370230) (lf 10335928334) (lf 160531650773029)) (node (lf 8120639541) (lf 3473717) (lf 8120639541) (lf 8120639541)) (node (lf 118761216090248) (lf 7379535391378320605224) (lf 118761216090248) (lf 118761216090248))) (node (node (lf 44531361898509) (lf 761937) (lf 17248337958) (lf 44531361898509)) (node (lf 57727112224777) (lf 1144052860663316666) (lf 13557252170) (lf 57727112224777)) (node (lf 4094124085) (lf 3162443) (lf 4094124085) (lf 4094124085)) (node (lf 44535523139655) (lf 9372026952319524274228) (lf 44535523139655) (lf 44535523139655))) (node (node (lf 14429905049) (lf 62129453998121) (lf 2105460) (lf 14429905049)) (node (lf 24741897609229) (lf 3482023) (lf 111061815083046) (lf 24741897609229)) (node (lf 2105535) (lf 3342691) (lf 2105535) (lf 2105535)) (node (lf 745559) (lf 9298276008120105762874) (lf 745559) (lf 745559)))) (node (node (node (lf 110512261177481) (lf 16711885015) (lf 9372081032898448162936) (lf 110512261177481)) (node (lf 8117414157133615939724) (lf 974963) (lf 78074720927756) (lf 8117414157133615939724)) (node (lf 1482805) (lf 3309861) (lf 135253487173706) (lf 1482805)) (node (lf 14362935495) (lf 3539325) (lf 14362935495) (lf 14362935495))) (node (node (lf 1207006484530069517) (lf 8389369941) (lf 1261697) (lf 1207006484530069517)) (node (lf 161631296618535) (lf 140754200232120) (lf 9530015758) (lf 161631296618535)) (node (lf 12416639145) (lf 3408193) (lf 12416639145) (lf 12416639145)) (node (lf 58829979623499) (lf 9297996775047603634216) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 7674566190327676371080) (lf 1826977) (lf 141298653233194) (lf 7674566190327676371080)) (node (lf 101166882300040) (lf 17114816703) (lf 16778477690) (lf 101166882300040)) (node (lf 4094009373) (lf 3277139) (lf 4094009373) (lf 4094009373)) (node (lf 14027448519) (lf 9372062982216054931510) (lf 14027448519) (lf 14027448519))) (node (node (lf 1253401) (lf 8255266891) (lf 141304022384708) (lf 1253401)) (node (lf 26941189349391) (lf 3293449) (lf 11409358890) (lf 26941189349391)) (node (lf 2105529) (lf 3342697) (lf 2105529) (lf 2105529)) (node (lf 5973385285) (lf 9298239987019668127816) (lf 5973385285) (lf 5973385285)))) (node (node (node (lf 109962438312073) (lf 14564270233) (lf 10805641224) (lf 109962438312073)) (node (lf 270365) (lf 66528305913909) (lf 93467883945996) (lf 270365)) (node (lf 12416639143) (lf 3260711) (lf 16778215528) (lf 12416639143)) (node (lf 48933166964805) (lf 9372080975723843518480) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 112710479126669) (lf 14832804045) (lf 2105380) (lf 112710479126669)) (node (lf 11678318759) (lf 68727732002875) (lf 9530408974) (lf 11678318759)) (node (lf 16711622825) (lf 3293509) (lf 16711622825) (lf 16711622825)) (node (lf 119860593524939) (lf 9371927866530652176424) (lf 119860593524939) (lf 119860593524939))) (node (node (lf 14295670937) (lf 2105561) (lf 1157560355573907498) (lf 14295670937)) (node (lf 1342130966965354539) (lf 2105599) (lf 13288128548) (lf 1342130966965354539)) (node (lf 4228309039) (lf 3440993) (lf 4228309039) (lf 4228309039)) (node (lf 7583965261) (lf 9298059835337991585850) (lf 7583965261) (lf 7583965261))) (node (node (lf 1253513) (lf 17047617742) (lf 141304022384744) (lf 1253513)) (node (lf 11745452199) (lf 3457297) (lf 13288128580) (lf 11745452199)) (node (lf 9445588753034933305504) (lf 3506545) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1761367) (lf 9372081008709192351820) (lf 1761367) (lf 1761367)))) (node (node (node (lf 1663117) (lf 138003542139083) (lf 9396297740) (lf 1663117)) (node (lf 1319069) (lf 139654621749462) (lf 9396092940) (lf 1319069)) (node (lf 3825655861) (lf 3195179) (lf 3825655861) (lf 3825655861)) (node (lf 99135754527527676485877768) (lf 9372026939125384740892) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 10671497359) (lf 6376054815) (lf 17247830052) (lf 10671497359)) (node (lf 26940786663461) (lf 114248139087094465260372026) (lf 11141333030) (lf 26940786663461)) (node (lf 138001260044443) (lf 3260743) (lf 138001260044443) (lf 138001260044443)) (node (lf 14832738507) (lf 9372062974519473537064) (lf 14832738507) (lf 14832738507))) (node (node (lf 14228553880) (lf 942187) (lf 17248600134) (lf 14228553880)) (node (lf 12550791339) (lf 3219847) (lf 16778215460) (lf 12550791339)) (node (lf 96718788214909369626001440) (lf 3195235) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14027432137) (lf 9150566947541339553850) (lf 14027432137) (lf 14027432137))) (node (node (lf 14698127515) (lf 1974385) (lf 76974940848136) (lf 14698127515)) (node (lf 3288719405) (lf 3490073) (lf 16509747268) (lf 3288719405)) (node (lf 1630279) (lf 3277175) (lf 1630279) (lf 1630279)) (node (lf 14967038151) (lf 9372026971011221946454) (lf 14967038151) (lf 14967038151))))) (node (node (node (node (lf 1188989886728896521) (lf 8120901657) (lf 9298276037806919712880) (lf 1188989886728896521)) (node (lf 12684861595) (lf 8255348851) (lf 111059801817096) (lf 12684861595)) (node (lf 11879702701) (lf 3408159) (lf 137452242026566) (lf 11879702701)) (node (lf 118211393167559) (lf 3277179) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 1663131) (lf 1126021967399051418) (lf 10805690382) (lf 1663131)) (node (lf 160532187643941) (lf 2039929) (lf 9529753614) (lf 160532187643941)) (node (lf 8120639529) (lf 3359035) (lf 8120639529) (lf 8120639529)) (node (lf 1663051) (lf 8043618178033072422952) (lf 1663051) (lf 1663051))) (node (node (lf 44531361898505) (lf 729169) (lf 1157562554328760358) (lf 44531361898505)) (node (lf 97318121824393) (lf 14020102025498824769596) (lf 1261672) (lf 97318121824393)) (node (lf 4094074925) (lf 3244363) (lf 4094074925) (lf 4094074925)) (node (lf 52232104534087) (lf 9371846809433940754486) (lf 52232104534087) (lf 52232104534087))) (node (node (lf 12215107736) (lf 66527500509225) (lf 17248993398) (lf 12215107736)) (node (lf 11611234445) (lf 3514795) (lf 11409063978) (lf 11611234445)) (node (lf 1548465) (lf 3178857) (lf 1548465) (lf 1548465)) (node (lf 942171) (lf 9372062984415078187066) (lf 942171) (lf 942171)))) (node (node (node (lf 110512261243017) (lf 14564384921) (lf 17247830049) (lf 110512261243017)) (node (lf 1288081172622204942) (lf 1007731) (lf 10335911948) (lf 1288081172622204942)) (node (lf 1387172460931514421) (lf 3326245) (lf 137452510462026) (lf 1387172460931514421)) (node (lf 14362984647) (lf 3383707) (lf 14362984647) (lf 14362984647))) (node (node (lf 1207006484530167821) (lf 8389369885) (lf 2105498) (lf 1207006484530167821)) (node (lf 161631833489447) (lf 69827377979499) (lf 108861181181966) (lf 161631833489447)) (node (lf 12416639129) (lf 3522881) (lf 12416639129) (lf 12416639129)) (node (lf 1486246156383649867) (lf 9371783751342576058408) (lf 1486246156383649867) (lf 1486246156383649867))) (node (node (lf 7674638256168252850316) (lf 1810641) (lf 1157533967294447658) (lf 7674638256168252850316)) (node (lf 1400875) (lf 2105473) (lf 11140382756) (lf 1400875)) (node (lf 8389107741) (lf 3293523) (lf 8389107741) (lf 8389107741)) (node (lf 13893198023) (lf 9372080996614564446262) (lf 13893198023) (lf 13893198023))) (node (node (lf 1261056277933719577) (lf 8255266859) (lf 1157562556476244038) (lf 1261056277933719577)) (node (lf 25841409253391) (lf 3326217) (lf 11409457194) (lf 25841409253391)) (node (lf 1450145) (lf 3285391) (lf 1450145) (lf 1450145)) (node (lf 6241820741) (lf 9372026963314640552008) (lf 6241820741) (lf 6241820741)))) (node (node (node (lf 1171597) (lf 16711884953) (lf 141296371826696) (lf 1171597)) (node (lf 270361) (lf 13724918087124272185396) (lf 9395798028) (lf 270361)) (node (lf 16577405111) (lf 3309863) (lf 16509747316) (lf 16577405111)) (node (lf 57729259987013) (lf 9371765728147973521432) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 112711552868493) (lf 14832803997) (lf 10805084196) (lf 112711552868493)) (node (lf 12215189671) (lf 68727731871803) (lf 135249460641806) (lf 12215189671)) (node (lf 16711622809) (lf 3342661) (lf 16711622809) (lf 16711622809)) (node (lf 1679437) (lf 9298239969427482083368) (lf 1679437) (lf 1679437))) (node (node (lf 14295670941) (lf 2105553) (lf 1157562554597195818) (lf 14295670941)) (node (lf 1342130966965370923) (lf 2105597) (lf 13556596772) (lf 1342130966965370923)) (node (lf 4228309023) (lf 3514795) (lf 4228309023) (lf 4228309023)) (node (lf 7583965257) (lf 9371846811632964010042) (lf 7583965257) (lf 7583965257))) (node (node (lf 1515673) (lf 17047617710) (lf 141303753916532) (lf 1515673)) (node (lf 12819226791) (lf 3408153) (lf 13556596804) (lf 12819226791)) (node (lf 178125984563269) (lf 3178869) (lf 178125984563269) (lf 178125984563269)) (node (lf 7986667591) (lf 9298140914424935563348) (lf 7986667591) (lf 7986667591)))) (node (node (node (lf 1269903) (lf 138003676356811) (lf 88520081833996) (lf 1269903)) (node (lf 1319065) (lf 139654621749430) (lf 9396191244) (lf 1319065)) (node (lf 3825655849) (lf 3244331) (lf 3825655849) (lf 3825655849)) (node (lf 119310502125705) (lf 9372080982320913285148) (lf 119310502125705) (lf 119310502125705))) (node (node (lf 13892722831) (lf 14967070935) (lf 141304022384676) (lf 13892722831)) (node (lf 22542605918217) (lf 140204713140443) (lf 11409768490) (lf 22542605918217)) (node (lf 855787295844155546) (lf 3293511) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 13758980237) (lf 9372080988917983051816) (lf 13758980237) (lf 13758980237))) (node (node (lf 14228553884) (lf 23757471850) (lf 13557309514) (lf 14228553884)) (node (lf 1417261) (lf 3318163) (lf 93469628776486) (lf 1417261)) (node (lf 1564861) (lf 3228003) (lf 1564861) (lf 1564861)) (node (lf 16174948553) (lf 9150666026733141884986) (lf 16174948553) (lf 16174948553))) (node (node (lf 14698143899) (lf 1657395039200673872) (lf 78074452492296) (lf 14698143899)) (node (lf 7583703087) (lf 3522841) (lf 16778215492) (lf 7583703087)) (node (lf 47834058006599) (lf 3408249) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577650887) (lf 9298239996915272777818) (lf 16577650887) (lf 16577650887))))) (node (node (node (node (lf 1188989886728962057) (lf 14564384981) (lf 9372063014101892137072) (lf 1188989886728962057)) (node (lf 103914386186381) (lf 958579) (lf 9127755784) (lf 103914386186381)) (node (lf 11879702697) (lf 3178789) (lf 13556842570) (lf 11879702697)) (node (lf 117661570236615) (lf 3416479) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 1663147) (lf 6241869901) (lf 1261601) (lf 1663147)) (node (lf 160532187676709) (lf 66528440393833) (lf 91268994875406) (lf 160532187676709)) (node (lf 8120639513) (lf 3350935) (lf 8120639513) (lf 8120639513)) (node (lf 50033081294923) (lf 8855274917277769089064) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 82209907429036952849072136) (lf 106390194915959185433296928) (lf 11409825834) (lf 82209907429036952849072136)) (node (lf 101716168335497) (lf 2089087) (lf 1261684) (lf 101716168335497)) (node (lf 4094074909) (lf 3293515) (lf 4094074909) (lf 4094074909)) (node (lf 43435743043599) (lf 9371900852629469298742) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 14362787992) (lf 1621357445551554600) (lf 17249026170) (lf 14362787992)) (node (lf 846773498580123788) (lf 3547567) (lf 108863060230186) (lf 846773498580123788)) (node (lf 1548449) (lf 3211625) (lf 1548449) (lf 1548449)) (node (lf 1522279352254513236) (lf 9298140907827865796680) (lf 1522279352254513236) (lf 1522279352254513236)))) (node (node (node (lf 92369178460297) (lf 14564368585) (lf 17247928353) (lf 92369178460297)) (node (lf 10551960982613844549646) (lf 68727597867093) (lf 9395535884) (lf 10551960982613844549646)) (node (lf 12617973941) (lf 3162407) (lf 950376) (lf 12617973941)) (node (lf 1646665) (lf 7527046280379342618640) (lf 1646665) (lf 1646665))) (node (node (lf 11611119757) (lf 14832853205) (lf 141300801421386) (lf 11611119757)) (node (lf 161631833538599) (lf 69827377979483) (lf 111060204470286) (lf 161631833538599)) (node (lf 12416622761) (lf 3178821) (lf 12416622761) (lf 12416622761)) (node (lf 1486246157188956235) (lf 9371846801737359360040) (lf 1486246157188956235) (lf 1486246157188956235))) (node (node (lf 7674638256168252850312) (lf 2105565) (lf 1157536166317735978) (lf 7674638256168252850312)) (node (lf 32438747504683) (lf 1056889) (lf 11408850980) (lf 32438747504683)) (node (lf 12685058221) (lf 3318163) (lf 12685058221) (lf 12685058221)) (node (lf 13893165199) (lf 8043681238323460374586) (lf 13893165199) (lf 13893165199))) (node (node (lf 10330573028833030774792) (lf 7181262891) (lf 141300801011786) (lf 10330573028833030774792)) (node (lf 34637770743823) (lf 3293453) (lf 135251339690026) (lf 34637770743823)) (node (lf 2105521) (lf 3457393) (lf 2105521) (lf 2105521)) (node (lf 7852433477) (lf 9372062992111659581512) (lf 7852433477) (lf 7852433477)))) (node (node (node (lf 1269901) (lf 1794139) (lf 9395511308) (lf 1269901)) (node (lf 270353) (lf 66528440148023) (lf 108861046964236) (lf 270353)) (node (lf 12819292327) (lf 3326247) (lf 16778215540) (lf 12819292327)) (node (lf 40136939708425) (lf 9372026936926361485336) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 1171471) (lf 14832738461) (lf 17247535140) (lf 1171471)) (node (lf 12215238823) (lf 69827243630651) (lf 137448483930126) (lf 12215238823)) (node (lf 1531963) (lf 3162439) (lf 1531963) (lf 1531963)) (node (lf 44535388921925) (lf 9372026945722454507560) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 12080873624) (lf 1712289) (lf 1318980) (lf 12080873624)) (node (lf 102816082665643) (lf 2105593) (lf 852004) (lf 102816082665643)) (node (lf 12819226783) (lf 3539297) (lf 12819226783) (lf 12819226783)) (node (lf 7583965201) (lf 8043735281518988918842) (lf 7583965201) (lf 7583965201))) (node (node (lf 10671595675) (lf 16107815086) (lf 141304022384756) (lf 10671595675)) (node (lf 11745419407) (lf 3424537) (lf 852036) (lf 11745419407)) (node (lf 178126521434181) (lf 3309941) (lf 178126521434181) (lf 178126521434181)) (node (lf 14564384967) (lf 9371927890719907987540) (lf 14564384967) (lf 14564384967)))) (node (node (node (lf 1400975) (lf 138003407790235) (lf 141296639967244) (lf 1400975)) (node (lf 1319057) (lf 1144050661371592886) (lf 135249326424076) (lf 1319057)) (node (lf 8120639543) (lf 3309867) (lf 8120639543) (lf 8120639543)) (node (lf 118761216090310) (lf 9372026940224896368670) (lf 118761216090310) (lf 118761216090310))) (node (node (lf 13892968591) (lf 14967070879) (lf 11140382753) (lf 13892968591)) (node (lf 57727112241189) (lf 139654890217690) (lf 1261636) (lf 57727112241189)) (node (lf 1126004373065261226) (lf 3342663) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 990906280989769868) (lf 9372080991117006307372) (lf 990906280989769868) (lf 990906280989769868))) (node (node (lf 12282224793) (lf 66528037642313) (lf 17248632906) (lf 12282224793)) (node (lf 26941055131685) (lf 3350935) (lf 11140628518) (lf 26941055131685)) (node (lf 1564857) (lf 3260771) (lf 1564857) (lf 1564857)) (node (lf 745557) (lf 9298239979323086733370) (lf 745557) (lf 745557))) (node (node (lf 981886983952629915) (lf 1657395039200477232) (lf 10335879176) (lf 981886983952629915)) (node (lf 3288670225) (lf 3391773) (lf 111063962566726) (lf 3288670225)) (node (lf 179225630408775) (lf 3449251) (lf 179225630408775) (lf 179225630408775)) (node (lf 8120901719) (lf 9372026973210245202010) (lf 8120901719) (lf 8120901719))))))
set_option maxRecDepth 524288 in
private def p10657 : Prog := (q (q (ReplayFast.packedGroup 6 0x7040d64095838e060a005c09500150236029808c80670b440194203864e0bb20ffc34f05dd075e1a782ea83ab0e0c1b341a187060ba20cdc38106e905ee1c0836482e30d8412e409785b20b12023c097008d012e04f804a809b027c026408b8136022a0adc26f035d056616b82aa81230264048415584f6070413b414d82b6091c1ab832c82970ca40ad413b85160a3428c412786720c22038c071014504961ac825c821f08ac0bf4103840205d2080c13b01270b5416982c080a7014c28e844280a7116c16982d904e6070413a80e900a6024a07fc19501fb07bc0bb40938a3a110c22d846503ea024a029c2d705a60a7414d811103e6014a049c2d305b209d407482730382060c230833d069e0c5405580bf0865023e1a782f0811b113422881950895020e153829881030db41bd407b86da0e1203cc13d043e0afa038c25d0a6a0c1a017c2d705a600bc2018261076501be16c82d5005e0ff415883d880db015416c82d7008a0ac41d183dd04ca0f42022c2d905ae0b54022405585ae0b4c017835300aa098c1f7400185660adc000406186be097202fc52f0159015616b82d306a60eea029c529015d01461b1825c809f0d6c12e4045880a0ed413283ea80870ae415a8000806b06540ba403381fa09fa005c127040a091c179806c8003000400e842c8013039c001c1bf04e1000600182d505a60b5c205802f08c209841de802f02de05ac06582d305aa002c1c980510012000416b840b001a0e641028127059a025c0194003806a05ec16a82d305ae102c01783f103aa097c101800303360d041b882f9081a010c1cc812700e1010e16982d5005e0b5c20583f104be000c039841480070b5416983f102e209540b7816b0002013c1c9800301960ef201ac2d305aa09540b78171006a013c0218392806b0b4c16a802f05ae102c022825f07e209841de800b072600340288001005e075c16a82d305ae102c1cc8205024e0254166803380e20bec1aa837304fd002600082d505a60b5c205802f02e209540b782450486075c0e9839307e601340058009006a00cc01483bd07320efc1ce812502960c0a022c04504aa094c0cf4051805e0b54169810102060ef40058392808b0b5416983c905aa0b4c16b840b059a049c1f882030002025403782fb06aa00bc0ea837304f9010e01782d505a60954129816f02d6032c0d083bd06fe0fc2018c02f05ae0b4c1f28261075900be0b4802f049e05c416982d900620e6c021808b05aa102403c807b07c20b0c1ff404385a60b64018839b05aa102416b8407051e0a4402a403180620b8417f82d505a60b64204814d045a00de049808080630b4c16c809305ae101c17a8031072e0814093806c806300bc16982d904aa05c40b78031072201cc028403185a60b5c16c840700a60fec0ff8351060a0b54204822d012600bc166803102b2047c087805f00e60e7c11d8247011e0114021841080630df416982d905ae101c02983fb03fe0d4418282d5081208b4049802f059a00c403982a9052e043c02f839f0476091c01b808d008a1042029c2d305b20cac16a8409029a024c01782d7080e0b3412a817102de0184031839f021e047c0aa815b00e601441c880ff05ee0eda01bc351060a0b5416982d9081208b4049802f05ae101c166825502e205bc14b810f00be0e7c11d8247011a00dc021804d072100be16a82d305b2102416b84070052014c1cb8095040a049c0178082860702541e34083873608b4041833300d90b9616c841e858b0b4c139405587f201541e1405380520b6416982d508120b34017839b012608b40a6808306060b941c482c500630b5416982d908120b5c203828f05220fe402983c2805f0b5416c8031005e09c21bfc2630729020e0a6808286a70b64169835304be0eba1a9c2d905a60e841f642f782de05ac06542f385ee0dfc1a942e385c60bca1e4c07307310f1e038833301050f1616b82d303fa0a6a1e0c07300cd0ebe13283b6874309841d74395800610520a4c14901490e2e291825c870f097429081ac86df05d40a480a286670bfc1c382f485fb0b8c1b742e7830208ae0bb820186360cda087c2d305ae0f2c16a83cd02d605a4087843708e105261858123869e0cca087c2d305b20f2416b83cb04be0f1413083a105aa0f34166825504a6093c0b5816903e2068c08783c7000200341e0828f040208ac1ca81490246103c162838b00e20b9c17e453782ea0cbe12e832f0a6b0e041ac44378522043c1e042c3856a0b0c23b438f8372038c020838e80f708c403d808a883f0b4c13a441d883a107c0b9435785ce0d5a21ac437086a05ca1d3c449088e05ca188c25d062202aa1c6c2c905450c961c6832487470b6416b83a90746097c1d34533869e0cf2298c0ed01a90c86295830e80b301cc02c42df85be0c82293c1b10a4e035218bc2df062d14a618b818305be0cfa1bcc52904b90d161bc8344861b0b7c18643198a560c621a6c34f06990d2e1b6834a8a5f0974188c31107060d6a296c0bf014914ae1c0830685bb0b740d745218a420d12294c361068e06c2293c31f068f0d3c1a342dd868e097416e83608a4b06bc0bc834306370e0419742db86360b6c18880aa8a470d6c19cc38306710c761bc831c86bb0d7412e452186f20d7228fc3830621147616c82d301e609d228dc28708c5) (q (ReplayFast.packedGroup 6 0x502068c26f01a1047e125816704a2058409f822100fd039e0b6816701ce005c125825104460272086c0ed0379041e07680aa813b059c0b0807f002e04f2008c09f013a004205bc19505cd024605a8107016d01de03b8090811b01cc02b4033817e0654081808d02fe043c0e98337067e14ac0bd8317014a09a405680ab028a047c149810d00660c8a0ebc1e1009d00ce17e803281eb03d4072406b83ae048c003817700d607a402d41af837206ba0b9c21302e500160cc80c3000906160e6818c828305841288167028206120f5c1ed03d60532094c1c105d900060948000840307f4150411382260802102c30b02eb048c1a3820502e9085e1468504842b02fc0b4410582120412108c2870a1d083e14584fa841b065c0bf401180220a3c007420b851a12da103c28709b1080e14384b2808705e4021829480eb01cc03a8063016a02dc08380ca8403031c05a41cb83960a0413b41f9823202d20e8c33502f1073e257826f0951056607980b282670464164838d016a0a740fc813302b106d60358006836305dc1008296835b07f40c5419b832a0bc20c3c0e904f10616112807e82e708340c3416f8506090a005c2cf001504d613781ac80db04d4036416b833205da082c1d90099026e08c80b68133041407c407f8132026c03f842882d3038c05141638462022a0a7c2c904e504b609680b4825304bc09480b4829306641538177020209a209bc20f040e062a080c12306d1039608b80b681bb06e40ba40db84820b0a020c19902e90016020800481b308440ac40d781ee02da066c1fd00cd025e14e82a304160562049c203066902360ca826702fe14cc1b4406f85920a6a036c21502b10006000814e80ab000412c4045800205ca021c12306ed00fe0a4817680630b8c180402f84320b72004c1b9070d000e0cd812480030024000804508910006001800104aa093c0214003800600c40b7816b0a3a0324017818f00aa0b9416c82d705aa09c417a80d701ba01b4158826304be0ea2018c045012e0704228803f006201bc238403f88a200fc2344045812e070406c826f05ca025c0e080e905aa0b4c046804505e50236142846280f302fc055406f850e0e1a022c2bf0582085c09b8526805f063c16b82d5008a098c12f83b8800701e4000800308de00bc2288471050e0362029c28302e100fe000846f05b20b540da81b904e203942114031800211bc135806f08e500be0018469000211bc16a82d304a6093c01882ef00de07c4239821907ee0fd415880db07ad000e0178003078a014a018c24f049208840808222805f05a40b1802f027e00040b7816b02d2058c22f83a70a360332017c0030126119c017800105ca0b5c169824f0492025c01f80310162088414f845f04320614046403f812e00041728255049200fc0e8402f812600041278249044200ba001c00300de00240018449036211d414380cc83630a2c0664003800606c423b40dd81ba0b94074851d087a11140dec0bf01460c8405541b1812e070400184790516002417280e9054e036422a851d087a111405f826901560c5c1b540d985ca03a416c82d504de01441c382df05d1033617280e905aa0b4c137835d063a08aa037c00104aa093c17a8043803206fa004c00108bd000e0048002805f01bc0174009819a09b400082d905a6002400b827303820a34155842e80630b9416c82d302de058c07c81cf04e5000e17281b100320364001402f8062010c017400380020b6416a8255049e000a06dc0db05c901be16c82d705aa01bc02182af07be0f8c13083aa80df0b5403781bd04c20ec415883a4837b0b5c16a840105620f6a0d8c45305120b64169827303820004227826b033f0d741a28219036100260008008811b0b5416983cf07d20ac41f3407985b20b4c0e0827280030bdc0298079037a0004046826d05c1000617b805302d2058c03c813f037a094c12a819f05aa0b4c162800107aa0ab41e941bd837a0b1623382f700a601e616a82d302d2058c03c82c0837b118c142845905ee0b9407482d905aa0be413881b5037a0bec092831b02ea0b3416880e305890bee046853685f30bdc029816f02d2006c07342f785b20b4c0e6827285eb0b9416c82d505a609c406b82c0845708ac16040838506020a0f3c28703de079a179c28708ed0ba606880dd05d10bc6197817685230a4413442ab82e20d1c02882df05b20b541c381b1036a010c155827085df07bc23842ed83fa0632175c26f070d0ba60da827085c311b4235819508e5002616c82d504aa093c0b7816900110b460b7816b02d2058c21d8435032a10e2166c16f02d605a40b184230842065420e42c580a60d740b8831d02460344225808d02e901c6071807082070654081817e80970134025810900250b0e0ab80908573083c1038186829f053c0828172856f0a9c13442b58956065c23e427b84f6099a159c11101590aae06e80d28553071c0d6429980e6004214bc1f503010a460c781f303150a3e0c780b906dd09fe0f98180840b063c102424786ba05c41a28123048d077e0ef817884fb063c0c44275817a028a057c0ed015d0996039801284bb0d74076831d01a1091e0bc81df035d091607680d084870a9c14a4205840a062211dc0b7016a03a405c80d10632028a116c2df0146034405c80e9016508ae09b80d4840b) (ReplayFast.packedGroup 6 0x7bc1538043022603d40858095010a0232025c073053206240ec804a815302fc01a40a5837209bc0b882eb0246070413e80dc814706e4017405780e6042c02b404580a201c416f80b9008900360d681f9023200340664045837a02ca007c0e5001e011204cc26f04da1432044c26d0111025602280f10181022e0e0808a812709bc13584f0811709b406a408980d20142041c017000501be198806f009d015612d80548103008c001406d817e01c201ac26f026100ce01a801d0065017e02783790672078c0c14055848e07840f28524806b01340014033809a000c0198023096202fc25481cf040601c400b848a80670204026800300aa017c011803304de00d40558287002e1272019c06d0065017e040804d00060224108805e80bb005c24d405581020134001808300ba008c02a405d84de01ac0554055809a000c0408083017e02a402a803389ce00cc272405589de13b427281ef00aa05240c7805d0905020e28880830113008c27540838516017e00b805f093502060268003095e008c28384e9006a005c24c4033817e071c0ca8033024e034203cc1b903a101ae14582870a29016e14584b480af015c0b6805a80bf09bc071825c800b00140498040809b006c01284b9004200942468027004a00fc2518035098900fe01284bc806b038c0864011825a032a001c0030022046406b81f9023200d404d4003800612fc26184c903ea00fc00f84a3012a131a01fc06b051605c429981570989000e25c84c1000612fa01ac09100ca04b401f400389920044001801f098e07bc26280e908fe00640798159039602e40628055009a063c14c4003898612f413784c9098e07bc26280e9000603fc23f4011897612fc00880350282130c25c84cb01021314135818b0a5614b405f80a3028a013c28f807900be00bc09a842b084e13040a980fb023606dc0e281eb03350206094813480fb086403bc17102460d3407e837902fa079a01ac035097d01be0f08176806b004425c84c300da01dc26280bf098200d4063819502ce066c260406d83fa06b4036806f022a036203bc287098d01ae13784bc806b065401a8103066207040ea827b029d004e0cc80a50186042c0354011897e132400884bb097204442628013017e02b418a853302ae1302009c111017e02b4187831302f6020404184c68023132400884bf098207d426280b7098d004626484bb097e12e426280bf098e07bc02a8011031e004c23f406789460054246406580ca036c033407580ce02e40da406383ea02da02ec29904ca004c084812b0191004e1e0818703f6004a02ac0fd02020ada024c19700ed003e02480c5001d00f607181a8800300040e6805d036606240c28209047a06741268231045e01640d14001839a01740138021031206cc10d821d030a082402a81dd04e60b2c13b803d057a09c4000809880bb07340c681f70376018a01ec1cd00ea05740b2807d00b601740b98089004e00f4031c189031a07ec09e403d839a05cc01081b3043a06240c2805503ba09dc03180f9007a02d203ac07500fb073415c807d036608bc0f8407d857208cc0f84075839a009402e801b0116058c11b81b280d3038c186822c807b03dc01e80b100ca01d4034403f80e6032a01ec07d022d00ee247849d007a126c01d849503de041423d8161092202fc01f4105892a07bc061849502d60cc428f816100da0acc248403d893600ec24f8495093a07bc074847b020a048c01e80fc820b127424a81ef01d211ec1bb816f01ff042c07f403f80e604dc085803f007b063c01e40ff80e604da01ec26503120a6401e810481d3030c0a440ab817e03b4188403b8936125424e8497015600ec0ca80ff06620ce40ea849f03f2046405c8269054a09fc15040ab892e12540ca849d00ef07bc0d8403b8936124424a80bf093a125c01d833101fd00ee28f80ab01d2075419c819502fe0554133401380e60a640098109007603240af812f00ee015a09bc05b00ae04dc0b6406d819a01b410041bf832e03f20dec0e9001504c60dc820502d1030606080b2825b04c409641ab850e0a3428b4083854e0a4404140a58186029204ac1ef0129067e0ca819e805f09ac01740b783de02da093c127014506a607682db0489067e0bf810f0672075a0cec1b3004a08920c5c28d0249000e141800302dd061e0398064826b09ac09a417984d6071c09a416d846a07c20abc195052d045e11f82c281a3071c0bf400b81c60342003c007001609a2072c0e5022e055c03241678352043a0b0c1fd0232019c03682a082b707dc0ce818a82830a34265413f850e121a09ec1db00a900be146802e826b0a340cf411f85160e2c14b40d5857603541638186818f07bc26340c1818a031c0224095850e025419b833b06720c6c1a5804f02f206ac0f3401181820522000c011000101560088054808b004402240e783de149204fc1b902b502761a4813480ff02f405240118022008c2144011823e004404e84188023047c03f816702c2004400e813c8023094412b813f005206fc073809f088e117422b8431084a0e3c0dc80e3002104fe08f813f00fd047e214811f0282115a08fc21f023d050621480170832111c04f825704a2039c22e81bf03720074212843101c60e3c008c011082504fe0b38161004a009c09e411f827e009408f413f8496))) (q (q (ReplayFast.packedGroup 6 0x12007c007014900360038124801705c4003c00b0102001a005c027000d000e00180230975000e00f8002800f002c0068033000e002c007800d80ea00fc03a802504da132a005c04d09ba09bc004c4e3004a12ea002c00500020074029800b00a20c34002801b001202f403f807100ae122c00b84a28013003423f80170011006e00e8053001601441868033000a006c05e827500e20c4406780150932012c250401b801a1224242802f0372005423d400b800a0004146801d00a600cc002800d00ca02f4005820b007a020a005c033001a019405e806d051a00d400a84a0800b00ac002801b0052002c015800501c6097401084ac8037006c24b402b80a6001427f800b00661414014802f0372125c28080ab002a12b2014c00509a600cc10b400b800a134a004c47b014a1212002c01d000a00ac00d8021004a1234071825d09450016029801d00560014004801709850026029801d0056001401480170082019a002c00500861262002c033000a0024250804909390016027851f06ba0c740b88347011e14cc076825d038e001406882a90a6202bc083800b01c2037c01c82270472064c0c88151023a106c20b814c8057007401981aa803b12e400e8044801304942958171068e07fc0718071001206e4015802d035e09d405380bb0386011c1148147006200da029c05309560114019806b015613da02bc0ed04ba02841884053803a12fa007c033001d01261358048809b0234001404b843209b4146805100c204d416f807b01150126146807c808b011402684d5013a001c024820709a202942474049802e12e2022c0030999003e02684d4800f09bc2674005838e0de2001c003000e133c00784d509a21294002826f038e067c26b400f8006012a003c09d0007011400180050092001c02984b70416008c254826d004a12bc051848b001e021c258807700b1014e0228007000600140248023004a12bc0e7811300a60b2408c809680a712d402d80530965012625580458006001c0118005004a0124022802309d6141c0e3826f00d20172022c195008a0cdc19c831b00de05dc056826f010901160ca815701a20604022850a80930094011804909e9001e001800500e6001c03184c8808b07cc08c83c08007011402f8003000a0ad425581a508fa008c0e7811f096a01bc19c81a100ad017e03c8005008a071c001802300be065c106810f06720214137806e810b07bc276405f8046071c241826f027e017a03cc04500060014011804989ca09bc0e3805f050e13e2022c005000601e404280890a12011402483310122142a044c0250005021601284f480f30094242406d851a1432035c28d09f9019614684888083071c02f4003800a000c23f8041098e12fc0df8049066a132418681f9003602e40b4848c808b14240df84f4808312f4008c0270005001600284d3000a004426d8001001a1354240826b043201142678065002e123c26881b9013e039c1a1831b0082143a032c0050971011604e8005800a004428284c10046011427f84f30146005c24b40458a0a139c10b801b0112125a003c09b02320192002c011000a001c25b806b095e024c146826d008901ae00d84b7051a0224245400780f20014035806d000209b414680850112126c24c80c303320864178806f05ba04d40f681a103aa06dc0e4800680db0004136828d010a13dc0368494810b003405a848480d70014008806b0107128403cc01b010501ae289800101c60264006823b0912030c08c813b00e1001600280a9095100160008083001a020424984eb090613a400284e4802302c403c84d30002020c006848109a2135c0cc84d504de123c06e8011024601ac0b84079810a02c405984ff09e602dc03c8497002e130203cc26f00f102de0f785028167021401284c08127020c2454085812606940068011012602c40d28003002e01ac0d2800d04de01140598084816b0694006826f008a11ea049c133000214242858507001a121404984f48167126c24e849f012611ea058c0b109ce008c26040b18152000400684cf09da13ac27281ef090603a400884ee815b142407e84f481530004040409d804612e204ac0010019003e0398113001d018e26284bf00c6131a049c1ef01d101a603481b9013901e6034807880ef07a40cd405380a601dc091805f034e077a048c1a10672065c02bc0570301023600e8021000501d6049809909d101b6061807080af07cc08c807503f1012e01284b8800b06e40024011823207e404880110199010e0368506801b003426a804309d20034261801d001a130c00b800d09ea14240f7815b00ae0c2c0918177031e012a02bc49901c6015c0534043801a00ee01184c2801b000c006803b04de005c021808d012a081c052c1b9048d02560dc8033015200bc289408d84de005c247849b0066128414680ab003a122a021c4f709a2125410a80330a56062c27e403b801a000c021803b037200bc01184cf006613c2021c0170046124a01dc4bf00461392006c003003a010c1378003002e003426f8441087e129c266849101c600d40dc817506160c7c053800b01a6048407580ef0286052c192802f0271003600b8095001a023400b803a812b0034042408d80d60292042c26f09a2125410780448087020400184e509ba003400b8493037213bc275828b09da) (ReplayFast.packedGroup 2 0xc01981ab00160034011852b00261312007c207008a0054007848e803b005c00dc0270075005e267804d001200cc01f801709ca13c424980a30035005e00b84bc8013002400e84df002306e402a800e800f013400380230021007600e84ba800f001c273401d802e124200dc00509d1001e2708005800e)) (q (ReplayFast.packedGroup 1 0x8c25f4001802e002c04e801f00360004003800300660044006801909150036008817900321282000c001012a1214008801908f5002e00b801d001e) (ReplayFast.packedGroup 0 0x600140004003809a0022000c0170002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10657 : (runProg 5 (evenMask 217) (s10657,get4 s10657 0) p10657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h66 h67 h74 h75 h89 h105 h114 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have good : Claims4 f s10657 := ⟨⟨⟨⟨⟨Z141,(R u48 Z2254 48),Z5866,Z141⟩,⟨(R (R Z694 u10 10) u13 13),(R u119 (R u118 Z2869 118) 119),(R (R (R Z6795 u25 25) u82 82) u89 89),(R (R Z694 u10 10) u13 13)⟩,⟨(R u32 Z1219 32),Z3455,(R (R (R Z7699 u25 25) u89 89) u116 116),(R u32 Z1219 32)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z3866,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R Z2342 u105 105),Z6068,(R u69 (R u65 Z233 65) 69)⟩,⟨Z894,(R (R Z3049 u115 115) u121 121),(R (R Z6991 u25 25) u89 89),Z894⟩,⟨(R u32 Z1424 32),Z3525,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z1869 u116 116),Z5362,(R Z1869 u116 116),(R Z1869 u116 116)⟩⟩,⟨⟨Z354,(R u112 Z2434 112),(R (R Z6407 u25 25) u89 89),Z354⟩,⟨Z999,(R (R Z3153 u117 117) u121 121),(R (R (R Z7435 u13 13) u25 25) u89 89),Z999⟩,⟨(R Z1515 u89 89),Z3656,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z1977,Z5597,Z1977,Z1977⟩⟩,⟨⟨(R u75 Z545 75),Z2646,(R (R (R Z6512 u25 25) u89 89) u116 116),(R u75 Z545 75)⟩,⟨Z1100,Z3331,(R (R Z7579 u25 25) u89 89),Z1100⟩,⟨(R u96 Z1646 96),Z3773,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u41 (R u9 Z2093 9) 41),Z5749,(R u41 (R u9 Z2093 9) 41),(R u41 (R u9 Z2093 9) 41)⟩⟩⟩,⟨⟨⟨Z185,(R u112 Z2273 112),Z5871,Z185⟩,⟨(R u74 Z716 74),(R u49 Z2904 49),(R (R Z6838 u25 25) u89 89),(R u74 Z716 74)⟩,⟨(R u96 Z1244 96),Z3489,(R (R (R Z7709 u25 25) u89 89) u122 122),(R u96 Z1244 96)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z3878,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩⟩,⟨⟨Z247,(R u48 Z2352 48),(R (R (R Z6306 u13 13) u25 25) u89 89),Z247⟩,⟨Z936,Z3075,(R (R Z7107 u25 25) u89 89),Z936⟩,⟨(R u96 Z1440 96),Z3614,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z1874,Z5370,Z1874,Z1874⟩⟩,⟨⟨Z391,(R u112 Z2475 112),(R (R Z6452 u25 25) u89 89),Z391⟩,⟨(R (R Z1037 u82 82) u116 116),(R u119 Z3248 119),(R (R (R Z7442 u13 13) u25 25) u89 89),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u32 Z1532 32),Z3670,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z1992,Z5704,Z1992,Z1992⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R Z2652 u50 50) u51 51),(R (R Z6548 u98 98) u116 116),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1148,Z3352,(R (R Z7635 u25 25) u89 89),Z1148⟩,⟨(R u96 Z1651 96),Z3799,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2136,Z5782,Z2136,Z2136⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R u112 Z2285 112),Z5956,(R (R Z189 u66 66) u67 67)⟩,⟨Z774,Z2959,(R (R Z6960 u25 25) u89 89),Z774⟩,⟨Z1360,Z3500,(R (R (R Z7721 u25 25) u89 89) u116 116),Z1360⟩,⟨Z1819,Z4900,Z1819,Z1819⟩⟩,⟨⟨(R u69 Z282 69),(R u112 Z2378 112),(R (R (R Z6358 u25 25) u82 82) u89 89),(R u69 Z282 69)⟩,⟨Z967,Z3109,(R (R (R Z7122 u25 25) u89 89) u116 116),Z967⟩,⟨(R u96 Z1456 96),Z3633,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z1897 u5 5) u33 33),Z5410,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩⟩,⟨⟨Z405,(R u112 Z2480 112),(R Z6472 u116 116),Z405⟩,⟨(R (R Z1065 u5 5) u17 17),(R u48 (R u32 Z3284 32) 48),(R (R (R (R Z7512 u25 25) u82 82) u89 89) u98 98),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u32 Z1573 32),Z3759,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2025,Z5713,Z2025,Z2025⟩⟩,⟨⟨(R Z591 u10 10),(R u118 (R Z2784 u117 117) 118),(R (R Z6664 u116 116) u122 122),(R Z591 u10 10)⟩,⟨(R u119 Z1181 119),Z3388,(R (R Z7642 u25 25) u89 89),(R u119 Z1181 119)⟩,⟨(R u96 Z1657 96),Z3830,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R (R (R Z2183 u98 98) u105 105) u122 122),Z5788,(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R (R Z2183 u98 98) u105 105) u122 122)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u41 Z2312 41),(R (R Z6058 u25 25) u89 89),(R u69 (R u65 Z226 65) 69)⟩,⟨(R u112 (R u96 Z813 96) 112),(R Z3023 u51 51),(R (R Z6984 u25 25) u89 89),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u75 Z1406 75),Z3517,(R (R Z7732 u25 25) u89 89),(R u75 Z1406 75)⟩,⟨Z1834,Z5056,Z1834,Z1834⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u48 Z2405 48),(R Z6368 u82 82),(R (R Z326 u3 3) u5 5)⟩,⟨Z989,Z3121,(R (R (R (R Z7400 u13 13) u25 25) u82 82) u89 89),Z989⟩,⟨(R (R Z1489 u13 13) u25 25),Z3644,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨Z1931,Z5415,Z1931,Z1931⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R u112 Z2487 112),(R (R (R Z6496 u25 25) u89 89) u98 98),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u69 Z1071 69),(R u112 (R u96 Z3310 96) 112),(R (R (R (R Z7519 u25 25) u82 82) u89 89) u122 122),(R u69 Z1071 69)⟩,⟨(R u32 Z1628 32),Z3765,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2065 112),Z5743,(R u112 Z2065 112),(R u112 Z2065 112)⟩⟩,⟨⟨(R u69 Z652 69),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6712,(R u69 Z652 69)⟩,⟨Z1195,Z3436,(R (R (R (R Z7694 u25 25) u89 89) u98 98) u122 122),Z1195⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z3854,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u75 Z2225 75),Z5849,(R u75 Z2225 75),(R u75 Z2225 75)⟩⟩⟩⟩,⟨⟨⟨⟨Z160,(R u48 Z2259 48),Z5867,Z160⟩,⟨(R Z697 u10 10),(R u49 Z2895 49),(R (R Z6818 u25 25) u89 89),(R Z697 u10 10)⟩,⟨(R u32 Z1221 32),Z3456,(R (R (R Z7702 u25 25) u89 89) u122 122),(R u32 Z1221 32)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z3868,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R Z2343 u105 105),(R Z6080 u116 116),(R u69 (R u65 Z237 65) 69)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z3051 u115 115) u121 121),(R (R (R Z7071 u13 13) u25 25) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1426 32),Z3568,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5363,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩⟩,⟨⟨Z357,(R u48 Z2462 48),(R (R Z6408 u25 25) u89 89),Z357⟩,⟨Z1005,(R Z3155 u117 117),(R (R (R Z7436 u13 13) u25 25) u89 89),Z1005⟩,⟨(R u32 Z1520 32),Z3661,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z1978,Z5649,Z1978,Z1978⟩⟩,⟨⟨(R u75 Z548 75),Z2647,(R (R (R Z6524 u25 25) u89 89) u122 122),(R u75 Z548 75)⟩,⟨Z1101,Z3335,(R (R Z7580 u25 25) u89 89),Z1101⟩,⟨(R u96 Z1647 96),Z3774,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u41 (R u9 Z2096 9) 41),Z5750,(R u41 (R u9 Z2096 9) 41),(R u41 (R u9 Z2096 9) 41)⟩⟩⟩,⟨⟨⟨Z186,(R u112 Z2274 112),Z5872,Z186⟩,⟨Z721,(R u49 (R u41 Z2907 41) 49),(R (R Z6890 u25 25) u89 89),Z721⟩,⟨Z1307,Z3495,(R (R Z7710 u25 25) u89 89),Z1307⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z3879,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u48 Z2360 48),(R (R (R Z6307 u13 13) u25 25) u89 89),(R (R Z270 u2 2) u5 5)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z3104 u116 116) u122 122),(R (R (R Z7118 u25 25) u89 89) u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1444 96),Z3615,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z1879,Z5371,Z1879,Z1879⟩⟩,⟨⟨Z401,(R u112 Z2476 112),(R Z6456 u98 98),Z401⟩,⟨(R (R Z1041 u82 82) u116 116),(R u119 Z3252 119),(R (R (R Z7443 u13 13) u25 25) u89 89),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u32 Z1533 32),Z3703,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u119 Z2009 119),Z5706,(R u119 Z2009 119),(R u119 Z2009 119)⟩⟩,⟨⟨Z565,(R u49 Z2698 49),(R Z6568 u98 98),Z565⟩,⟨Z1151,Z3357,(R (R (R Z7637 u25 25) u89 89) u116 116),Z1151⟩,⟨(R u96 Z1654 96),Z3800,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u41 Z2138 41),Z5784,(R u41 Z2138 41),(R u41 Z2138 41)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u112 Z2286 112),(R (R Z5986 u25 25) u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u48 (R u32 Z793 32) 48),Z2962,(R (R Z6971 u25 25) u89 89),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u75 Z1394 75),Z3503,(R (R (R Z7722 u25 25) u89 89) u116 116),(R u75 Z1394 75)⟩,⟨Z1820,Z4903,Z1820,Z1820⟩⟩,⟨⟨Z288,(R u112 Z2385 112),(R (R (R Z6360 u25 25) u82 82) u89 89),Z288⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z3114,(R (R (R Z7125 u25 25) u89 89) u122 122),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1457 96),Z3639,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5411,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩⟩,⟨⟨(R u74 Z501 74),(R u112 Z2482 112),Z6488,(R u74 Z501 74)⟩,⟨(R (R Z1067 u5 5) u17 17),(R u112 (R u96 Z3300 96) 112),(R (R (R Z7513 u25 25) u82 82) u89 89),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u32 Z1577 32),Z3760,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2044 48),Z5715,(R u48 Z2044 48),(R u48 Z2044 48)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z6672 u116 116),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u119 Z1187 119),Z3395,(R (R (R Z7688 u25 25) u89 89) u98 98),(R u119 Z1187 119)⟩,⟨(R u96 Z1658 96),Z3831,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2189,Z5816,Z2189,Z2189⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z2329,(R (R Z6059 u25 25) u89 89),(R u69 (R u65 Z227 65) 69)⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R Z3046 u115 115) u121 121),(R (R (R Z6986 u25 25) u89 89) u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1414 32),Z3519,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z1843,Z5189,Z1843,Z1843⟩⟩,⟨⟨(R u69 Z328 69),(R u48 Z2408 48),(R (R Z6380 u82 82) u116 116),(R u69 Z328 69)⟩,⟨Z990,Z3131,(R (R (R Z7412 u13 13) u25 25) u89 89),Z990⟩,⟨Z1512,Z3647,Z1512,Z1512⟩,⟨(R u118 Z1958 118),Z5416,(R u118 Z1958 118),(R u118 Z1958 118)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R u49 Z2499 49),(R (R Z6500 u25 25) u89 89),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u69 Z1082 69),Z3320,(R (R (R Z7521 u25 25) u82 82) u89 89),(R u69 Z1082 69)⟩,⟨(R u32 Z1642 32),Z3767,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2067 112),Z5744,(R u112 Z2067 112),(R u112 Z2067 112)⟩⟩,⟨⟨(R u69 Z653 69),Z2840,(R (R Z6720 u25 25) u89 89),(R u69 Z653 69)⟩,⟨(R u32 Z1203 32),Z3437,(R (R (R Z7695 u25 25) u89 89) u98 98),(R u32 Z1203 32)⟩,⟨Z1765,Z3855,Z1765,Z1765⟩,⟨(R u75 Z2233 75),Z5859,(R u75 Z2233 75),(R u75 Z2233 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u48 Z2261 48),Z5869,(R (R Z164 u2 2) u3 3)⟩,⟨(R u74 Z703 74),(R u49 Z2898 49),(R (R Z6831 u25 25) u89 89),(R u74 Z703 74)⟩,⟨(R u96 Z1229 96),Z3462,(R (R Z7704 u25 25) u89 89),(R u96 Z1229 96)⟩,⟨Z1796,Z3870,Z1796,Z1796⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R Z2344 u105 105),(R (R Z6126 u25 25) u89 89),(R u69 (R u65 Z238 65) 69)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3052,(R (R (R Z7084 u25 25) u82 82) u89 89),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1431 32),Z3589,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z1871,Z5368,Z1871,Z1871⟩⟩,⟨⟨Z360,(R u48 Z2465 48),Z6448,Z360⟩,⟨Z1021,(R Z3184 u54 54),(R (R (R (R Z7438 u13 13) u25 25) u89 89) u116 116),Z1021⟩,⟨(R u32 Z1530 32),Z3665,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z1988,Z5671,Z1988,Z1988⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z2648,(R (R Z6528 u25 25) u89 89),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u118 Z1131 118),Z3337,(R (R (R Z7633 u25 25) u89 89) u98 98),(R u118 Z1131 118)⟩,⟨(R u96 Z1649 96),Z3793,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u41 (R u9 Z2102 9) 41),Z5751,(R u41 (R u9 Z2102 9) 41),(R u41 (R u9 Z2102 9) 41)⟩⟩⟩,⟨⟨⟨Z187,(R u112 Z2275 112),(R Z5930 u116 116),Z187⟩,⟨(R (R Z746 u11 11) u13 13),(R u49 (R u41 Z2910 41) 49),(R (R (R Z6935 u13 13) u25 25) u89 89),(R (R Z746 u11 11) u13 13)⟩,⟨(R (R Z1330 u10 10) u25 25),Z3496,(R (R Z7711 u25 25) u89 89),(R (R Z1330 u10 10) u25 25)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z3881,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R u48 Z2364 48),(R (R (R Z6308 u13 13) u25 25) u89 89),(R (R Z272 u2 2) u5 5)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3107,(R (R Z7119 u25 25) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1445 96),Z3619,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5372,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩⟩,⟨⟨Z403,(R u112 Z2478 112),Z6460,Z403⟩,⟨Z1042,Z3264,(R (R (R Z7490 u25 25) u82 82) u89 89),Z1042⟩,⟨(R u32 Z1535 32),Z3704,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u119 Z2015 119),Z5707,(R u119 Z2015 119),(R u119 Z2015 119)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),(R u49 Z2699 49),Z6600,(R (R Z588 u10 10) u11 11)⟩,⟨Z1160,Z3359,(R (R (R Z7640 u25 25) u89 89) u122 122),Z1160⟩,⟨(R u96 Z1655 96),Z3823,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u41 Z2141 41),Z5785,(R u41 Z2141 41),(R u41 Z2141 41)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u112 Z2287 112),(R Z6008 u116 116),(R u69 (R u65 Z221 65) 69)⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z2970 u50 50),(R (R (R Z6982 u25 25) u89 89) u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u75 Z1396 75),Z3505,(R (R (R Z7730 u25 25) u89 89) u122 122),(R u75 Z1396 75)⟩,⟨Z1821,Z5001,Z1821,Z1821⟩⟩,⟨⟨Z289,(R u112 Z2387 112),(R (R Z6362 u82 82) u98 98),Z289⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z3115,(R (R Z7126 u25 25) u89 89),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1458 96),Z3641,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z1924,Z5413,Z1924,Z1924⟩⟩,⟨⟨(R u74 Z504 74),(R u112 Z2484 112),Z6492,(R u74 Z504 74)⟩,⟨(R (R Z1068 u5 5) u17 17),(R u112 (R u96 Z3306 96) 112),(R (R (R Z7514 u25 25) u82 82) u89 89),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u32 Z1578 32),Z3763,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2047 48),Z5716,(R u48 Z2047 48),(R u48 Z2047 48)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z6704 u122 122),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u119 Z1192 119),Z3433,(R (R (R Z7689 u25 25) u89 89) u98 98),(R u119 Z1192 119)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z3842,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u41 Z2203 41),Z5845,(R u41 Z2203 41),(R u41 Z2203 41)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z2335,(R Z6062 u98 98),(R u69 (R u65 Z231 65) 69)⟩,⟨(R u112 (R u96 Z822 96) 112),(R (R Z3047 u115 115) u121 121),(R (R (R Z6989 u25 25) u89 89) u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1418 32),Z3521,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z1853,Z5192,Z1853,Z1853⟩⟩,⟨⟨(R u69 Z330 69),(R u112 Z2428 112),(R Z6400 u82 82),(R u69 Z330 69)⟩,⟨Z992,Z3134,(R (R (R Z7423 u13 13) u25 25) u89 89),Z992⟩,⟨(R Z1513 u89 89),Z3649,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u118 Z1960 118),Z5417,(R u118 Z1960 118),(R u118 Z1960 118)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z6502 u25 25) u89 89),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1095,Z3326,(R (R Z7567 u25 25) u89 89),Z1095⟩,⟨(R u96 Z1643 96),Z3769,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2073 112),Z5747,(R u112 Z2073 112),(R u112 Z2073 112)⟩⟩,⟨⟨(R u69 Z659 69),(R (R Z2861 u54 54) u55 55),(R (R Z6737 u25 25) u89 89),(R u69 Z659 69)⟩,⟨(R u32 Z1210 32),Z3439,(R (R (R Z7696 u25 25) u89 89) u98 98),(R u32 Z1210 32)⟩,⟨Z1770,Z3859,Z1770,Z1770⟩,⟨(R u75 Z2235 75),Z5864,(R u75 Z2235 75),(R u75 Z2235 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u112 Z2269 112),Z5870,(R (R Z165 u2 2) u3 3)⟩,⟨Z705,(R u49 (R u41 Z2901 41) 49),(R (R (R Z6836 u25 25) u89 89) u122 122),Z705⟩,⟨(R u96 Z1232 96),Z3488,(R (R (R Z7706 u25 25) u89 89) u116 116),(R u96 Z1232 96)⟩,⟨(R (R Z1812 u97 97) u115 115),Z3875,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u48 Z2350 48),(R (R (R Z6305 u13 13) u25 25) u89 89),(R u69 (R u65 Z239 65) 69)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3054,(R (R Z7096 u25 25) u89 89),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1432 32),Z3613,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z1873,Z5369,Z1873,Z1873⟩⟩,⟨⟨Z378,(R u48 Z2471 48),(R (R Z6450 u25 25) u89 89),Z378⟩,⟨Z1023,Z3211,(R (R (R (R Z7441 u13 13) u25 25) u89 89) u122 122),Z1023⟩,⟨(R u32 Z1531 32),Z3668,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z1990,Z5692,Z1990,Z1990⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R Z2651 u50 50) u51 51),(R (R Z6532 u25 25) u89 89),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R Z1142 u82 82),Z3339,(R (R Z7634 u25 25) u89 89),(R Z1142 u82 82)⟩,⟨(R u96 Z1650 96),Z3794,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u41 (R Z2104 u33 33) 41),Z5781,(R u41 (R Z2104 u33 33) 41),(R u41 (R Z2104 u33 33) 41)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u112 Z2279 112),(R Z5942 u122 122),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z749 u11 11),Z2958,(R (R (R Z6948 u25 25) u82 82) u89 89),(R Z749 u11 11)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z3498,(R (R (R (R Z7720 u25 25) u89 89) u116 116) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨Z1818,Z4804,Z1818,Z1818⟩⟩,⟨⟨(R u69 Z281 69),(R u112 Z2375 112),(R Z6320 u13 13),(R u69 Z281 69)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3108,(R (R Z7120 u25 25) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1450 96),Z3632,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z1896 u5 5) u33 33),Z5381,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩⟩,⟨⟨Z404,(R u112 Z2479 112),Z6464,Z404⟩,⟨Z1044,(R u48 (R u32 Z3283 32) 48),(R (R (R Z7501 u25 25) u82 82) u89 89),Z1044⟩,⟨(R u96 Z1556 96),Z3756,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u119 Z2022 119),Z5712,(R u119 Z2022 119),(R u119 Z2022 119)⟩⟩,⟨⟨(R Z590 u11 11),(R u49 Z2700 49),(R Z6608 u116 116),(R Z590 u11 11)⟩,⟨Z1162,Z3378,(R (R Z7641 u25 25) u89 89),Z1162⟩,⟨(R u96 Z1656 96),Z3829,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u41 Z2144 41),Z5787,(R u41 Z2144 41),(R u41 Z2144 41)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z2295,(R (R Z6057 u25 25) u89 89),(R u69 (R u65 Z225 65) 69)⟩,⟨(R u48 (R u32 Z797 32) 48),Z3009,(R (R Z6983 u25 25) u89 89),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u75 Z1403 75),Z3506,(R (R (R Z7731 u25 25) u89 89) u122 122),(R u75 Z1403 75)⟩,⟨Z1822,Z5053,Z1822,Z1822⟩⟩,⟨⟨Z300,(R u112 Z2389 112),(R (R Z6364 u82 82) u98 98),Z300⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z3120,(R (R Z7127 u25 25) u89 89),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1466,Z3642,Z1466,Z1466⟩,⟨Z1925,Z5414,Z1925,Z1925⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R u112 Z2485 112),(R (R (R Z6494 u25 25) u89 89) u98 98),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1070,(R u112 (R u96 Z3309 96) 112),(R (R (R (R Z7516 u25 25) u82 82) u89 89) u116 116),Z1070⟩,⟨(R u96 Z1606 96),Z3764,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2050 48),Z5733,(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩,⟨⟨(R u69 Z646 69),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z6708 u122 122),(R u69 Z646 69)⟩,⟨(R u119 Z1193 119),Z3434,(R (R (R (R Z7691 u25 25) u89 89) u98 98) u116 116),(R u119 Z1193 119)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z3848,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u75 Z2224 75),Z5846,(R u75 Z2224 75),(R u75 Z2224 75)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z2341,(R Z6064 u98 98),(R u69 (R u65 Z232 65) 69)⟩,⟨(R u112 (R u96 Z823 96) 112),(R Z3048 u121 121),(R (R Z6990 u25 25) u89 89),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1420 32),Z3524,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5309,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩⟩,⟨⟨(R u69 Z342 69),(R u112 Z2431 112),(R (R Z6405 u25 25) u89 89),(R u69 Z342 69)⟩,⟨Z993,(R (R Z3152 u117 117) u121 121),(R (R (R (R Z7434 u13 13) u25 25) u89 89) u98 98),Z993⟩,⟨(R Z1514 u89 89),Z3651,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R Z1972 u98 98),Z5508,(R Z1972 u98 98),(R Z1972 u98 98)⟩⟩,⟨⟨(R u75 Z544 75),Z2645,(R (R Z6504 u25 25) u89 89),(R u75 Z544 75)⟩,⟨Z1096,Z3328,(R (R (R Z7578 u25 25) u89 89) u98 98),Z1096⟩,⟨(R u96 Z1644 96),Z3771,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u41 (R u9 Z2090 9) 41),Z5748,(R u41 (R u9 Z2090 9) 41),(R u41 (R u9 Z2090 9) 41)⟩⟩,⟨⟨(R Z667 u73 73),(R (R Z2864 u54 54) u55 55),(R (R (R Z6782 u13 13) u25 25) u89 89),(R Z667 u73 73)⟩,⟨(R u32 Z1218 32),Z3452,(R (R Z7697 u25 25) u89 89),(R u32 Z1218 32)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z3861,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2248 48),Z5865,(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10657 ok10657)
