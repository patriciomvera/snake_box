import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s40275 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326247) (lf 8781451897892126474254) (lf 90117)) (node (lf 34637770711055) (lf 1080976068271767587) (lf 34637770711055) (lf 34637770711055)) (node (lf 12101532535098593321028) (lf 7896134300734210031662) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1621361844068098120) (lf 1157552659529269298) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113809185431687) (lf 3424599) (lf 891797395863027738) (lf 113809185431687)) (node (lf 103915996995749) (lf 9150368766067990708240) (lf 103915996995749) (lf 103915996995749)) (node (lf 16174948553) (lf 9371864833728054919240) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 107761535320076) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10404369013426366930954) (lf 3342715) (lf 9224254833649393369126) (lf 10404369013426366930954)) (node (lf 67623924949019) (lf 9297996768450533867548) (lf 67623924949019) (lf 67623924949019)) (node (lf 1777753) (lf 11006148641) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 108864805060676) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 810742502202318980) (lf 1080956277062393896) (lf 9224444001326417690692) (lf 810742502202318980)) (node (lf 2105535) (lf 7600842277067709333544) (lf 2105535) (lf 2105535)) (node (lf 6376054863) (lf 1157540562485264398) (lf 6376054863) (lf 6376054863)) (node (lf 9445881518900173848766) (lf 7231871351402665394188) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 9076689875064563744782) (lf 13221798021)) (node (lf 131404458746023) (lf 1144027563506122787) (lf 131404458746023) (lf 131404458746023)) (node (lf 1687756) (lf 7822320306140008218676) (lf 1687756) (lf 1687756)) (node (lf 9150666052579048063176) (lf 1157555959272161348) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 114910844559503) (lf 3260771) (lf 9002758795676143108132) (lf 114910844559503)) (node (lf 65424633258023) (lf 9372080975723843518480) (lf 65424633258023) (lf 65424633258023)) (node (lf 51132995625029) (lf 9298239987019668127816) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675407238955171892) (lf 127552879132686) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 10537361549) (lf 783705503086960656) (lf 1098969576329019430) (lf 10537361549)) (node (lf 4094124061) (lf 8043537107742221467678) (lf 4094124061) (lf 4094124061)) (node (lf 16711885013) (lf 1319020) (lf 16711885013) (lf 16711885013)) (node (lf 1702429936701104186) (lf 14093746258) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 127005875364007) (lf 1080958476085649452) (lf 9224471024023693590598) (lf 127005875364007)) (node (lf 46734412161093) (lf 8043618178033072422952) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 1157522971104264218) (lf 778329) (lf 778329)) (node (lf 3260675) (lf 7305793435686459179020) (lf 3260675) (lf 3260675)))) (node (node (node (lf 42334217707533) (lf 3522881) (lf 9224470993237368012814) (lf 42334217707533)) (node (lf 11879702673) (lf 1144034160575987779) (lf 11879702673) (lf 11879702673)) (node (lf 61029271330887) (lf 9298086854736732602422) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826572574767) (lf 141301337915474) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 116558702772356) (lf 3309935) (lf 9076680879959936892964) (lf 116558702772356)) (node (lf 16577388723) (lf 6641539521041959993372) (lf 16577388723) (lf 16577388723)) (node (lf 134704738771141) (lf 9372026966613175435342) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 135250265948186) (lf 2023543) (lf 2023543))) (node (node (lf 12819095695) (lf 981868287690563608) (lf 9076689894855773044786) (lf 12819095695)) (node (lf 16980091053) (lf 8043600158137004769310) (lf 16980091053) (lf 16980091053)) (node (lf 14967070931) (lf 1157515273583230988) (lf 14967070931) (lf 14967070931)) (node (lf 68727329366109) (lf 137454926381166) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101716168335525) (lf 1080959575597277230) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276964864197) (lf 9150548923247225389096) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1777873) (lf 1157532867380150308) (lf 1777873) (lf 1777873)) (node (lf 3440913) (lf 6051225688587089690638) (lf 3440913) (lf 3440913)))) (node (node (node (lf 918828892453707908) (lf 3457353) (lf 8781397861293667696666) (lf 918828892453707908)) (node (lf 102266796671155) (lf 6641539514444890226704) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465225) (lf 7896134307331279798330) (lf 5436465225) (lf 5436465225)) (node (lf 1144046262788341966) (lf 137449758998636) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117659959279768) (lf 3277175) (lf 9076843009546522525732) (lf 117659959279768)) (node (lf 12416639157) (lf 6862972507520915324956) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 9150666044325327929434) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805189939383) (lf 115459861659686) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 900806791725080606) (lf 9002902928456405270596) (lf 1351717)) (node (lf 12819292335) (lf 8043699237328807100446) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 1157562552583929868) (lf 8389369885) (lf 8389369885)) (node (lf 69827243663455) (lf 6567734521552385032204) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1523886) (lf 1116992771199623222) (lf 1523886) (lf 1523886)) (node (lf 127007083520135) (lf 9372026947921477763116) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040927463) (lf 1044926383820439590) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 9076536752677232869390) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1161964990027087876) (lf 3506473) (lf 7748515294555805351950) (lf 1161964990027087876)) (node (lf 11142328842871013425166) (lf 1135019264605519939) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 128107132035271) (lf 9371873826633658515502) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 1157559256599134258) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113811198828687) (lf 3539291) (lf 8560235090792355086362) (lf 113811198828687)) (node (lf 134702322573477) (lf 9371765723749927010320) (lf 134702322573477) (lf 134702322573477)) (node (lf 50033618231379) (lf 9298086864632337252424) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731804336) (lf 9396125708) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 120409073885339) (lf 3506557) (lf 9002902911963730853926) (lf 120409073885339)) (node (lf 12685107355) (lf 8043699236229295472668) (lf 12685107355) (lf 12685107355)) (node (lf 5973401625) (lf 17248337958) (lf 5973401625) (lf 5973401625)) (node (lf 136905641107641) (lf 130855037943876) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1026919682631049348) (lf 1144006672785104936) (lf 945864780647383110) (lf 1026919682631049348)) (node (lf 2105533) (lf 9150368779262130241576) (lf 2105533) (lf 2105533)) (node (lf 6375989279) (lf 88520216379406) (lf 6375989279) (lf 6375989279)) (node (lf 1056889) (lf 747674511205515276) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1368199) (lf 3359031) (lf 8781596013080202592270) (lf 1368199)) (node (lf 3288719405) (lf 981902372551442467) (lf 3288719405) (lf 3288719405)) (node (lf 59929625468997) (lf 9372026952319524274228) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150666052579047833768) (lf 1126007669787672644) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 936845490254913676) (lf 3211625) (lf 7305712384087305895972) (lf 936845490254913676)) (node (lf 11437512784544570728498) (lf 6862900447727854010392) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 102762974726248130400632900) (lf 9372081006510169096264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205973) (lf 135249460641806) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14832345229) (lf 927820693310562320) (lf 9224443984833743274022) (lf 14832345229)) (node (lf 8389107765) (lf 6862972508620426952734) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 16375513121) (lf 16711884953) (lf 16711884953)) (node (lf 140204578660539) (lf 137453047332946) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1035923583082487942) (lf 1144008871808360492) (lf 9076843034835289964626) (lf 1035923583082487942)) (node (lf 11953832472922519257092) (lf 7600959370658021179432) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1056857) (lf 1157552657918656538) (lf 1056857) (lf 1056857)) (node (lf 3326211) (lf 9076680866765797359628) (lf 3326211) (lf 3326211)))) (node (node (node (lf 95117487743109) (lf 3260741) (lf 7231862351899992031258) (lf 95117487743109)) (node (lf 16174686381) (lf 1135039055815114819) (lf 16174686381) (lf 16174686381)) (node (lf 16040730831) (lf 9298122883533751631926) (lf 16040730831) (lf 16040730831)) (node (lf 1648386740367253550) (lf 1157562557281550418) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 10671562887) (lf 3441009) (lf 891802893421166628) (lf 10671562887)) (node (lf 9076653869361651925158) (lf 7600770212876601507868) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804037) (lf 9150566961834990714964) (lf 14832804037) (lf 14832804037)) (node (lf 69826975031351) (lf 107763145932836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1318945) (lf 927827290380066844) (lf 9002956961756329164850) (lf 1318945)) (node (lf 4228341791) (lf 7527109338470707314718) (lf 4228341791) (lf 4228341791)) (node (lf 14698569883) (lf 801729253753634828) (lf 14698569883) (lf 14698569883)) (node (lf 114852675792886373586534460) (lf 6051171644292049518604) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 128105521160357) (lf 1144009971319816227) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276964839556) (lf 9150666016837537234984) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1712289) (lf 141298250907684) (lf 1712289) (lf 1712289)) (node (lf 3375385) (lf 7748326143371455447054) (lf 3375385) (lf 3375385)))) (node (node (node (lf 43431850270731) (lf 3359055) (lf 7305712378589747757082) (lf 43431850270731)) (node (lf 1482805) (lf 7600770206279531741200) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 8043744288718243676218) (lf 7583965261) (lf 7583965261)) (node (lf 1144045712428351662) (lf 1126030759531855982) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1261056277933719577) (lf 3424633) (lf 9224471005331995918372) (lf 1261056277933719577)) (node (lf 12416622761) (lf 8043591149838238384156) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 9298276037806919712880) (lf 14564384967) (lf 14564384967)) (node (lf 1117028512710705334) (lf 134151559610406) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10773132748219717271556) (lf 963857187447529502) (lf 945863681135755332) (lf 10773132748219717271556)) (node (lf 17114325167) (lf 8855364983772758523934) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 747675606019481614) (lf 14832853149) (lf 14832853149)) (node (lf 115457138711704186634747966) (lf 8559982881516640485388) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 59926403915789) (lf 981886979388424227) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023044231) (lf 7379517380278345973806) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577847527) (lf 1157555957258895398) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 7305658328797149446158) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 2483134469) (lf 3359023) (lf 9002893891570336563214) (lf 2483134469)) (node (lf 16040468655) (lf 963883575726948387) (lf 16040468655) (lf 16040468655)) (node (lf 8560262142083443769540) (lf 9371909855430677545006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 891820487016497220) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927837191354318991) (lf 3440993) (lf 9076743924857162055706) (lf 927837191354318991)) (node (lf 12685058213) (lf 9150485859658302554128) (lf 12685058213) (lf 12685058213)) (node (lf 1522266157846519874) (lf 8043744296414825070664) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 2007157) (lf 137448349712396) (lf 2007157) (lf 2007157))) (node (node (lf 981886983952629915) (lf 3408255) (lf 9002956955159259398182) (lf 981886983952629915)) (node (lf 16845889723) (lf 8043744272225569259548) (lf 16845889723) (lf 16845889723)) (node (lf 8120901705) (lf 17248583748) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302006923448) (lf 115462009143366) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1324083581899038754) (lf 918828887084204067) (lf 9224317901636362715206) (lf 1324083581899038754)) (node (lf 1450145) (lf 7379517376979811090472) (lf 1450145) (lf 1450145)) (node (lf 17114587355) (lf 1098966829294845966) (lf 17114587355) (lf 17114587355)) (node (lf 2105593) (lf 9224119711366920847372) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1812045835) (lf 3522871) (lf 1044913186124136462) (lf 1812045835)) (node (lf 3288703017) (lf 1144031961552699459) (lf 3288703017) (lf 3288703017)) (node (lf 14027432077) (lf 8855337975369133785142) (lf 14027432077) (lf 14027432077)) (node (lf 62129722466349) (lf 108862456561734) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12147957893) (lf 3244397) (lf 9002812838871671652388) (lf 12147957893)) (node (lf 135802102669491) (lf 8043618169236979400728) (lf 135802102669491) (lf 135802102669491)) (node (lf 119311307530437) (lf 9298276018015710412876) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461493) (lf 97866870046746) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 34636696870927) (lf 981863889644052496) (lf 7748515314347014651954) (lf 34636696870927)) (node (lf 12685107381) (lf 8043564129339985739806) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 16510099574) (lf 52232909905947) (lf 52232909905947)) (node (lf 138555311210682) (lf 135255500439656) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 26940786663461) (lf 918829986596020270) (lf 9076870056433054236754) (lf 26940786663461)) (node (lf 125907840344261) (lf 9371846801737359360040) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827033) (lf 1157559254988521498) (lf 1827033) (lf 1827033)) (node (lf 3482023) (lf 9002902897670079692812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112711552868493) (lf 3211591) (lf 9002749782979330211866) (lf 112711552868493)) (node (lf 1466419) (lf 1144052852273938499) (lf 1466419) (lf 1466419)) (node (lf 13893165199) (lf 9372062982216054931510) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058063) (lf 1157560359734657128) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14429659271) (lf 3539313) (lf 9224263839749136498724) (lf 14429659271)) (node (lf 3825655833) (lf 8855148809891132719132) (lf 3825655833) (lf 3825655833)) (node (lf 48934106587207) (lf 9372062998708729348180) (lf 48934106587207) (lf 48934106587207)) (node (lf 1684415537855774774) (lf 11006738468) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 270353) (lf 1080949679992365084) (lf 1098976173398786098) (lf 270353)) (node (lf 8523341879) (lf 8043618172535514284062) (lf 8523341879) (lf 8523341879)) (node (lf 6241869909) (lf 1157552656979132428) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606975676) (lf 7305550241306580729868) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1044936279962468516) (lf 981883680853491747) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12027664488512367419458) (lf 9372062974519473537064) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1884388) (lf 1125990077601628196) (lf 1884388) (lf 1884388)) (node (lf 3490073) (lf 6125057700878335901710) (lf 3490073) (lf 3490073)))) (node (node (node (lf 25840603750411) (lf 3195219) (lf 7305793443383040573466) (lf 25840603750411)) (node (lf 64325255864357) (lf 9150296708473952649232) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583965201) (lf 8855419042361449857082) (lf 7583965201) (lf 7583965201)) (node (lf 62129856946225) (lf 1157562559563251828) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14564139161) (lf 3539321) (lf 801732000385220646) (lf 14564139161)) (node (lf 16711622825) (lf 9371765730346996776988) (lf 16711622825) (lf 16711622825)) (node (lf 14967038163) (lf 88520216551438) (lf 14967038163) (lf 14967038163)) (node (lf 66528440393817) (lf 108863597101106) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 125905692598437) (lf 1080950779504255006) (lf 9224317900536851087428) (lf 125905692598437)) (node (lf 1056831) (lf 8043744273325080887326) (lf 1056831) (lf 1056831)) (node (lf 16980353229) (lf 801718802353233934) (lf 16980353229) (lf 16980353229)) (node (lf 140204578889967) (lf 6125057699778824273932) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11879686285) (lf 918844280247222307) (lf 11879686285) (lf 11879686285)) (node (lf 1035945575462789254) (lf 7600896323561772761134) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781927) (lf 1157560355305472038) (lf 16577781927) (lf 16577781927)) (node (lf 3260709) (lf 9002758783581515202574) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 11074117765) (lf 3506479) (lf 8560181040999756775438) (lf 11074117765)) (node (lf 16040452263) (lf 1080977167783411779) (lf 16040452263) (lf 16040452263)) (node (lf 1044953874766045382) (lf 9372062977818008420398) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136905372803273) (lf 1157540566109143108) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072140) (lf 3539297) (lf 7305658340891777351716) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 9371873810140984098832) (lf 1499191) (lf 1499191)) (node (lf 14631469267) (lf 9371909869724328706120) (lf 14631469267) (lf 14631469267)) (node (lf 68727329169461) (lf 97866064740366) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 33537051025421) (lf 3539327) (lf 9003056034351061729318) (lf 33537051025421)) (node (lf 9224227824150620029082) (lf 9371927859933582409756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384969) (lf 17248698450) (lf 14564384969) (lf 14564384969)) (node (lf 69827377979451) (lf 134153707094086) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 96218610196615) (lf 954857684640038947) (lf 1107994367904022598) (lf 96218610196615)) (node (lf 565315) (lf 9150404808059149271080) (lf 565315) (lf 565315)) (node (lf 14967038111) (lf 1157560353694859278) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 801717706734059532) (lf 3195139) (lf 3195139)))) (node (node (node (lf 24740152582155) (lf 3408193) (lf 1107963581578444814) (lf 24740152582155)) (node (lf 7583703081) (lf 1117012562409111619) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989720716) (lf 7822347328837284118582) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1639371844329504812) (lf 1157560357452955718) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 14295474309) (lf 3211631) (lf 8560172045895129923620) (lf 14295474309)) (node (lf 12819292339) (lf 9372026936926361485336) (lf 12819292339) (lf 12819292339)) (node (lf 14832804051) (lf 9150548944137946316878) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982617780) (lf 127553684439066) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10671579279) (lf 1143993478645309456) (lf 8560181060790966075442) (lf 10671579279)) (node (lf 12685058221) (lf 9371729702649489375262) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 16778272890) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084829) (lf 16509747308) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10920724719606218145828) (lf 963865983540813870) (lf 1108013059601694824) (lf 10920724719606218145828)) (node (lf 125907571875973) (lf 9150512894450206359592) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810649) (lf 747687706754334756) (lf 1810649) (lf 1810649)) (node (lf 3244301) (lf 9002956940865608237068) (lf 3244301) (lf 3244301)))) (node (node (node (lf 774704907479523460) (lf 3342663) (lf 7305658335394219212826) (lf 774704907479523460)) (node (lf 1378133375302656034) (lf 8043483056850111528976) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 122609439662223) (lf 8855337977568157040698) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773452495) (lf 134151224066156) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429905055) (lf 3309941) (lf 9224317882944665042980) (lf 14429905055)) (node (lf 8120639541) (lf 8043537106642709839900) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 9150666042126304673878) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775308983) (lf 137449960325156) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1319057) (lf 1144000075715338268) (lf 7748524331441874059332) (lf 1319057)) (node (lf 12819325111) (lf 9371783745845017919518) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 1157555955514064908) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 9076437672385918910476) (lf 2089087) (lf 2089087))) (node (node (lf 12483674284) (lf 927841584031490102) (lf 12483674284) (lf 12483674284)) (node (lf 118211393167559) (lf 9371864818334892130348) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 1157532867514368038) (lf 16443547845) (lf 16443547845)) (node (lf 3277083) (lf 7748371179367729233934) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9961593105863934074890) (lf 3342675) (lf 8781532969282489057306) (lf 9961593105863934074890)) (node (lf 11363716799950966136868) (lf 7379472327789397770256) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027448465) (lf 9150666026733141884986) (lf 14027448465) (lf 14027448465)) (node (lf 62129722695729) (lf 84671790792716) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 50029859676187) (lf 3219847) (lf 7748515307749944885286) (lf 50029859676187)) (node (lf 67624059232307) (lf 7896044218846057807900) (lf 67624059232307) (lf 67624059232307)) (node (lf 135804653068487) (lf 17248124940) (lf 135804653068487) (lf 135804653068487)) (node (lf 113643749955257345633878072) (lf 130853829984306) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 99517413499013) (lf 774711499381112872) (lf 9224416979728653418564) (lf 99517413499013)) (node (lf 1564861) (lf 9371927861033094037534) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 1157532865903755278) (lf 6376087639) (lf 6376087639)) (node (lf 9445881521099734106334) (lf 8781388846397831544844) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 103915460010125) (lf 1117002666804314147) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166964805) (lf 7600959373956556062766) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 891810593559330866) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 7305712371992677990414) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3375401) (lf 9002812826777043746830) (lf 548869)) (node (lf 61026049777679) (lf 1080976068271767619) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 8855364992568851546158) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621361844068098088) (lf 97867340283954) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113811198713999) (lf 3473751) (lf 8781541976481743814682) (lf 113811198713999)) (node (lf 12685058227) (lf 9371729694952907980816) (lf 12685058227) (lf 12685058227)) (node (lf 14027399313) (lf 7896134315027861192776) (lf 14027399313) (lf 14027399313)) (node (lf 132507192074417) (lf 108861046964236) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10404369013426501148682) (lf 3391869) (lf 7748524314949199642662) (lf 10404369013426501148682)) (node (lf 11584834534455804051482) (lf 9371783744745506291740) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973401685) (lf 11007172644) (lf 5973401685) (lf 5973401685)) (node (lf 136905775456441) (lf 115461874925636) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1026919682631073957) (lf 1116985074618007587) (lf 9076897070334237114436) (lf 1026919682631073957)) (node (lf 1548473) (lf 7895990182247599030312) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 1044923633766301710) (lf 8523604055) (lf 8523604055)) (node (lf 2105473) (lf 7305658327697637818380) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1171591) (lf 3326259) (lf 9224263827654508593166) (lf 1171591)) (node (lf 131403384938639) (lf 1144027563506122819) (lf 131403384938639) (lf 131403384938639)) (node (lf 1786060) (lf 9371864822732938641460) (lf 1786060) (lf 1786060)) (node (lf 9150666052579048063144) (lf 1157559257807093828) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 792721505079378060) (lf 3309923) (lf 9076545771971115532324) (lf 792721505079378060)) (node (lf 65425170161703) (lf 5829873772398985314328) (lf 65425170161703) (lf 65425170161703)) (node (lf 64327135158341) (lf 9372026963314640552008) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 9530343438) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12684861595) (lf 783705504496336912) (lf 1107976775717978150) (lf 12684861595)) (node (lf 8389107771) (lf 9150341752166807830558) (lf 8389107771) (lf 8389107771)) (node (lf 14564368537) (lf 2105452) (lf 14564368537) (lf 14564368537)) (node (lf 1702428837122097210) (lf 130855977467986) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 127005338427527) (lf 1116987273641484332) (lf 1044950569519480914) (lf 127005338427527)) (node (lf 42336097181701) (lf 8855274917277769089064) (lf 42336097181701) (lf 42336097181701)) (node (lf 778321) (lf 882794047985975322) (lf 778321) (lf 778321)) (node (lf 3285391) (lf 7748515293456293724172) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217805837) (lf 3547567) (lf 9224480000436622770190) (lf 42334217805837)) (node (lf 16174686383) (lf 1117024657037197347) (lf 16174686383) (lf 16174686383)) (node (lf 61028197523471) (lf 9371900852629469298742) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856700463) (lf 1157555960211685458) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 116560313417880) (lf 3342703) (lf 9224254832549881741348) (lf 116560313417880)) (node (lf 12819292327) (lf 6715326497336932417564) (lf 12819292327) (lf 12819292327)) (node (lf 14564368581) (lf 9298276019115222040654) (lf 14564368581) (lf 14564368581)) (node (lf 69827109511255) (lf 137449289236506) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14966579343) (lf 711654507528044572) (lf 9224263847445717893170) (lf 14966579343)) (node (lf 16980091037) (lf 9150404802561591132190) (lf 16980091037) (lf 16980091037)) (node (lf 16846151899) (lf 747674506507853836) (lf 16846151899) (lf 16846151899)) (node (lf 68727329366077) (lf 135256305746036) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104447402149) (lf 1116988373153112110) (lf 128104447402149) (lf 128104447402149)) (node (lf 954875284611965060) (lf 9371909852132142661672) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 2105561) (lf 1157533966891794468) (lf 2105561) (lf 2105561)) (node (lf 3457297) (lf 6125012664882062114830) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7527046286980976582788) (lf 3490121) (lf 9002758790178584969242) (lf 7527046286980976582788)) (node (lf 12215287987) (lf 6715326490739862650896) (lf 12215287987) (lf 12215287987)) (node (lf 7583965263) (lf 8043708259921224646714) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788341934) (lf 141304022384748) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117659959230598) (lf 3342711) (lf 9224416962136467374116) (lf 117659959230598)) (node (lf 12416639145) (lf 7895990175650529263644) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 9298239996915272777818) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371723990) (lf 127554489745446) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 29139809902597) (lf 927828389891694622) (lf 9076689904751377694788) (lf 29139809902597)) (node (lf 12819292319) (lf 9371864810638310735902) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 725164211931660302) (lf 14832853205) (lf 14832853205)) (node (lf 69827243663423) (lf 7231817308207136849932) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1417261) (lf 1135007169977540662) (lf 1417261) (lf 1417261)) (node (lf 127008023109831) (lf 9298276000423524368428) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 1157552658723962918) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 9224110705267177717774) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3522857) (lf 8560172033800502018062) (lf 1106053)) (node (lf 11142328850567662002190) (lf 1144026463994478627) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 128107668906183) (lf 9371900848231422787630) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789404841) (lf 1157560356110778418) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 783713206245908614) (lf 3318163) (lf 945840591391571994) (lf 783713206245908614)) (node (lf 16443154611) (lf 8043618164838932889616) (lf 16443154611) (lf 16443154611)) (node (lf 12470404365078758056002) (lf 9371873840927309676616) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 1153054011731607728) (lf 130851279847436) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 120409073901723) (lf 3539325) (lf 9224263840848648126502) (lf 120409073901723)) (node (lf 16845873339) (lf 9371864809538799108124) (lf 16845873339) (lf 16845873339)) (node (lf 5973385289) (lf 11946696754) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302812360920) (lf 134153572876356) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1368103) (lf 783720897659125804) (lf 8781596043866528170054) (lf 1368103)) (node (lf 1515697) (lf 9297942731852075089960) (lf 1515697) (lf 1515697)) (node (lf 8523603999) (lf 141296774512654) (lf 8523603999) (lf 8523603999)) (node (lf 1056881) (lf 8781397853597086302220) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1630343) (lf 3408183) (lf 9002956941965119864846) (lf 1630343)) (node (lf 3288719401) (lf 981902372551442499) (lf 3288719401) (lf 3288719401)) (node (lf 59928551661581) (lf 7379535399074901999670) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052578913616040) (lf 1157562556342026308) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10537345157) (lf 3309929) (lf 7748434241857140441124) (lf 10537345157)) (node (lf 11437512784544570728486) (lf 8043492068447412797464) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 12544200349672429731908) (lf 9371900864724097204300) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641205941) (lf 137448483930126) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14832607389) (lf 954842291477438480) (lf 9076897053841562697766) (lf 14832607389)) (node (lf 4094009373) (lf 7379481342685233922078) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 16375881844) (lf 1794139) (lf 1794139)) (node (lf 139654890217690) (lf 15570141288) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 1035927981128999046) (lf 819750794189783086) (lf 1108000964973789266) (lf 1035927981128999046)) (node (lf 11953868501719538221060) (lf 7896107275837910876200) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 729121) (lf 141297579819034) (lf 729121) (lf 729121)) (node (lf 3350935) (lf 9224254819355742208012) (lf 3350935) (lf 3350935)))) (node (node (node (lf 112709673787525) (lf 3293509) (lf 7305649328194964455450) (lf 112709673787525)) (node (lf 11879653521) (lf 1144046255204073507) (lf 11879653521) (lf 11879653521)) (node (lf 14027448463) (lf 9298140897932261146678) (lf 14027448463) (lf 14027448463)) (node (lf 1648379043718479918) (lf 141302814310504) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 12282224793) (lf 3457393) (lf 8781541981979301953572) (lf 12282224793)) (node (lf 1515577) (lf 7822131141761518780444) (lf 1515577) (lf 1515577)) (node (lf 16443416773) (lf 9150666041026793046100) (lf 16443416773) (lf 16443416773)) (node (lf 1684415537923154006) (lf 108862657576996) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 270367) (lf 927827290380328988) (lf 1044932977333436466) (lf 270367)) (node (lf 8523341883) (lf 7600896314765679738910) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 1157522970164740108) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245789) (lf 6124958620587021942796) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 828759099802173604) (lf 1144009971319988270) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630279) (lf 9298239969427482083368) (lf 1630279) (lf 1630279)) (node (lf 9445732885817342951584) (lf 1157555957124677668) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3408153) (lf 8559982882616152113166) (lf 3408153) (lf 3408153)))) (node (node (node (lf 25840603766799) (lf 3440975) (lf 7748434236359582302234) (lf 25840603766799)) (node (lf 31339638579237) (lf 7895918111459421437968) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436448785) (lf 9150548933142830039098) (lf 5436448785) (lf 5436448785)) (node (lf 1974385) (lf 1157562559160598638) (lf 1974385) (lf 1974385))) (node (node (lf 1261056277933719577) (lf 3449251) (lf 7231925408891845099558) (lf 1261056277933719577)) (node (lf 12416622745) (lf 6863008536317934354460) (lf 12416622745) (lf 12416622745)) (node (lf 16577667287) (lf 9372063014101892137072) (lf 16577667287) (lf 16577667287)) (node (lf 1144050110474928310) (lf 135251071254566) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10773132750418740527108) (lf 963857187447791646) (lf 8781596042767016542276) (lf 10773132750418740527108)) (node (lf 17114325151) (lf 9150512888952648220702) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 747686058359308302) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634616894) (lf 9002704739286475030540) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11068316686594672459788) (lf 981886979388497978) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1035945575865450695) (lf 7600878309163263246382) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040911047) (lf 1098969579348983846) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 7748380186566983991310) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 4630618117) (lf 3408175) (lf 9076680867865308987406) (lf 4630618117)) (node (lf 97318524477583) (lf 963883575726948419) (lf 97318524477583) (lf 97318524477583)) (node (lf 972891882211819716) (lf 9150666020136072118318) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136904835899593) (lf 1157533969039278148) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 927837191354310790) (lf 3473761) (lf 1107970178648211482) (lf 927837191354310790)) (node (lf 16443220149) (lf 9371864802941729341456) (lf 16443220149) (lf 16443220149)) (node (lf 120410953392339) (lf 8855401035659521736776) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727597867093) (lf 84671925010446) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 119859250954395) (lf 3441023) (lf 9076743931454231822374) (lf 119859250954395)) (node (lf 12550824091) (lf 8855419025868775440412) (lf 12550824091) (lf 12550824091)) (node (lf 5973286937) (lf 13288874054) (lf 5973286937) (lf 5973286937)) (node (lf 9445854496202495295672) (lf 127556637229126) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1324087979945549858) (lf 918828887084392492) (lf 9076843028238220197958) (lf 1324087979945549858)) (node (lf 2105521) (lf 7600878305864728363048) (lf 2105521) (lf 2105521)) (node (lf 14967070879) (lf 1157559254183215118) (lf 14967070879) (lf 14967070879)) (node (lf 2105585) (lf 7305712370893166362636) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1812062219) (lf 3391803) (lf 9076842997451894620174) (lf 1812062219)) (node (lf 3288702993) (lf 1080983764853276707) (lf 3288702993) (lf 3288702993)) (node (lf 14832738501) (lf 9150485880549023481910) (lf 14832738501) (lf 14832738501)) (node (lf 68726792233005) (lf 141300532609094) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295441541) (lf 3309933) (lf 9224173767756588924964) (lf 14295441541)) (node (lf 12416639143) (lf 7527172385566955733016) (lf 12416639143) (lf 12416639143)) (node (lf 134704738771155) (lf 9372062994310682837068) (lf 134704738771155) (lf 134704738771155)) (node (lf 134705544077493) (lf 107762474844186) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 52228882915343) (lf 1080943082922598416) (lf 8560172053591711318066) (lf 52228882915343)) (node (lf 12685107373) (lf 8855220868584682405918) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 17248993398) (lf 67626341195803) (lf 67626341195803)) (node (lf 139654822838458) (lf 137454523727976) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 31338833174565) (lf 927837185984806947) (lf 9224444009022999085138) (lf 31338833174565)) (node (lf 112713432342661) (lf 9371864816135868874792) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827025) (lf 1157560354500165658) (lf 1827025) (lf 1827025)) (node (lf 3514795) (lf 9076689873965052117004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 112710479093893) (lf 3227975) (lf 9076536759274302636058) (lf 112710479093893)) (node (lf 32439284441139) (lf 5829873768000938803216) (lf 32439284441139) (lf 32439284441139)) (node (lf 16040845519) (lf 9372080996614564446262) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 1126027460996972648) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429905049) (lf 3178869) (lf 8560235096289913225252) (lf 14429905049)) (node (lf 8120639543) (lf 9150296715071022415900) (lf 8120639543) (lf 8120639543)) (node (lf 65426915254355) (lf 9150566962934502342742) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204444672215) (lf 130852890460196) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1319071) (lf 1080949679992627228) (lf 9003083062545895768114) (lf 1319071)) (node (lf 4228243487) (lf 8855274911780210950174) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 88520082161676) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345000124) (lf 7748272099076415275020) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1044936280432255142) (lf 1116991671687995444) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1468216364308684866) (lf 9372080988917983051816) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 16443580645) (lf 1157562554194542628) (lf 16443580645) (lf 16443580645)) (node (lf 3522841) (lf 6567779558648170446862) (lf 3522841) (lf 3522841)))) (node (node (node (lf 43432789794827) (lf 3227987) (lf 7748515301152875118618) (lf 43432789794827)) (node (lf 11363464596172608782372) (lf 9297870661063897497616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448525) (lf 9150566947541339553850) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913489) (lf 1126035157578367094) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14564139161) (lf 3162491) (lf 8781451911086266007590) (lf 14564139161)) (node (lf 16711622809) (lf 7379535384781250838556) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164807) (lf 17247862817) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440393785) (lf 115460666966066) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99517145063557) (lf 1116979577060089886) (lf 8781695121958818873412) (lf 99517145063557)) (node (lf 499761) (lf 8855419026968287068190) (lf 499761) (lf 499761)) (node (lf 14832738461) (lf 801729253887852558) (lf 14832738461) (lf 14832738461)) (node (lf 140204578889951) (lf 7231862344203410636812) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 12684992677) (lf 927851479636181059) (lf 12684992677) (lf 12684992677)) (node (lf 1035945575865442438) (lf 8043618181331607306286) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15503777959) (lf 1125991177113255974) (lf 15503777959) (lf 15503777959)) (node (lf 3309861) (lf 9076545759876487626766) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 13221601413) (lf 3162419) (lf 891790798793261070) (lf 13221601413)) (node (lf 12819226767) (lf 1117005965339246659) (lf 12819226767) (lf 12819226767)) (node (lf 1044953874766045380) (lf 9372080992216517935150) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 136905372803241) (lf 1044942876494856260) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10035389090458612408334) (lf 3162467) (lf 7748380198661611896868) (lf 10035389090458612408334)) (node (lf 31339772796967) (lf 8043744265628499492880) (lf 31339772796967) (lf 31339772796967)) (node (lf 14631485651) (lf 8855419050058031251528) (lf 14631485651) (lf 14631485651)) (node (lf 1675407239156768852) (lf 107761669537806) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 10478164998020239958042) (lf 711647908310794256) (lf 9076843010646034153510) (lf 10478164998020239958042)) (node (lf 1548349) (lf 9372026939125384740892) (lf 1548349) (lf 1548349)) (node (lf 16711885015) (lf 15570575464) (lf 16711885015) (lf 16711885015)) (node (lf 68727731871803) (lf 135253218738246) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 127005338443943) (lf 981879282806915107) (lf 1126008766681940038) (lf 127005338443943)) (node (lf 581699) (lf 9371765736944066543656) (lf 581699) (lf 581699)) (node (lf 17114587343) (lf 1125988427059118094) (lf 17114587343) (lf 17114587343)) (node (lf 3219847) (lf 8781451896792614846476) (lf 3219847) (lf 3219847)))) (node (node (node (lf 24740957888523) (lf 3440961) (lf 1125977980356362254) (lf 24740957888523)) (node (lf 7583703057) (lf 1135026961187029027) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 7896134305132256542774) (lf 1695823) (lf 1695823)) (node (lf 1639378441399271468) (lf 1126008769299300422) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 14295670941) (lf 3244399) (lf 882795694166409252) (lf 14295670941)) (node (lf 135802505322675) (lf 6198817663272125448220) (lf 135802505322675) (lf 135802505322675)) (node (lf 134704470319301) (lf 9298122896727891165262) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027413064843444) (lf 10335649818) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12819095707) (lf 1143993478645571600) (lf 891810590002561074) (lf 12819095707)) (node (lf 12685058205) (lf 6862999530218191224862) (lf 12685058205) (lf 12685058205)) (node (lf 14832853203) (lf 17249026170) (lf 14832853203) (lf 14832853203)) (node (lf 68727732084797) (lf 16778215532) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 89464347826477860678582308) (lf 981880382318559267) (lf 9076897090125446414440) (lf 89464347826477860678582308)) (node (lf 125908377247941) (lf 9298086847040151207976) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810641) (lf 1157516374705487908) (lf 1810641) (lf 1810641)) (node (lf 3244303) (lf 9076842996352382992396) (lf 3244303) (lf 3244303)))) (node (node (node (lf 918820095555379332) (lf 3375433) (lf 7748380193164053757978) (lf 918820095555379332)) (node (lf 1378133375436873762) (lf 8855139796094808195088) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 131405532684431) (lf 9150485882748046737466) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452463) (lf 141303619682412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14429905031) (lf 3342709) (lf 1044925280752042020) (lf 14429905031)) (node (lf 3825541145) (lf 7379472334386467536924) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038939215151174) (lf 9372026971011221946454) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140204310323415) (lf 97867675353126) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 303139) (lf 774706000279396382) (lf 8560181070686570725444) (lf 303139)) (node (lf 12819325103) (lf 7600959365160463040542) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 1157559254048997388) (lf 6241820701) (lf 6241820701)) (node (lf 69827243729007) (lf 9224011624975863758860) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 12483674284) (lf 963870381587324982) (lf 12483674284) (lf 12483674284)) (node (lf 127007486189767) (lf 7896134299634698403884) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443547813) (lf 891803996489564198) (lf 16443547813) (lf 16443547813)) (node (lf 3293467) (lf 8560027918612425900046) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9961593105864873598986) (lf 3391829) (lf 9076680874462378754074) (lf 9961593105864873598986)) (node (lf 101716973740197) (lf 7379481334988652527632) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432137) (lf 9372062984415078187066) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991998988336) (lf 90169349013516) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 50031738724379) (lf 3244411) (lf 882796793678037030) (lf 50031738724379)) (node (lf 67624059232283) (lf 8043618171436002656284) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967038151) (lf 10805690382) (lf 14967038151) (lf 14967038151)) (node (lf 136905775554793) (lf 134152364916786) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229502117) (lf 783718698635870248) (lf 1071964470836559940) (lf 125906229502117)) (node (lf 1564857) (lf 9372026940224896368670) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 891801246435426318) (lf 6376087631) (lf 6376087631)) (node (lf 9445881521099734106302) (lf 9076536751577721241612) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 846773498580074636) (lf 1117002666804314179) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 57729259987013) (lf 8855337970971087274030) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 1157533967831318578) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 7748434229762512535566) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286731) (lf 3424553) (lf 9224173755661961019406) (lf 286731)) (node (lf 11142112670088899641358) (lf 1117004865827602467) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 119310502125765) (lf 9150512897748741242926) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621357445551554600) (lf 141299190431794) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96217938911367) (lf 3539287) (lf 9002902905366661087258) (lf 96217938911367)) (node (lf 134702859460787) (lf 7379517363785671557136) (lf 134702859460787) (lf 134702859460787)) (node (lf 16174948497) (lf 8855365006862502707272) (lf 16174948497) (lf 16174948497)) (node (lf 132506789224625) (lf 115458116829196) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 102815008792731) (lf 3416479) (lf 8560181054193896308774) (lf 102815008792731)) (node (lf 12685107379) (lf 8043681221830785957916) (lf 12685107379) (lf 12685107379)) (node (lf 5973401673) (lf 17248321572) (lf 5973401673) (lf 5973401673)) (node (lf 136905641238745) (lf 127556503011396) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1026915284316102788) (lf 1116985074618228776) (lf 9224471022924181962820) (lf 1026915284316102788)) (node (lf 1548465) (lf 8043564134837543878696) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 1157552657113350158) (lf 6376054815) (lf 6376054815)) (node (lf 1056895) (lf 7748380185467472363532) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 8560235084195285319694) (lf 11208351879)) (node (lf 8781505959783715618958) (lf 1080980466318344227) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1786062) (lf 9298086853637220974644) (lf 1786062) (lf 1786062)) (node (lf 8855486620552901755048) (lf 1107993271278157892) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7674638256168252850316) (lf 3342691) (lf 9224119724561060380708) (lf 7674638256168252850316)) (node (lf 11437260579666835947558) (lf 6862891440528599253016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 64327403610181) (lf 9298276015816687157320) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028053) (lf 130851414065166) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14832345243) (lf 918813493921341456) (lf 1125991174495895590) (lf 14832345243)) (node (lf 4094074925) (lf 6862963501421172195358) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 15973228654) (lf 16711885001) (lf 16711885001)) (node (lf 1702429936633724986) (lf 134154512400466) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 819750800968704134) (lf 1135001672419213347) (lf 8781695129655400267858) (lf 819750800968704134)) (node (lf 46734412128261) (lf 9150422822457658785832) (lf 46734412128261) (lf 46734412128261)) (node (lf 761945) (lf 891801247240732698) (lf 761945) (lf 761945)) (node (lf 3293443) (lf 8560172032700990390284) (lf 3293443) (lf 3293443)))) (node (node (node (lf 81000834017446539126980612) (lf 3178821) (lf 6125057707475405668378) (lf 81000834017446539126980612)) (node (lf 11879686313) (lf 1117024657037197379) (lf 11879686313) (lf 11879686313)) (node (lf 12322920488879407095878) (lf 8855401025763917086774) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 69826438094895) (lf 1157559258746617938) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 116560313385092) (lf 3375473) (lf 7748524313849688014884) (lf 116560313385092)) (node (lf 16577454263) (lf 6862900449926877265948) (lf 16577454263) (lf 16577454263)) (node (lf 16443449557) (lf 9372062995410194464846) (lf 16443449557) (lf 16443449557)) (node (lf 69827109511223) (lf 91270471270436) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14966841503) (lf 783712101566103580) (lf 8560235103986494619698) (lf 14966841503)) (node (lf 4228341815) (lf 9371765731446508404766) (lf 4228341815) (lf 4228341815)) (node (lf 14967070875) (lf 747686058225090572) (lf 14967070875) (lf 14967070875)) (node (lf 114852675792889672658288700) (lf 137455329034356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128105521160359) (lf 1135002771930857507) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026932878649892996) (lf 8855419032465845207080) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1777825) (lf 1157540563961659428) (lf 1777825) (lf 1777825)) (node (lf 3490065) (lf 7231817309306648477710) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1171471) (lf 3539273) (lf 9076545766473557393434) (lf 1171471)) (node (lf 12483723443) (lf 6862900443329807499280) (lf 12483723443) (lf 12483723443)) (node (lf 5436465169) (lf 9150512904345811009594) (lf 5436465169) (lf 5436465169)) (node (lf 1080995317645164718) (lf 1157559260625666158) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117659959279750) (lf 3375481) (lf 9076870031144286797860) (lf 117659959279750)) (node (lf 12416639129) (lf 8043564128240474112028) (lf 12416639129) (lf 12416639129)) (node (lf 14564384979) (lf 9372026973210245202010) (lf 14564384979) (lf 14564384979)) (node (lf 1144050661371723958) (lf 11140956198) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10773132750418941878306) (lf 927828389891956766) (lf 9224263857341322543172) (lf 10773132750418941878306)) (node (lf 17114325175) (lf 7896134291938117009438) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 1157509776159227918) (lf 14832853197) (lf 14832853197)) (node (lf 69826975227999) (lf 7305604284502109274124) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 59926672416805) (lf 1144014369366499382) (lf 59926672416805) (lf 59926672416805)) (node (lf 118211393151111) (lf 9372080991117006307372) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 91270270517286) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 6567788565847425204238) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1097860) (lf 3375405) (lf 882783599538503694) (lf 1097860)) (node (lf 11879702695) (lf 1144026463994478659) (lf 11879702695) (lf 11879702695)) (node (lf 128107132035269) (lf 8855401021365870575662) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915945) (lf 1157562555134066738) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927828394321764486) (lf 3375457) (lf 8781596019677272358938) (lf 927828394321764486)) (node (lf 12416622757) (lf 7600959357463881646096) (lf 12416622757) (lf 12416622757)) (node (lf 1522263958689046594) (lf 9150539933640156676168) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445818464106941382832) (lf 134149814779916) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102265185861787) (lf 3359103) (lf 8560235097389424853030) (lf 102265185861787)) (node (lf 12819325107) (lf 8043708243428550230044) (lf 12819325107) (lf 12819325107)) (node (lf 8120901717) (lf 17248436274) (lf 8120901717) (lf 8120901717)) (node (lf 9445854497302812360888) (lf 135253084520516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 30239724216359) (lf 900814488306286627) (lf 9002956972751445442630) (lf 30239724216359)) (node (lf 1515681) (lf 9371729708147047514152) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 1071945231530573838) (lf 14967070935) (lf 14967070935)) (node (lf 2105599) (lf 9002758782482003574796) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 9076743918260092289038) (lf 13356032135)) (node (lf 3288719377) (lf 1080981565829988419) (lf 3288719377) (lf 3288719377)) (node (lf 12249052440094493409292) (lf 8043618185729653817398) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 68727060930637) (lf 1157540566243360838) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12147990681) (lf 3178861) (lf 8560090981101837107236) (lf 12147990681)) (node (lf 101717107957927) (lf 7600842268271616311320) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308438262711230546) (lf 9371909871923351961676) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 136905641074869) (lf 90170288537626) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8117414157133615939724) (lf 963849490866135056) (lf 9224471006431507546150) (lf 8117414157133615939724)) (node (lf 8389107757) (lf 7600842271570151194654) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 16375619700) (lf 51133398278171) (lf 51133398278171)) (node (lf 139654890217658) (lf 130857453863016) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 1035927981531652230) (lf 837765192699297838) (lf 1126015363751706706) (lf 1035927981531652230)) (node (lf 11953868503918561476612) (lf 8043681228427855724584) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 106390194915959185433296928) (lf 1157555956453589018) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3416479) (lf 7748524300655548481548) (lf 3416479) (lf 3416479)))) (node (node (node (lf 95118293082253) (lf 3342661) (lf 8560027925209495666714) (lf 95118293082253)) (node (lf 16174686377) (lf 1144046255204073539) (lf 16174686377) (lf 16174686377)) (node (lf 14966972615) (lf 9150666024534118629430) (lf 14966972615) (lf 14966972615)) (node (lf 1648386740299874350) (lf 1157555961688080488) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14429708441) (lf 3482023) (lf 9002902910864219226148) (lf 14429708441)) (node (lf 3825655861) (lf 7895918118056491204636) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 9298239993616737894484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684415537923153974) (lf 115459727441956) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 270365) (lf 963856087936163868) (lf 8781695112063214223410) (lf 270365)) (node (lf 4228309039) (lf 7822257243650597011486) (lf 4228309039) (lf 4228309039)) (node (lf 16846119067) (lf 891801246301208588) (lf 16846119067) (lf 16846119067)) (node (lf 139105067245757) (lf 6567680478356856487948) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8560118009301034123428) (lf 918833285130780707) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 47834058006599) (lf 9372026945722454507560) (lf 47834058006599) (lf 47834058006599)) (node (lf 23757078562) (lf 1157559255659610148) (lf 23757078562) (lf 23757078562)) (node (lf 3424537) (lf 9002704740385986658318) (lf 3424537) (lf 3424537)))) (node (node (node (lf 43432789811215) (lf 3457359) (lf 8560090975604278968346) (lf 43432789811215)) (node (lf 33538661834789) (lf 8043492064049366286352) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965257) (lf 9298122885732774887482) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 1108019659557224564) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1515673) (lf 3473785) (lf 7305712385186817523750) (lf 1515673)) (node (lf 16711622837) (lf 7896026204447548293148) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 9372081028500401651824) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 137450094542886) (lf 2039929) (lf 2039929))) (node (node (lf 99517413531813) (lf 981871586225446942) (lf 9002956971651933814852) (lf 99517413531813)) (node (lf 516153) (lf 9371873817837565493278) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 747675612126429198) (lf 16980353237) (lf 16980353237)) (node (lf 115457138711704186097745982) (lf 9076491715581447454732) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 11068532865974057410596) (lf 1080966172667043898) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 963883583378350214) (lf 7896026214343152943150) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16040911015) (lf 1157559255793827878) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 8560036925811680657422) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 4630814725) (lf 3440943) (lf 9224254820455253835790) (lf 4630814725)) (node (lf 12819226791) (lf 981897974504865827) (lf 12819226791) (lf 12819226791)) (node (lf 1044949476249747652) (lf 9372026949020989390894) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835899561) (lf 945863679390810145) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 26939175854093) (lf 3490145) (lf 9076870025646728658970) (lf 26939175854093)) (node (lf 16443154597) (lf 7896134284241535614992) (lf 16443154597) (lf 16443154597)) (node (lf 119861130461395) (lf 9150548940839411433544) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867061) (lf 90169483231246) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 119859250970779) (lf 3473791) (lf 9224317884044176670758) (lf 119859250970779)) (node (lf 16845856947) (lf 9150566931048665137180) (lf 16845856947) (lf 16845856947)) (node (lf 8120901657) (lf 17248600134) (lf 8120901657) (lf 8120901657)) (node (lf 2056315) (lf 13288439878) (lf 2056315) (lf 2056315))) (node (node (lf 1324087980348203042) (lf 927836086473162787) (lf 9224416980828165046342) (lf 1324087980348203042)) (node (lf 2105505) (lf 7896026211044618059816) (lf 2105505) (lf 2105505)) (node (lf 14967038159) (lf 1107963581577830414) (lf 14967038159) (lf 14967038159)) (node (lf 3162371) (lf 7748434228663000907788) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155085) (lf 3350935) (lf 9224416950041839468558) (lf 1155085)) (node (lf 7583703085) (lf 1080983764853276739) (lf 7583703085) (lf 7583703085)) (node (lf 13758931085) (lf 9371846809433940754486) (lf 13758931085) (lf 13758931085)) (node (lf 1639378441600868428) (lf 1157555959406379078) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 14295670937) (lf 3342701) (lf 7305793448880598712356) (lf 14295670937)) (node (lf 16577405111) (lf 9371846792941266337816) (lf 16577405111) (lf 16577405111)) (node (lf 14564368595) (lf 9372081008709192351820) (lf 14564368595) (lf 14564368595)) (node (lf 1135043461982748884) (lf 108861986488346) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10551960982613844549658) (lf 1080943082922860560) (lf 882803390747803698) (lf 10551960982613844549658)) (node (lf 12685107357) (lf 9150368773764572102686) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 16778215457) (lf 67626072694811) (lf 67626072694811)) (node (lf 2072701) (lf 15972810860) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241189) (lf 927837185984978990) (lf 9076897078030818508882) (lf 57727112241189)) (node (lf 125908377215173) (lf 7896134297435675148328) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105567) (lf 1157562553523453978) (lf 2105567) (lf 2105567)) (node (lf 3547567) (lf 8560235083095773691916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112711552835717) (lf 3260743) (lf 9224110711864247484442) (lf 112711552835717)) (node (lf 11289668611578937106466) (lf 6862891436130552741904) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 14966972559) (lf 7896107285733515526202) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735727) (lf 1157562558757945448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282224775) (lf 3228021) (lf 945846088949710884) (lf 12282224775)) (node (lf 3825639465) (lf 9297870667660967264284) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 9298140915524447191126) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204444672183) (lf 134151425392676) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1319069) (lf 1116978477548462108) (lf 9076870038840868192306) (lf 1319069)) (node (lf 8523341871) (lf 9150422816960100646942) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 141296640294924) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609606779068) (lf 8559928838321111941132) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1044936280432255140) (lf 1135006070465789987) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1468220762355195970) (lf 9371765739143089799212) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 15638241477) (lf 1157522971909570598) (lf 15638241477) (lf 15638241477)) (node (lf 3195163) (lf 7231862345302922264590) (lf 3195163) (lf 3195163)))) (node (node (node (lf 43433863536651) (lf 3277139) (lf 8560172040397571784730) (lf 43433863536651)) (node (lf 11363716799950966136882) (lf 9371657637358869921808) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027448521) (lf 9298140900131284402234) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913457) (lf 1157562559697469558) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269787) (lf 3187075) (lf 9076599816266155704358) (lf 1269787)) (node (lf 1531963) (lf 7600896313666168111132) (lf 1531963) (lf 1531963)) (node (lf 14430134471) (lf 141303216980001) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955258445950812216) (lf 127555295051826) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 125906229469349) (lf 1144001175226703902) (lf 9003056050843736145988) (lf 125906229469349)) (node (lf 466993) (lf 9150566932148176764958) (lf 466993) (lf 466993)) (node (lf 16980353181) (lf 1157522970298957838) (lf 16980353181) (lf 16980353181)) (node (lf 140204578889919) (lf 7305649320498383061004) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11611185293) (lf 1080973869248479267) (lf 11611185293) (lf 11611185293)) (node (lf 1646665) (lf 9297996778346138517550) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1157562554328760358) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326245) (lf 9224119712466432475150) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1351813) (lf 3195187) (lf 8781541969884674048014) (lf 1351813)) (node (lf 16040583343) (lf 1135020364117164067) (lf 16040583343) (lf 16040583343)) (node (lf 14698537165) (lf 9371765743541136310324) (lf 14698537165) (lf 14698537165)) (node (lf 132506789159081) (lf 1157552660737228868) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10035389090458612408332) (lf 3195235) (lf 8560036937906308562980) (lf 10035389090458612408332)) (node (lf 65424767508519) (lf 9372026932528314974224) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 9150566955237920948296) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768820) (lf 108861181181966) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 85837127663781805736280076) (lf 711647910458277904) (lf 9224416963235979001894) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 9372062967922403770396) (lf 4094124085) (lf 4094124085)) (node (lf 14564384921) (lf 17248878696) (lf 14564384921) (lf 14564384921)) (node (lf 69827243499579) (lf 137452242026566) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 127005875314855) (lf 981879282807103532) (lf 9224444002425929318470) (lf 127005875314855)) (node (lf 680003) (lf 7379535391378320605224) (lf 680003) (lf 680003)) (node (lf 14966972575) (lf 1157562552718147598) (lf 14966972575) (lf 14966972575)) (node (lf 3227907) (lf 9002812825677532119052) (lf 3227907) (lf 3227907)))) (node (node (node (lf 24740957921293) (lf 3473729) (lf 9076870019049658892302) (lf 24740957921293)) (node (lf 11879702701) (lf 1135026961187029059) (lf 11879702701) (lf 11879702701)) (node (lf 61028331806791) (lf 8855364996966898057270) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 1157562556476244038) (lf 1957999) (lf 1957999))) (node (node (lf 14295670917) (lf 3260783) (lf 8781532974780047196196) (lf 14295670917)) (node (lf 12282388647) (lf 6346391615862070296604) (lf 12282388647) (lf 12282388647)) (node (lf 14295916741) (lf 9371909873022863589454) (lf 14295916741) (lf 14295916741)) (node (lf 1135041811574325428) (lf 130852219371546) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14966579355) (lf 783709902542848024) (lf 8781541989675883348018) (lf 14966579355)) (node (lf 16980091061) (lf 8043591150937750011934) (lf 16980091061) (lf 16980091061)) (node (lf 16846135515) (lf 725157614727577612) (lf 16846135515) (lf 16846135515)) (node (lf 68727732019293) (lf 134156391448686) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10920940896786848227366) (lf 981880382318731310) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 117111747289221) (lf 9371873823335123632168) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105565) (lf 1157522971775352868) (lf 2105565) (lf 2105565)) (node (lf 3293455) (lf 9076897039547911536652) (lf 3293455) (lf 3293455)))) (node (node (node (lf 918828891648401540) (lf 3408201) (lf 8560036932408750424090) (lf 918828891648401540)) (node (lf 102816619602099) (lf 6198817656675055681552) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125265038) (lf 9371846811632964010042) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407143362735) (lf 135250735710316) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 100066162573446) (lf 3211639) (lf 8781695104366632828964) (lf 100066162573446)) (node (lf 8120639529) (lf 8043555121041219354652) (lf 8120639529) (lf 8120639529)) (node (lf 12617996333166656897094) (lf 9298276023513268551766) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 140204310323383) (lf 107763280150566) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 319523) (lf 783713199668355102) (lf 891820485607211076) (lf 319523)) (node (lf 12819325087) (lf 8043681222930297585694) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 1107962482066202636) (lf 8389369933) (lf 8389369933)) (node (lf 69827243728991) (lf 6051225687487578062860) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1425580) (lf 981884780365135907) (lf 1425580) (lf 1425580)) (node (lf 113812943986823) (lf 9150548925446248644652) (lf 113812943986823) (lf 113812943986823)) (node (lf 15369543845) (lf 1157533967026012198) (lf 15369543845) (lf 15369543845)) (node (lf 3326235) (lf 738668411462385678) (lf 3326235) (lf 3326235)))) (node (node (node (lf 87420906365063) (lf 3473749) (lf 9224254827052323602458) (lf 87420906365063)) (node (lf 12416622771) (lf 7895990169053459496976) (lf 12416622771) (lf 12416622771)) (node (lf 16174948557) (lf 8855355999663247949896) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991730552880) (lf 91268860657676) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50031738740763) (lf 3277179) (lf 9002893904764476096550) (lf 50031738740763)) (node (lf 67624193450035) (lf 8855274910680699322396) (lf 67624193450035) (lf 67624193450035)) (node (lf 16577650887) (lf 17248141326) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554777) (lf 135251876560946) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 125905692565637) (lf 900812289283219496) (lf 1107993268392394820) (lf 125905692565637)) (node (lf 1564849) (lf 9372062969021915398174) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 1157533965415399438) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099733975230) (lf 9224110704167666089996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1433647) (lf 1144024264971190339) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877828) (lf 9150485876150976970798) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 1157540564901183538) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260711) (lf 8560090969007209201678) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548875) (lf 3457321) (lf 7305793436785970806798) (lf 548875)) (node (lf 11142328850567662002214) (lf 1135019264605519907) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 128106595147973) (lf 9298086850338686091310) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598065704) (lf 1157555958064201778) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198697607) (lf 3359067) (lf 9076689881661633511450) (lf 113811198697607)) (node (lf 12148170917) (lf 9150404794865009737744) (lf 12148170917) (lf 12148170917)) (node (lf 1728595) (lf 9150512912042392404040) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 127552744914956) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 120407194837147) (lf 3473789) (lf 891803992932794406) (lf 120407194837147)) (node (lf 103916399648923) (lf 9371846795140289593372) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901719) (lf 11141390374) (lf 8120901719) (lf 8120901719)) (node (lf 136905641238713) (lf 13154222148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026919682362613892) (lf 1134999473396146216) (lf 8560235114981610897478) (lf 1026919682362613892)) (node (lf 1548449) (lf 8855220874082240544808) (lf 1548449) (lf 1548449)) (node (lf 8523604047) (lf 78072573599758) (lf 8523604047) (lf 8523604047)) (node (lf 1056893) (lf 8560036924712169029644) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355835527) (lf 3424565) (lf 945833994321805326) (lf 13355835527)) (node (lf 1450033) (lf 1144030862041055299) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 9298239976024551850036) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 1157560357318737988) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 936845490254913678) (lf 3178857) (lf 7231925407792333471780) (lf 936845490254913678)) (node (lf 93696104730989123407855654) (lf 8043483061248158040088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045637) (lf 9372062992111659581512) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028021) (lf 134149948997646) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12684861581) (lf 927820693310300176) (lf 9003083055948826001446) (lf 12684861581)) (node (lf 4094074909) (lf 8043555122140730982430) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 17248927854) (lf 14564270233) (lf 14564270233)) (node (lf 139105067032763) (lf 135254024044626) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1035927981531660455) (lf 1135001672419401772) (lf 9003056058540317540434) (lf 1035927981531660455)) (node (lf 11953868503918762827842) (lf 7527172394363048755240) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 761937) (lf 1157533966220705818) (lf 761937) (lf 761937)) (node (lf 3318163) (lf 9002893890470824935436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017453136398098442) (lf 3195205) (lf 6567779565245240213530) (lf 81000834017453136398098442)) (node (lf 11879686289) (lf 1135039055815114787) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 9150548930943806783542) (lf 14027448519) (lf 14027448519)) (node (lf 1648386740367253582) (lf 1157560358258262098) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 116560313417860) (lf 3408241) (lf 8560181053094384680996) (lf 116560313417860)) (node (lf 16577388711) (lf 7379409283991684235292) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206597) (lf 9372081009808703979598) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440148023) (lf 97867541135396) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8191210140627843104910) (lf 918820090991108124) (lf 8781596032871411892274) (lf 8191210140627843104910)) (node (lf 4228341807) (lf 7379535385880762466334) (lf 4228341807) (lf 4228341807)) (node (lf 16846119123) (lf 747674512614801420) (lf 16846119123) (lf 16846119123)) (node (lf 114852675792889672121417788) (lf 137455463252086) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 128104984289445) (lf 1135002771931029550) (lf 128104984289445) (lf 128104984289445)) (node (lf 1026937276696404100) (lf 9150566937645734903848) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2105553) (lf 1157552658589745188) (lf 2105553) (lf 2105553)) (node (lf 3522833) (lf 7305604285601620901902) (lf 3522833) (lf 3522833)))) (node (node (node (lf 25839664226315) (lf 3391821) (lf 9224119719063502241818) (lf 25839664226315)) (node (lf 12483739827) (lf 7379409277394614468624) (lf 12483739827) (lf 12483739827)) (node (lf 5436448841) (lf 8043735281518988918842) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 1157560360137310318) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1261056277933719577) (lf 3408249) (lf 9076897052742051069988) (lf 1261056277933719577)) (node (lf 16711622839) (lf 9371729701549977747484) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 9372063002007264231514) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371592886) (lf 130853024677926) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10773096719422698307588) (lf 954849988058832926) (lf 8560235113882099269700) (lf 10773096719422698307588)) (node (lf 12819226783) (lf 8043708244528061857822) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 738678859104550926) (lf 16980353243) (lf 16980353243)) (node (lf 69826975227967) (lf 7748326142271943819276) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 59927477723173) (lf 927843783054745658) (lf 59927477723173) (lf 59927477723173)) (node (lf 127007486173319) (lf 7600869301964008489006) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257831) (lf 141298385125414) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 7231871352502177021966) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1089541) (lf 3391789) (lf 8781532962685419290638) (lf 1089541)) (node (lf 11879702671) (lf 954876376337989699) (lf 11879702671) (lf 11879702671)) (node (lf 128107668906181) (lf 9150548926545760272430) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 891820483057057825) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927837190414786694) (lf 3408225) (lf 9002956948562189631514) (lf 927837190414786694)) (node (lf 16443187381) (lf 7896107262643771342864) (lf 16443187381) (lf 16443187381)) (node (lf 1522266157712302146) (lf 9298113886230101524552) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 1153054011328954544) (lf 135249326424076) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 119857371906203) (lf 3383707) (lf 945847188461338662) (lf 119857371906203)) (node (lf 12819325083) (lf 8043735265026314502172) (lf 12819325083) (lf 12819325083)) (node (lf 5973385241) (lf 13154656324) (lf 5973385241) (lf 5973385241)) (node (lf 9445854497302812229816) (lf 137452107808836) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10846928735012546469922) (lf 900814488306475052) (lf 9076743949046417866822) (lf 10846928735012546469922)) (node (lf 2105529) (lf 8855247895680004816936) (lf 2105529) (lf 2105529)) (node (lf 14967070927) (lf 1157555955648282638) (lf 14967070927) (lf 14967070927)) (node (lf 2105597) (lf 9076545758776975998988) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1006739467) (lf 3473719) (lf 9224317870850037137422) (lf 1006739467)) (node (lf 7583703087) (lf 1144031961552699427) (lf 7583703087) (lf 7583703087)) (node (lf 14027432133) (lf 9297996782744185028662) (lf 14027432133) (lf 14027432133)) (node (lf 68727060930605) (lf 1157552660871446598) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14295474329) (lf 3195245) (lf 801730900873592868) (lf 14295474329)) (node (lf 12416639155) (lf 9371765728147973521432) (lf 12416639155) (lf 12416639155)) (node (lf 12544308438262711230532) (lf 9372026965513663807564) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664461525) (lf 91269800181786) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1302559) (lf 963849490866397200) (lf 7305793456577180106802) (lf 1302559)) (node (lf 8389107741) (lf 7895990176750040891422) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 17248977012) (lf 67626206978075) (lf 67626206978075)) (node (lf 1144052860663316666) (lf 134155988795496) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1384489) (lf 900815587818102830) (lf 9003083080138081812562) (lf 1384489)) (node (lf 117111747322053) (lf 9150485872852442087464) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 1098966830100152346) (lf 1827037) (lf 1827037)) (node (lf 3449251) (lf 891789699281633292) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112710479126669) (lf 3162439) (lf 8781388854094412939290) (lf 112710479126669)) (node (lf 16174686353) (lf 1144050653250650179) (lf 16174686353) (lf 16174686353)) (node (lf 16040714439) (lf 9372026953419035902006) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735783) (lf 1157559260223012968) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282175623) (lf 3506545) (lf 9076689887159191650340) (lf 12282175623)) (node (lf 3825655849) (lf 8043492070646436053020) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 9372026969911710318676) (lf 1761367) (lf 1761367)) (node (lf 1684412239320891446) (lf 127554355527716) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 270361) (lf 981870486713819164) (lf 9003056040948131495986) (lf 270361)) (node (lf 4228309023) (lf 7896044219945569435678) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029675162) (lf 1044923633632083980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 7231763265011608305676) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1044931881915957412) (lf 963869282075574307) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12027664488512367419458) (lf 9298275998224501112872) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1892581) (lf 1157560355171254308) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 9076491716680959082510) (lf 3473689) (lf 3473689)))) (node (node (node (lf 43433863553039) (lf 3162451) (lf 801725403315453978) (lf 43433863553039)) (node (lf 64324987412517) (lf 8855148803294062952464) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436416017) (lf 9371909862027747311674) (lf 5436416017) (lf 5436416017)) (node (lf 62129856946257) (lf 1157560360539963508) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1777817) (lf 3506553) (lf 8560090982201348735014) (lf 1777817)) (node (lf 12416524441) (lf 8043600157037493141532) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068499) (lf 9372081032898448162936) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440393833) (lf 107764085456946) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 95119098552453) (lf 1080950779503992862) (lf 9076743947946906239044) (lf 95119098552453)) (node (lf 516145) (lf 8043735266125826129950) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 1157516373229092878) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711701987074490430) (lf 9224065668171392303116) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11879686309) (lf 1135009369000796218) (lf 11879686309) (lf 11879686309)) (node (lf 1035941177416278150) (lf 9150404811357684154414) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781959) (lf 1107976778603741222) (lf 16577781959) (lf 16577781959)) (node (lf 3227941) (lf 747675610717143054) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1155205) (lf 3457327) (lf 7748524301755060109326) (lf 1155205)) (node (lf 11745419407) (lf 1080977167783411747) (lf 11745419407) (lf 11745419407)) (node (lf 1044953874296258756) (lf 9298276001523035996206) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 128108474212521) (lf 945863682545041476) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 44531361898509) (lf 3514795) (lf 7231871364596804927524) (lf 44531361898509)) (node (lf 9002857885867424759972) (lf 9150512881256066826256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14363033811) (lf 9298122893429356281928) (lf 14363033811) (lf 14363033811)) (node (lf 66528305913909) (lf 91268994875406) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1286173) (lf 3506559) (lf 1044926380263669798) (lf 1286173)) (node (lf 16845856923) (lf 9298140883638609985564) (lf 16845856923) (lf 16845856923)) (node (lf 14564384981) (lf 14094180434) (lf 14564384981) (lf 14564384981)) (node (lf 69827377979483) (lf 130855172161606) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 100617059377319) (lf 927836086473351212) (lf 1098987168515063878) (lf 100617059377319)) (node (lf 9445588753034933305504) (lf 8855256902879259574312) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 1107974028549603342) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 8560090967907697573900) (lf 3187075) (lf 3187075)))) (node (node (node (lf 15944059559947) (lf 3375425) (lf 1098956382189486094) (lf 15944059559947)) (node (lf 3288670225) (lf 1117012562409111587) (lf 3288670225) (lf 3288670225)) (node (lf 14832738445) (lf 9371864823832450269238) (lf 14832738445) (lf 14832738445)) (node (lf 1639378441600868396) (lf 1157559257941311558) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 12147990661) (lf 3162479) (lf 7748515306650433257508) (lf 12147990661)) (node (lf 105015642841255) (lf 9371864807339775852568) (lf 105015642841255) (lf 105015642841255)) (node (lf 121510330785989) (lf 8855401038958056620110) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982748852) (lf 115459056353306) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10551960982613844549646) (lf 1134986279256350736) (lf 7748524321546269409330) (lf 10551960982613844549646)) (node (lf 16980091067) (lf 9297942726354516951070) (lf 16980091067) (lf 16980091067)) (node (lf 12765696389844770185298) (lf 16778535034) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 68727732084845) (lf 16375513196) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727649128487) (lf 954858784151855150) (lf 9224480037820018114642) (lf 57727649128487)) (node (lf 117111478853765) (lf 8855364989270316662824) (lf 117111478853765) (lf 117111478853765)) (node (lf 1826977) (lf 747687700647411745) (lf 1826977) (lf 1826977)) (node (lf 3178765) (lf 8781596011980690964492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 112711552966797) (lf 3293511) (lf 7231871359099246788634) (lf 112711552966797)) (node (lf 1378131176279400482) (lf 7379400270195359711248) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 16040714383) (lf 8043681238323460374586) (lf 16040714383) (lf 16040714383)) (node (lf 132507191861423) (lf 141303216980076) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429708423) (lf 3277173) (lf 9002956954059747770404) (lf 14429708423)) (node (lf 3825639449) (lf 9371657643955939688476) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907539) (lf 9371927891819419615318) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905775440087) (lf 135250937036836) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1319065) (lf 1134992876326117404) (lf 9076897060438632464434) (lf 1319065)) (node (lf 8523341855) (lf 9297996769550045495326) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 1071945231396356108) (lf 6241820749) (lf 6241820749)) (node (lf 1153060609204125884) (lf 9002650696090946486284) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 12550791341) (lf 1144013269854871604) (lf 12550791341) (lf 12550791341)) (node (lf 1468220762757849154) (lf 8043618180232095678508) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15638241445) (lf 882796797234806822) (lf 15638241445) (lf 15638241445)) (node (lf 3244315) (lf 7305649321597894688782) (lf 3244315) (lf 3244315)))) (node (node (node (lf 43433863667727) (lf 3293523) (lf 882790196608270362) (lf 43433863667727)) (node (lf 11363716797751741530148) (lf 9150341744470226436112) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16174948559) (lf 9371927876426256826426) (lf 16174948559) (lf 16174948559)) (node (lf 62129722695761) (lf 78074720927756) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 32437673631771) (lf 3195259) (lf 7305793449980110340134) (lf 32437673631771)) (node (lf 33539064487963) (lf 7822257242551085383708) (lf 33539064487963) (lf 33539064487963)) (node (lf 16577650899) (lf 10805673996) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955258445145505848) (lf 11946262578) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 125905424130181) (lf 1144001175226966046) (lf 9076843027138708570180) (lf 125905424130181)) (node (lf 96718788214909369626001440) (lf 9298140884738121613342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1826911) (lf 882794047180668942) (lf 1826911) (lf 1826911)) (node (lf 140204310388959) (lf 8560027917512914272268) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12684992653) (lf 1080973869248479299) (lf 12684992653) (lf 12684992653)) (node (lf 44535120453701) (lf 9371783754641110941742) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1157532868319674418) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 7231925395697705566222) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1613957) (lf 3277107) (lf 9002902898769591320590) (lf 1613957)) (node (lf 16040452239) (lf 1135020364117164099) (lf 16040452239) (lf 16040452239)) (node (lf 14631420108) (lf 8043618184630142189620) (lf 14631420108) (lf 14631420108)) (node (lf 136904835670185) (lf 141300398391364) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015053) (lf 3228003) (lf 8781397866791225835556) (lf 97316511015053)) (node (lf 34638307680295) (lf 9298275985030361579536) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369477) (lf 9371927884122838220872) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675405039931916340) (lf 115458251046926) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 10478164998020239958028) (lf 774698303698001936) (lf 1071947978162143270) (lf 10478164998020239958028)) (node (lf 4094124077) (lf 6862945487022662680606) (lf 4094124077) (lf 4094124077)) (node (lf 14564368585) (lf 884769) (lf 14564368585) (lf 14564368585)) (node (lf 1702429936701104218) (lf 127557442535506) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 127004935774343) (lf 1080958476085461027) (lf 9076897071433748742214) (lf 127004935774343)) (node (lf 1613893) (lf 7600896320263237877800) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 1157516374034399258) (lf 17114587295) (lf 17114587295)) (node (lf 3252619) (lf 9076599801972504543244) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42333143965709) (lf 3506497) (lf 9076897040647423164430) (lf 42333143965709)) (node (lf 11879702697) (lf 1144034160575987747) (lf 11879702697) (lf 11879702697)) (node (lf 44535523106831) (lf 9150512902146787754038) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574799) (lf 1157552661676752978) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 98966516727940) (lf 3285391) (lf 9002893903664964468772) (lf 98966516727940)) (node (lf 135801968418983) (lf 6420178592157042720796) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443416787) (lf 9150666037728258162766) (lf 16443416787) (lf 16443416787)) (node (lf 9298276040562678857908) (lf 134150754304026) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122608365592731) (lf 927825091357073432) (lf 9002902918560800620594) (lf 122608365592731)) (node (lf 12684992669) (lf 7379517371482252951582) (lf 12684992669) (lf 12684992669)) (node (lf 14832853147) (lf 725164211797442572) (lf 14832853147) (lf 14832853147)) (node (lf 68727732019261) (lf 135255903092846) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10920940896786848227364) (lf 1080959575597105187) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 125907840311429) (lf 8855401018067335692328) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810593) (lf 882795697723179044) (lf 1810593) (lf 1810593)) (node (lf 3408145) (lf 9224470992137856385036) (lf 3408145) (lf 3408145)))) (node (node (node (lf 918828892453732493) (lf 3424585) (lf 747682207786909722) (lf 918828892453732493)) (node (lf 102266796671155) (lf 6420178585559972954128) (lf 102266796671155) (lf 102266796671155)) (node (lf 1712209) (lf 8043699252721969889338) (lf 1712209) (lf 1712209)) (node (lf 140203773255855) (lf 141303753916524) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 117658348617862) (lf 3252619) (lf 9003056033251550101540) (lf 117658348617862)) (node (lf 8120639513) (lf 6715398554930970476572) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856315822162) (lf 9372062999808240975958) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204310192311) (lf 108862791794726) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 417827) (lf 783713201077731358) (lf 8781541999571487998020) (lf 417827)) (node (lf 17114325179) (lf 9150485867354883948574) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 1107974028415385612) (lf 6241755165) (lf 6241755165)) (node (lf 69827243728959) (lf 6125012663782550487052) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1523884) (lf 1080963973643788342) (lf 1523884) (lf 1523884)) (node (lf 127008023060679) (lf 9298140892434703007788) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099005867796758692) (lf 1157540564095877158) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391773) (lf 9002749776382260445198) (lf 3391773) (lf 3391773)))) (node (node (node (lf 96216999387271) (lf 3359063) (lf 8560181047596826542106) (lf 96216999387271)) (node (lf 134702591025331) (lf 8855220860888101011472) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027432081) (lf 9150503904843137646664) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279994892218925104) (lf 97865930522636) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50031738707979) (lf 3309947) (lf 9076680881059448520742) (lf 50031738707979)) (node (lf 67624193450011) (lf 9150422815860589019164) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798002144061571270) (lf 10805788698) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775554745) (lf 137450899849266) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125906229436549) (lf 981877083783626787) (lf 1126007667170312260) (lf 125906229436549)) (node (lf 1564833) (lf 7379481348182792060968) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 945844441963970574) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099197104318) (lf 6567788564747913576460) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 26941189316623) (lf 981896874993221667) (lf 26941189316623) (lf 26941189316623)) (node (lf 12101532530700077023300) (lf 9371864819434403758126) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500509225) (lf 1044932980890206258) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 801718806245687310) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p40275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd4699921124ad498627a925f8056039292cc0bd0f261e3c3c68d0d24b2199c0fe872d05ea48841508d32a44305749108194a4b31e3c3c692590e5548460ae82a124222e3a92ec39b02ba1e4c3c886210c460fd40d783d30322496e42b888b0ffd496621d8d0d03160e041c782c9017a151c2278d151a6605743c7878d054249643cd881d04b60bd43965259873605743c987910ff221440c983d707a606bc26c83f5189a18ac71f4c4d8f261e442fe85ff1899495e21d852b0a8e113c6fe8dfb24a70e7492952558bfa17fc66c525389b249461eb8491249f214447c8870817b1e3c3c680bd0e5549361d6924b908a1e5c3cac795001148360fa8188998700540b54b8f82ba48320c7d1f91c1502f63c7878d0a56151c0c78b8f017a1cb418a8cc28feb1eac3fa4cc382ba37f46fb8cc30ba6176c7008dbd002a123e0da839d0f221e3c2e6889b11421e5c3d187eb10ea05a4247923784d2127435c4cc39bfa0e746fb815d198638228efc39d1987128c91e4b8f971e02f605e85d0971f151c0c78cc30a56062c0ae87930f1e1e341c9838f071217742ec85d50e5a073418a8e071b7a0a5c7048e011c0a19b40da8b8f247e2f2a661c78f0f1a37f4647c3150e5902f63c7878d0e5a0c5405e4c8d803610d41e44c21873a123a4efd1e710dd02f60c785470a5605746fe839d017a277c54fc49110ea1e8c450839d0b99277e0ae8dfd1c0e2a7c0c58dfd13be133c3c8878d0b8e16f42da839507260e241c08cc30bde1b9c610801f001a033c01180bf044a117409681dd00ae1082610cdfb1c0238246fe87910f1e171c2e185bd099a37dc20884a307f6323c64686951841330e2e385c30b6a0e541c78381059217d4015800d01ca007c0a3841b187b11441f64a9f9c120e742e7838f07120a5c00e8e050b9a226c45087970f46229c4568875091e124424e84a31bee0f1c1e483f5084e277c700866d0c021a4c31a49df8bc6179470584d91bf502f62a3878f0702063c6d08dfd073a173c0c5815d0f220e4c35a86b704d2132c14a80bd1bee36f40068015004608946ba81dd0066078c12ac00923be05aa0c7c5470a5605743c8878f0f1a277c2e7872d05ea2a7c6618d191c8a1ad435b818f05320a8472385ef0bc61b9c7168e3f099e0e6c61e82550ffe1e9c42b83d507f6132c70c4c3d8406360401189db817a003212ac15d249606420c7c5cf0f1e1e4435b82690d6a09440c5815d0f26170c2da838f0702095440d881d0f2e1e6c42287f910a2237492682c91c8e276c91b84cf09fe38fc36886cf07c60f7c61e818f0bf617fc6184c3d8c8a190461e524d8b9e1e3c3c886b702ba178c71f8193249706d414a8dc493b748bc6c0849d03160e3c1c082c913b648dc2fa802708a210841f6842707ea0ebc1d38e189a33173c3c8878f073a3464247849d0d6a34ba917c15d245d49263c8878d05320a843738e6e9a33173c0ae87910f1e21dc3d3882104b209a435b8d2e99871e443c78e431cca0e7435a86b7093a09a46614a9f85ea14ac0ae87910f1a34641ce8a9f0b9a48a48fc88a11cce0a643d186e710ea491e2678490a48b0a84921c4d9246549060e98186a40b0e7434a869319870964918848e9963222c43b4a9f9a320e7454f881f0f462f8e45091dc953f0e0417a852b031605743c987910f1e1e341c9825923fe48fc9208ce919de190431f8c171986075c1128083083a2f8c54f8cb1008218c46aa92051b9149061ce8697247948fe1ce8699247b173424788a1247722fc43a5239803a062291bc5cf02ba1e4c3c8878d0b8616d42f284ff1c5a276c0c98195035e18ac1fa83d30c8619146275235844a0782916c4070c41484e2e687f911f222724f0c01f0019277e2a3852b02ba1e443c7878d0e5a0bd42e889df05320a843728e47073a27843d1920a93c30e743c8878f103e21d412c848f04d2127435c8e6f23fe128c6e785dd1c4d277e128818b0f261e443c7878d071e0e0491a82c9245a0e641ce89df13c2278c4f28e191c8619042ec92130d2a391291ac15d0f221e3437184fd099e48cc716839b23f148ce1ce849104b648c643b888b104148be101819493b71e443c6839d13c227944ed86c31c8d48b60ae91f8a45706d40c9522982ba0a848fcc5cd23f2096a913c01b001948963c8878d244713dc37152218ff21e6c40e825aa43f0074063521d8f221e3490dc4f70dcd4866068800ca42f173c3c987910b8e170c2f284130c55485600e800ca427057412a9211832a483e8e7881ca41b0a8412d520b91421732904c81b240f23d43f5520587260e0400c81f500ba0774112807f0019480e8ff9201a3f217328ffc26f04b11ede47a87b6a3fb1e443c784bf0d6947ee12c91f9914247de45f881ea3eb178c73351f38d9230628f8c6c923df1b1c66251ed8f221e3c14486b6a3d737040da8e1ca3d3009c00651e791ea21128f2c7910f1a26ac4e586c51385478e011800ca3c30a2c35b51df8fd623d43ca51dd82ba17328edc5cd07ae476644e91d791f221423cfc79f23ab227c2e64be78f221e3c5f38c050d2a301a8e9c4f50935474646f889ea39f23e43fc51cd8f261e3410c8662a3970fec71051c982ba06528e3c5f10dc947160af8254a387057c12b448b873a122a8e0c46d047217f433e51bf87260e3c0cb81cca37b171c2e183d90821) (ReplayFast.packedGroup 6 0x1e343c88c510f1e314c4638695183a047455782df0f26313c35f8c350bf2144423685c70b7a0e4c1c4843903f60e7c0b0816d08022e6c4328239037e1ed440548c78f1a1e44628811d155e0b7c4638793189e1afc61a85f90a2211b43c78c530f06171c2de8e5b0df218b44768c370f62218420088e9073e10e208ecb450f1a1e4c627879118a21afc61a85f90a221e3c629878307260e2498f8c43016a02bc60e8af106520b6437c811d11ce07ec3d6816125d1310e5a2878d0f2231443c78c4318a54c7e4638b450f1a1e4c627879118a21e3c6298bd50c5e396c621c6952681231e5a2878d0f26313c3c88c510d7e30d42fc846d0f1e314c3c186911886174c35b931f17aa08d4317832d0cfe231c3d689030e92158405d8af0a63f310c2e987910f1e1e4c35f86b70c561a445a2878d07260e240b681fb263e23a601a878d0f26313c3c88c510d7e30d42fc851108da1e0c16f86f911d21ebc08e814f0f822bc40268a890476027208ec0350f1a1e4c627879118a21afc61a85f90a221e3c6298783264604743168a8900a230da621c691168a1e343c98c4f0f22314435f8c350bf214443c78c530b8e16f4725862f0c5a2f5461b8c43087200d4028805715122bc408e82df05b22abc9a0c0b51839310e2658b458f1a1e4c627879118a21afc61a85f90f1e314c6218693168a007c1e392b90bb2393a5a2c78f0f1a314c3c88c5118861a4c3c98c4f0d7e30d42fc85c70b7a0e3c99f8c37087200d49a0932d1cb618bc5ea805100aa015c5448af1168a0b7416c8b9b183a003401492f2a68316f42e3878d0f1e314c3c98c4f0d7e30d499f8c37087200d43c88c510bf20e4c1c78e4b0c5e2f54028805715122bc45a282dd05b22e6c9698c1ca65b1e443c7932ca67f18b41d08e1ea67b176499dc01f07914ce600b933780560032994c017001904763c7878d18a60cbc2b08793189e11c411d81510f2231443c1839502392d163c7878d18a60cbc2b08793189e11c411d81510f2231443c183950d26143408ec6f911ce23a43d687af0fbe1f04448811d013216b407a813300ca4bc45a246bf8f1a1e446288793189e1e3c62985c70b860e4c1c793290bee17ec5cd8d2308360754317862d0bba2f5461b816d075e307435f93358d2a34ba999c09d265f1f043d787cd01d54ca63c68793189e1e3c62985c70b7a348c317862d17aa30dc9979329087200d4028805715122bc40a8823b0ac20cbc99287bf0f5a1f7c08f533180520032997c78d0f223144621878f18a61a4c68e8d2f265b174c35a5325806a0144544815126494cae8f3884ea6531e343c98c4f0f1e314c1d78c37264f18b4691532588e20272991c32f0ac21be43a488e726432414481531f816a2aba98ed2170c454c6e349850d0ab21be4256c4ad258e239a98cc7f3262f222c4255315875e10423e9c7b50fa54c4e14a86b6a623158408f530f8b9a2114986c8f511354c2e1c48381017a0c62984c5db23d94c1e2489305801221d445f87a0a60717a433053018f1e1e3439652ff8bd60fca97ec139021d4bee90981948a971e3c3c6872b0a9602f23cdc8010f360f5297cc4f507e54bde01583f2a5eb1e342cd85caa5e709140b681caa5c711ec97152c583a6074412292c4a5a316d43c692d0a5e30e042da8146a5df17541e452ed867e077a975c5ad0ed6243444652e182aa15a497052e9904a09e2973c5dd030d4b962eb8186a5c70ebc20952e18b1e172a96dc4750b1e4b6c2e5841d0a3e0f22347c79309021a3a96fc19903954b763c9868ea5b7158c2b283c8a5b320e41bb52d78cda192a5adcb5b00de01b45954b5b96b601ac5fc52d5839607542f381aca5874b0c1bb52d382da0752968c66308b94b3e3da8898a59b1ebc47452cb920a203a95ec34525794b260aa857300ae04b2963c90510f522563d988950b594b162ed8188a58720dc486c90f12194af618e82cd04a60ddc95e8272a583241441252bf86ee4af6412890510714a8e01692a28faf237c3eb52bb8b72106a95cc5d5078d4ade10a81e0a56b132c14b52b38c3e1c4a958c35903c137466e88dd3072d4abe08f82790fc24ab64758826a55705b419c8296a5530ce41228396a54f15c43ab52a5851a07040c352a38be606b2950c3b10ba14a7e1438264a53b0a1c05f529b8bd217423ddc07b0ff6237c3dd529983fa4a4a94bc28704c54a563b885e90dd54a4e18a81e08edf1e142c3876ea5231e143b7528f920a1f7a946c78b0cfa0ddc46588cd10794a2e25e8498a5132414463528790e64a1646f88faa507101c1f5528183ea016293fc5db0ba121fe487887e90d323144878868915b23d4456527d8f2e22b431a527b852a062293cd213032149de44e85cca4eb14d4929527387260e240109271803607ea5d1c5c7072a0e4c02880a4973b1e4c3c88ba5173a17e45d140bd8f1e1e3464780bca4df496c1e9526d9116215a3cec79d001149ae14c80e48f57200424887ab10f149a690387f6a4cf12f424b52558f261e4492a526580121e963d387a4a4c71eac400525790020f5c3cdc7ab10b102f605e815d0f261e443c7878d24ae17a4395872d244a198437186e50a560bd421d84cf0532113c931825b24662074716879b073621441eb52639bfa37ec92cc39d24a1495e05e87930f1e1e3492c85cf0cc2198c395872d03fa)) (q (ReplayFast.packedGroup 6 0x2abe014800b0f221e3c01580d1019e047464085c30b8e104c34887910f1a0e3c9628aaf156f170c2e3841305a623243c9878d0f06328c5d88b07193218b42fd8507264523a613a869100c60a5435980b5005223a255ac7930f22170c2e384130c561e34557c8c9194d23a63c987910b8e170c1c9838f039623a498e841a91d30e3c1c981cb0f261e443c6862b04ae18b44748ca717a22a4e2fe8d1c91d30e3c1c981cb04ae1e4c3c8862b0f1a1e0c5058bb1160e2ad416e85fb11d1282e2fc8d1c84af1e4c3c8862b0f1a33ac5e68ca30bfe347203ec62d0c662f82031c7930f22018c12b8af10fc201f42e98275001a4c74412805b1137174c3c8878f265a02ec35b47978f261e442e385c307260e3c0e584130bce188213ac4cb267901f6578800d11361e4c3c68caf0f1e32d4557862f17b21f8403e804d152605443cb825104ae17dc3c88cb30f06282c655850d0d2609d437c8c2311de02b43d98ab715131f44073407d95e2018c3c68793195e1e3c65a800d0fc200d43c88cb30f06171c1ca83931616016c0a68561065e047c3ef88250f5a2ecc41c8239014e01fc03e8bff16c60d4c16e83769417095c2fb87910f1a32cc3c78cb50f0602bc05d8ab71846145413a48258b8e0e541c9838f1512072a13ac695065209d437c8825120a239a44dc7910f1a32cc16f82d3156e033c08e47978f2e018c1c78af107264cc40e547978f1a018c1c78389052e308c3c88cb30f1e32d434a8dcd1766058c3c982570c560fd45068e091886188c2ea8e23075221143cb889b14161732557c0630f221e34659878f196a0e3c1c48aaf18a60a5c5ea8e5a98a7314c0d782570f261e443c685c30b6a174c31185e50bc647f471984ff1cbe390426c8cac98a7095c3c6879119661e3c65a8c5319561a4c9968e5a98a7018c6e482570f1a282c506879119661e3c65a849d18a6387c00a8c5104d21a5472d8c818ba61ada629caaf00c61e443c68cb30f1e32d46298c230d2a132c72d4c53871e0e2495a4c51875a4c640b44aaf8fc200d412b87910f1e2abc72d85d323c11f8603187930f1a32bc3c78cb507120e4c3f04c1d842e06a2578c0630f1a1e3c65a8793195e0e4c1c480170fc307ec5ec862f1a451f1e3da87c684af1e443c68cb30f2632bc12b8bb30bf6347212bc06307260e3c0ea40638f1a1e44659878f196a1e4c65780630032095c5d985fb0fc22f640c2862f0bae392a413c3cf101f47642e647e183ea018a13cd289101d095e03180190f1a1e44659878f196a095c34a8693184632ac0b680bb00c1095e0318019006a05843c8878d19661e3c65a8257152609e458580610ac20cbc0b68c2305b21efe0a692ae84f3018c00c878d0f1e32d43c98caf009a2f643178e5b0bb649ea12bc78d0f1e32d43c98caf04ae05b45ec862f052a396a12bc7930f1a32bc238823b02a2018c01a81610f2232cc3c78cb50f06308c19482d904ae2adc13c8825104e1eb43d787bf10721f8404c837715e24c445854af180ca1e443c7878d072a048405792f10d722d8c0988db084af1e443c68cb30a2a0b643c78cb5065205440b08279104a1eb43e580e680c71e443c68cb30f2632bc12b85fb1766018c578816f02e21e443c68cb30f2632bc2fd8bb30bf230746404c4f8a2a03aa60ec5f70b8e170c1c9838f083610640e983c90be6132c72d866d239a3992578c0630f1a1e4c657878f196a2f643178e5b10eb176c14a923880c71e343c88cb30f2632bc12b85fb17661e8c549878f196a1a543498c23195605b40b98bd900c62bc23d1c5c7072a0e4c05442578f221e34659878f196a1e4c6578c1d1846314412b816d189e2f64585862f1cb602ec3498caa84af21d40e1878d183a308c2eb8a0b141a1e44659878f196a1e4c315862307ea178c629869319560e3c1c082870592047497482571bce0a8472f42578d261cdc2e6889b11421e5c3d18845074e4c7c6ec8df1097a095c6ef531f8f1e1e3415091fb1ce94ba63c7878d1c0a375439b8e0d23f71cb4688c3170179314e43a87930bae1e44311878d18a230746118c43050e3822628c78d183a0a546114c4f8f1a3074611878f196a1e4c65785c7072a0e4c0b6817317b202a40318a928387175c3c987910bce070c3114c37986e379a60ec7910f1e09a443a85d70d6e3072621c251071e0e042f385e31bda39bc61bc2c9186b0a8408e4c1d8f221e34659878f266a32d243ac7910f1a32cc3c78cb50f2632bc725862f17b221d42ed817b1c9e2f5634a8c2290eb1e343c78cb51c96282c506879119662f5472786950e6e307472a4257903e21d412b86c7091930763c7878d0e5a0bd418a85cd23f638025eac78f0f224c4a5a2c89b0b992bc605d8b0a955f1e443c68cb30f1e32d434a8693184632ac05d80b516162adc0a68561065e047c28a82df01d61f7c48287ca91971ec44654a89804a029a474c5152645018e08b81e30c5e00f40318d548c5718ac2e786289193345468883fb1a3921864668860918f0064006480b87261afe1c781d2823b1e343c98c4f0d7e30d4236879118a217e43c78c5310162f543178783046a19fc46487af0f9a047455782df029e1444073480b8f1a202c61b878d0f26313c3c7932718a5202e3c6879118a2047455782df029e1afc61a85110f26313c4058051151208ec99793249017) (q (ReplayFast.packedGroup 6 0x25c3d687df10721e343c9804d07120e4c08d81fb17c2171c1ca803d0fc91f2e2ee83c6885b13dc12bc2c10dcd046e04b87ad0fbe1e3c3c6879319da15840a6804d0f2233ac2e38395072602a454e811b0d2a30a4544803d17c205b412b878d0f26025c3d687cb085a333a08dc7930f1a025c3d687cb199e240c3ef878f19da0cbc2b087830e8a1c543c687930b8e0e4c1ca804d01522a743c78ced065e15840a685bd0b6a2a2408d803f01ea1f8421c84cb097a153c722853519c91f2e3c687930b8e0e4c1ca804d01522a7443d87df0f1e33b42b0814d0f2233ac2de86930a1a2a24257803f073e1f2a41cc78d0f261e3c676832f023f158408f442d8f1a1e4c2e38393072a01340548a9d012e1eb4433878f19da158441c839f075e018c01f846b085920e63c687930b8e0e4c1ca804d01522a7404b87ad0fbe1e3c676832f0ac216f408f803f0f9710e43f0411f829a047a04bc78d0f2605343c88ceb0f96025c55c851505be039a04bc04d0f1a1e4c2e383950726025c3f2c0a91539025e3c687910f2633ac41c8cdb0a0e223c3f2878f19da15840a6804d0f062f4c1b682d3023a032c5bd85850b5a04dc04b8cf897a7239c3c68793189e30a43c88ceb1072336c283878317fe02c437a86c7023a2f36067800c90731e343c98c4f1852239c41c878f19da0cbc0a6804d0f2233ac3c185c7072a0e4c06680d316f60474169834f06ee2ffc05a80a9199e2a74286823704661be45e68be10bee2f4a627c8390fca1f2c3c7878d0f2633b4197814d009a1e4467587830b8e0e541c982d9189e2ae465585a10a0e336c06680d316f604741a78377026e01940528a9d19521e4c3c6836f012a04dc0668b7a99571e343c8879319d60b643c78ced0d2a1e0c47386f9195632a2657c4cb087132ae2fb878d0f221e4c6758269022e01342e3839507260e3c0548a9d007e1f846558ab503a60754656c029242932ae2e385c30836007c1d780c69953013467c4c4f85b205346274c818f221e342f882bf0dc9201e466880698a7005c0fa818498871e3c3c6879319da15842ac8b1b0176333a611c7910f1e12ec35a47cd91d61f323d7c83b06ed013600b804d0019169e2ea862086e71e4c3c8878d07260e3c2f086210bae4b7c331404d8f1a1e443c98ceb18462ae416f8515006a1e3c67683890b4e0dcc197832d16362f8409092c9009a018c54e846b186d169e3c687910f2633ac6118ab905be145401a878f19da1ebc2d385610aba2c6c0318057009e2f8454e8233186f053c99947c18f9a23ac3e04c15999e02ec61447af8f1a1e443c98ceb18462ae416f8515029e00d43c78ced0f06171c2e185b5072a0e4c1c78029004600ac07380a70f961f3454e87ad0f5e1f7c433883b11222a2458d812125e22dec61b85ad0afe16242c28ce51982336c22e841d01b6018c08e842d069e0e7c1bb8413045a328c12b8c151192072c32e85d70c4130de3c687930b8e0e4c1ca80a7153a170c237846b1946018c21a841298471e343c9879119d64ca406780d1023a1b9c66d86c71a652ffe3c7878d0f2633b43c88ceb0d261a5466780b5185120c63da88309053243c4144be591de1f4644b87d097b315842d64bd5804a0032578c2c70dc92a26197811e8f671ecc0a78a88956b1e4c3c68af10bf22ad2578c7930f1a2bc46514bd387260e3c9694bb38fc622323e1c7cd11d622423d8c7b10f8522263da88888fc7243c3f14b63803e4bba46ec8f911b923a618091f88f4f056c0af8dbc8f2f1e443c687968f431e84004479789fa1b8a03ec27500c601f43cb88c90b86171c20987a71a4520967198e4109b2397a3cbc5c30b8e104c3c987910f1e174c31593130f2d1e9e3c9878f0f1a32a43168ca280fb1e443c788e90ba61adc031882511d2174c2f287930f22188c31083f5035e2d8c3d38e1f052a01f24edc6b713b61ad23d3c82500c61e9c14a8d2300fb4ca41c9838903f601f455747a7835e20943c8878f0d721274691839902be018c3c9878f0f1a10ac5e980150756212c3d387f31766059a5e9d329242a35025b1cbd3104a018c7028df708562d8c6a588c71b792f4e3c8878f23c12d8e0ad882500c61e443c78399002a2d8c24e83ab10961e9c3f9816904d21ada5d9c6310c6633b25b1c7910f1e1ae41458e0508564ca46a54b0b9c0a397c1c78381186d23a641288e900c52c1e058800c956b17fc5e64a0b8bb6061a474c393071e23a490a81d491d3171c2e1841b0f221e3c3c682571a4618b4677889b941632a2412c0630b8e170c1c9838f04ea2094474889b08362ad401681d3264e095a55ac27511362094474806307260e3c55a802903a52ad62e385c308361e3412b8ab50c5a23247258af18bf62ec255bc7910f1e02bc05686b89137226c41248e980561e3c3c685c70b86104c44d88c91951209647482750f221e3c41282950bb61ada412c00b00c6209402d8aae904b1e3c3c6879119de1e4c67685c70b860e541c98825014e2f4c013807f010217ec2098c1b0cce331c31586431c992abe3c7878d0f2633b42e3839507260e2405481fb15422f9402086311aa923a613a800b0d22018c3c987910f1a171c2e18393071e23a406080c700520a540e5802b01a2033c209811d265a2adc6758ca7267e3342474c2750016018c4748aaf017d01f63c9878d00f9) (ReplayFast.packedGroup 6 0x31642fe85fb18b54c760af88e8a43b21ec90e92eea62b008c8fe531387020e3c164878f1cd637a47338e071c86057415084d9023a312438c93118e2e48ca68cd2051a314bbe2fa8393071e008c00692ef242a072a977c01f242d4ba60ae92fa986b0e041c782c91c6a38f471c8ddd186a37ea972c5cd00121e9445152df85420c04910521d870221ec1c4821f03c20c64618c3950b8e0e4c0118139001a30c4045487b8f221e342e385b507260e241c08d6f1afa35d40ae839b10f617a4112845d03c20bd418c921d1b024b5496f84cf23c3478437352df8736057454f52d58a56109290ed21d25a71b8493d4bed8c8232fa56bc7930f1a2fb4600487b9b3a35d46be839b1ade05743c785c30b6a0e3c1c082c91b3248e4150811d25a621ec27f8d8109b2312438c91f890f717840ae8d851afa171c2e1927b0a92133c211849910f6064c0d79315172121ee400883511c61ffc44588571b0a36641cd83d50d9e0fec43d8ad6a5a736746ba838907020c646b281e106024b160fe9220a48730ec3628cb899b31e4c3c88cd90d8a31125dfc793177d329e15e80e4994338047178e5100fa490c71f4c79956a335262ccab50f261e445e88719173a31e42ff8c5897a31e4c3c8878f19412f2e3c9878f031a19045e5871717892efe5df925519252ad63c8878d009a2ad45e885fd194d4a1e392928709214ad63c88e351c9a399c7218b9109b22f0c3628bc124aa3252957c00d04c60e4c1c781a502e64b525fdce372612370a5c1c7930f222e0a5c5c5fb0bfa2ff25c2c78f0f1a2e345c5871717092e1e6098b870bfe2fea944c71724a149ee2a4849aa4730e041c782c91b1e35bc6cc8d75186b1d6c61a51fd827203925e1c7910f1a013466f85fb178547ce09c8023001a043405580dea3c30a648fc4c0f90960ea25c1cc0f170617ec60651d9809602a270fc4cf23b531361cd83d70012214447c87989867136454f4c31802e02a25c8c7930f222e446268c310bf630ca6e4c877092136c61cd8e751c1a392415084d91aab1eac0ca4d4b9a660a846864d419cea48447064d239bc601f45ccd2211c0121ee43d8d7897231e4c3c88b97173217e45c84cf98bd617846594ced8bda17844054ceba426064a5dbcbb717f1311e0068263016302c406e4b95988a2e542fd8c4699b71c646244bb799b619045db8cbf0bfe32125d4cbb7177217e45d44bd18f221e3455a8bd099cb1d6c3264be18f221e345f04bf98f261e446028c030bf22fe266dc7910f1a2ad46624bed997a190465b4be197c2336c36286c317d9336e3c6879117c204743638c1099af008c09c8092917323e445c4cd5871e0e04164807d023933462fc8bc0999f0a846fe4cc799aa1c6466b4cc1914a173205bc265004604e400680b7021932d626783d6994333a45e585ff194132ce2e385c3083130be3c7811d185a1c5c6174caf8e3a1c6c1b94cab82720452654c5cf00360f12627c78d1396173253fc63f14fe01b45994bdf97ae1c645ef4c438c8a190c0264c2982ba49e25b4c06d00de2cc2596c7930f1a2db45b486411659308e2e68c1ba3b20f4a60acbf9191619046424a8d96b62a32075c14d05b603aa5ffc6af0ba119fe3c582390bfa19fa5f7c24701492f962c8878097c32fbc8f98c0e882f121412780a6882b10542e0841686870d0c3aa4bd988f615942e54bd38f1619f25d9c78f05da1a9c3874747865e1d1a5bdc5190b2a11d42e54b7987160dec2f985eb04492226011808a8fd316b45d981368a7305342bf80f9026a14e444487e881cf14240734b59803a4b9258dc14d0f0e2f62557c4bf09311f0e2d687c301cd0dce1b9802316362d64557800c9637005c58d4b59803e2c6e58d800c8f371e6c0c94b1b80460dca581c21703c1169e20385a695af364c6c286ef1b31226e16e81be86e7226c1b9801f155f00742e3878f0f1a16f421c8aaf19692a8621a805a86e70dcc994489b801a0dce015889b0f1a1e3c2e38393072a029c5508ad70f261e442da83810c560dcc22e8b0303320892581c78f0f1a331c0268c1b0c862c6a44dc78d0f1e01343c88cef15ae226a1b9c7930f220dcc3154ad78f26171c2e18b0308760f7456b84190bc24b440fe87930f22171c2e184190826175431181991a2a49746844b038f1a1e3c58c8aa10f26171c2e183930702331c581802b0052106458d82250bc2198258dc78f0f1a331c3c98c1b0cce01bc6c747c5912e1f1258cc3950b8e0e4c0534b038f1e1e340268393070218f43218c1b0052089256bc5c70b6a0f7422e4099847611c404c4ab9803e0f1a55bc5d3153b178c2e849038c1e1742473c4f501bd21ee2ec8c2290cf053c16f851501ce2f9437c48398b8e170c3f2c3f307da179420d47e18cda379a3efc5d90ba112be2578b19160603f456b44af895e2d6407c8c768f6b114421247ad8f6a1fa2257c0fb01ee2de204bc18d1bc501f66f18e5105423802026c7e100fa01342de878f0f22171c04b8caf0d71025e3c68793012e2c6c3f293370f261e3402685bd012e2c6c05d8ccf18861f943c88ceb156e2ae416f851500fa1f7c3c185c70b8610e41cf85d9095e0f1c43d84190f5a17dc47386f88fcb1e443c780b701721ae23f0c7df1a5d01f63ef807d1a5d1f7e3c68793012e2c6c3c78ced0f2233ac34986951829046e00e91e2812f)))) (q (q (ReplayFast.packedGroup 6 0x3342067c00d019e02fa5fecb5f17fa01ac5484bb18b6a16f494981e10626153c0ee80ab00ca171c5d885e119cf11742124bb18b8616d427f8be10b7a153c3c9878d07260e242fa86670876108c5d88c3d80aa07ea5d8c5b50b7a153c2118c3d07124b24055806517460e4c1c781cd19ce025c5c887a39c5e39546d492751c7d025e46487910f1a1e8c55a80971761339e1c98389154207ea61ec5c70b8610441d78ce68f471b143648c9481571e3c3c68c3d0e56151c61e878d0f1e1cb418a87a31aea0c5c05585f11b32057c2f98d7d072a4bc4395852b05ea170c2da84ff1b021364919829913b700a407247a38f1a1e3c61e872b0a8e02ac012800d003a4cfc1c780ab187a1e343c7872d062a085c012800d0b861e8c06583170b9e1e441ca85bd0712276c00f8017052e133409680c2a67f02ac012800d042e07742f3930d87260e3c6c781a4a55f057c12d525787360f4a673c5cf07260e2464681fa987b30f41c483810156339c10b81e1063248e60129217801a480609c87a38f46022a6c7c16f03a9339e05585f10bda179c6734c3d815617c42f685e7187a339e6ce8d8f1b0a36643ad8ce70099474e5df8c950bf62eaa6b2c39b0732384a3f5c16b0b9a4c343f54cc983c206841334c3d8156085c01282bd255d02ae3c7878d015630f4396872b062a0c5c05e8d6f1baa009c0af8c9f0a8e377c1ce9200993f37540af82f50b9e1e443c7825904d21adc6f691ff242a36ea61ec0ab0bde17ac64f8c4b004e003466484f5092e30f4671c3db076f0edc41c4cc9804e00342de85b508a210942a781390f46023264fc0ab0bca171c2e18c9f016e35946648ce31b39359664f80ab016e17bc2f285c70b863664671c02708a2003421084f5092e0fb41de841a9993338c64f80ab016e17943ad804d199233f66c28ce78cda362a671c0ab193e02dc2f58d8f1993009c0068451084213d424b83bd107102de2f585bd0b6a0e4c1c0854f0626078405b8224993f02ac8e980ab0bd617bc66485e50f221e3421283db08a236746c78d851b3236046b2875b0a6a013467385f9193d33261c98381062632ae0f08cab0449123e007815d0bd6390c2f28e4d0bde3324984848f1b9533267218e4d1cce1e442e185bd1cca007c37784cd1c42128c6644c4ba4723672617cc2f195e1e3c08e8c2f0e32312a058c7930f1e0134671871918e102ae2e787910f1e1e34055872d05ea0c5418b80bd1ade37746ea839b02be008c006920104b209a435b8ded23fe00746dd40ab815633f490b80b11aa30c4c644c2c104cd2eee5dd85fd1911214e99e8852816302ac67e80b1242e13dc92b4bc58e6e17343919285113d2e162e79273078902c690b85e30bd216f42da854f016238d471e8e2f1c5a369c29a880b19662f1412bc66d1c6502c62da85bd0a9e485c2f187910f1a202c5c28df51b6a02c42678256816305742f48e6b0bc639546598d510dc2098c011800d001e1094211843b189a00c46b08055016207726a8cab50f221e343738bbf05322f2e320863f19212e162f18cb3101617a492b84cf0dc2098c011800d170a02c6011800d084a02240584b85801e0774212842300aa10ec3c893411aa22f2c5c28b8b170d35466f18da9267e35425e5cab5172219045e58bc51bbe14d46cf53419bd236b46ac933f82ba00c4626526f809207ea92bc7910f1a095a648c39b24ae472260ac7930f1a3052637c78f0f1a32646488717192d31b61cd926f23912ebe3c7878d175e32bc637871718d94cf646f88baa5df0c4c05b5217a42e087c9774c9d978a32742fe8bc6a5a7377c93a8d9ea42f4b4c2fa8023242d4cce3ad8724a42f4ccc90b5335839618aa90bc00d03ba0e4c1c4927303f605bc90b5333801a0e4c1c792270032072c90b51db8876476a991c3f5035e18aa969c7930f1a087c22b8666a43b21448eec8f9113a4772663c5ff197d2ebe3c7878d198e31a205ac0b501c121ee3618bae8f3f1c941e7c79f11f502ae3c8878d10f648749698023079e37746fd8e2d02ba0e7405586e7053223a409c800d2646037a474cdfb1c5a0e7471e88e91b4d02ae716839d02ba008c26786e1186204e400680dd0156043c997c52b153d30c6716839d1c7a369c29a8a9e879f4b4c01187910f1a0e6c1e78139001a30c437380df053202ac3d1810d11120bd40fe932d1baa33860af91f89863008c00681390736178c2f484cf0dc230c406e81fd0156043c29587a3011a10ec6708de31bd2377c6f3866d0922192c45c88708f47005c3d15325953e390a991c0ab021a31de17a91f8879f0e6c96985e30bd21e4c3c8878d0b7a16d41c483810632153c99182990dce133c69d93251bc637a46ea8ddf1b3e14d4180849118e231cc63b88710bf218fc47c8851079d4c9664d8ce182ba0e6c8ed4c9b887610925e2c7930f22326c67085ff17894c8e1c48381063207840fe839b26464cb46ea931d1b3d4c8e1c48381063207840fe839b25d237d2969c5e30f221e3499292d31c7a37ec717838907020c649918da6a64b1e443c6932525a74b4c90d4b878f261e445c353258bc61e443c6838907020c640f081fd09ee1b9c14c8023001a003c9949325265a378c6ea93231b3d4cb61cd92e8a64f0c046d45325873637d46da8d6102ba00c40ca87a580121e943ff532386021e444058cb3173a) (q (ReplayFast.packedGroup 6 0x80c604875b1a2239525b2cc150f261e445b28ab4973317ac6934a6b8f261e445da8cb719722b5c2fd8e4c942302ac03285f307020e4c2f582250bde17943c6838f07b60f8c6418de31c9a39441018be118220b243ad8b9d1ca9033e2e185b5019e17c427f80ab00ca1e3c3c6839514221cb418b92f1005229ac0d080e494d7033c2f685f10b8616d427f878d0f1e28443968317072a02ac03292f114d632642e3845d08421e4c0ee8ba31732310c53f8a8300da2ce25ccc5b50156019406785ed0f1a1e3c508872d062e17c42e184ff072a4bc453580291932179c6aa8b99033a03925ccc5b50b8e02ac03285ed08ba179c3c9879119662eda5b2cba918ca2fe2535c5b50b8e02ac03285ed08ba10842f885e70b9e170c53581a10336075c5cc8b2f19062e545e1841117b610d40c28b65088618fc66c8e3896cb1e447338e571ab2372c36281e917b92cbe71784431c9929ae055806503ba2cbc5d18a6b152b2d940358a94942316d42e380ab00ca033c2f6845d0be2179c50881e1033630ec6aa8bb1193232cc62c8ab50c7e2e7a61dc0cf142207840cd81a10b8616d42f884ff0b8e02ac03285ed08ba179c61d8cb319064ad42218e2e98771e4c3c8878f0f1a318465b8cbd197232ec5da85fb0e3239525c5d243197928465c585c30b6a033c2f884ff0b8e02ac03285ed08ba179c1c48381063228446aa80291966326462481a118753126014800d0bce1e4c3c881dd1892067455a8b7f1886190460a8cc7175132666688e66989300a49864a1197160e241c083190b8616d406785f109fe171c05580650bda117450881a1034630ee212810b01c92f6e2e385c3076610425ccc7910f1a32f465c8c3b17b61b1472f4a1197160e241c0831905ea170c2da80cf0be213fc2e380ab00ca17b422e81dd142210842128ba302162cbc535c06f00ee29aa508c7910f1e1e3465e8a11197232ec56b8e671c0e390c73586c526212e2e0678cc9173a16d406785c7015601942f6845d0b7a2a3a067c78d0f222e2c62484cf0dce0a64055806507020e4c2f4822503c20bd406785e31966202c64c8b7f1732378a64ccb8b0bc6202c65980ab0bd2323c1018d26989302ac032838107262e2c2f4822503c2033c3c7878d18921cac18b852b261637746ef8b8924b13126055806507020e4c5c585e9044a07842da85c708ba033c2f1878f0f1a0e2418c8cb3101631245bf8e2f1c9a395471f839b088630249448c0696ff1e445bf4c49815601941c083930bd208940f081dd0bc6323c1018c491c9a1b846414c8f80ca0e041c982250b6a171c22e87930f2237a46f18b89182a2ad45d48c658c82331a624c5b50b8e02ac03285e908ba178c1018e4d172206345d4806f00ee10842128ba3021629725d4c7930f222ea25c5c0ab00ca0e041c98b8b044a16d42e3845d019e0e3c16485c309fe1e443c7878d03c20bd46248c3517764c4c5df8bb1088605741018be1181230146038e0b1c8e1c5c68c4c49815601941c08393171608940f080cf062e31249858b88977701941c08393044a16d42e3845d0b8613fc61a931308862b5a5cac7930f222e525cfcc590f221e3c5dd8719173e17ec6324bb19c7a2ec473a4bbf991e37c25c5c5e1171635540678381071e0b24659880b19ce31e25c5c5e10b8616d427f8b8b1bc632cc64c4b8b8b8616d427f80cf07020e3c16485e1177e4c043c7815d1966202c63c8c831716395403e8cda978f4c7c7064bbf8b8616d427f80cf0f1e1e341c9838f178e1cac18b852b261637746f18ddf0736124443888f910a20f541fa81d3177d2f6e3c9878f196e32ec3178bda9aab38bc72884d91c7d339e5c886c91a653126067878f0f1a1cac18b852b2616377462a8df0978f0bd42e185b509fe033c659880b19062e2c0af8e0097170e041c782c90b8616d427f878f18f2320c72a807d19421c5c6244b899bba110c6f44b878b6a171c055806519cd2cbe03283950b8e0e4c6008b2f00da029c53e40cf815601941c08393019e17a411285b50b8e11742de8b9d10f52dfe5c38b8b171217e45bf40cf819e34ca5d6cbc70bf22eb264cc80b190532561898266991f377426c8dde99071e445df91d298ab494c6ef40cf8b6a02ac03285c70b7a0e4c1c08b9d019e2eae22e822510f72a3c0f040cf819e178443d9297253e173c1c9838f03ae09740e98182973b1e3c3c68c8e90f7178406785cf0b8e16f42da8393071e07740f0929303ea0c4c2a784230872008443d825d248121ee94b80cf8b6a02ac03285bd07260e0406782250cba21ec0ef8315151f0c4c2a7842490f70e4c1c780ab00ca0e0406782250bc2073432e863d03fa170c2da84ff0f221e3c0eb930104ce0a6467c84250a5610845d1887b151e2eac6ee8e2f1c7a370c55a81b50d862e745dcc719179d2eae1c9838f039a1e441e684d91c9238fc6ef8dc518b206d42fc8bb8951f0e4c1c781cd177e38bc6f18e3f073605746aa487b87260e3c0e68791151e2eac26c8ddd1c5e21ec6e14bab87260e3c0e687911c7e377c6e2887b956a06d443d4a8f8f261e443c7878d190632646498c97192a2eac62a8a8f08c617ec16e823906960c8c0a8928c9763136472440cf83ba07849498313176209740674cd19c6a136472140cf8b6a16f42a783930712108c9648c3d019d2efe3c88bbf24aa) (ReplayFast.packedGroup 6 0x38bc03e8c90854702dc055804903ba078403287930f22171c2da83890626260c2fb85e10c5611741fa82a304ba2e1c21092c9165a2d96069849301852cb605b85c325c6125a151c5b50b8e02ac032845d016e152c2e787910f1e1e345f082a314d6110c2128e3d09261d6c35a83731832302c3498e3694d72c8c5f542a397c2133c8f285b50b8e02ac032845d016e152c0ae85cf0f221e3c3c68cf51c6a39ac1ea885711161ffc0ca8191084a0a8c14e84930d6a3994591843f14d61b141b98693181529ae3c987910f1e304c60b823914d52c8e3c8878d18121b14602498382ba012436085f513060a640ca8cf910022dfc41a8e2f114a29de1cd85cc93071e4c3c68667072a02ac03281e106264bc40ae8b2307c333e45bf404983c202ac3c98791009217842f2862b07ea0f844c18ddd171237541cd83d302be203a508c38907022e0c18c49838d821e443c9862b07ea17942f082f5016e02ac2a58203261630d4703839b1422133c4c183d4942349ec05b43e1809217942da85c7015601942f0845d03c21e341ca8393173a0c4c97883e11bd22e246fa8b2d0eb601ac0538a9887c30e54055806503c20c4c97880b7173a1e443c980490c5617942da85c70bc211742fb81dd0b9e1e3c1c4820319ea38d473583e1084210945d192c909261ad47328a1104ba034c0614a1183fe080410187930f221e3c53b86f3142201bc03b843f14e629bc535c73b251928463c7878d142231043498c38942306343628bbc87c302ac03280b70b6a171c22e85c3092e4b8c21043b78b8e16f404bc1f50871012636081e1015601941ca838f070201242f5809705920edc6f48de3188628445ca8b65062e0f841ef92f101c928462f58de907b629ac50843b78d820e041c782c90bd602dc055820309ea3934703849705422e441f08ce30019025e02485eb0d8202ac5ce80971bd2378c6fa8b950eb60f6c55a4097812e012206bc00d07da0edc24b40978156080c5cc40498d82078405b87930f1a0e241c085f50cce10ec02480971bba0e6c5c1831901ae32d493d40d78d8202dc0f0838907022e0c18c85490846378c6ee838f0592077442888f9103a27e46598c7917221b145c280d7193d2e1605b8499015601945d1879117fa0fec25e8dd8970702dc5c0c78f0f1a290e2a3872a93f302dc1c48381093649ec2a38318812f1b041c0838f05920bd405b854b2616152493d84cf196631e404b8e2f1c020e6c1eb898390a223e440e8b8e812f1e4c3c8878f1722063415086c5179e2f245d687171c1901263c9878d0d8217d4333843b03c2077405b85cf0f221e3c5ce80491bba378c6fa80970532097467c86b71bda1bbc4c184cf093610745c28de71bb21cdc1fd8ca493070e6c1eb86cf10aa238645f88e0812f378c05b843b0d8217d44c184cf0936107467c8b85012e2e424c1cddd07361e4c3c883d710a223e444e8cf9156a2e4436285cd1486260c2fe89f89687056c6614049872a02ac03281e106264bc405b8b9d0f261e3436085f50cce0bd42e787910f1e05740248e2f1caa0e6c591825d0d6e393c5a184cf093614ac5e28e4a91fb22fc47e4b439c5e0e6c0ae91da964738bc1cd80b70876098c2e6889d11f221441eb84cf016a125a024c395015601940f0831325e202dc3c9878d0d8217d433381dd0f22171c1c98049099e126c20e8cf9156a2e1436180a711922ff2059c00d0166037a543c6c9172129de53b818d168601ac5434a77964601ac53b40498156019436085f50b9e1e443c78b8119f22e0c12e80db0d6e0034024927311922ff43778d2e80930e542e38393009202925c1cab5015601943c883950b8e0e4c5c8818d0d8a2c8c03580a714ed2e0667c8c8290731e4c3c88b81180a17ec60143e98f221e3460486c31809033e0268c190bf62e3205bc0cf0be60e4c2f2838f03a6033c05b83e117060fa4267800d003e20e25cac7910f1a310c1018de31be237d43ad804d198a17ec5de4b838156019406785f307020e4c2f5822503ba17941c783db07ce02dc0e6816f001902de0558065019e17cc1c083930bd608941f484cf0bde17941c780b714d605741018b7f1ca22f8414c82c9032a2e744008e55106a1d6c4528c4e94d70e3c1c08de31be22ad4364875b172237d494982c8816f02ac03280cf0be60e041c985eb044a07841f485ef0bca1e441c78e671c86393455a86c30d922e441648b9d062602dc7358dad0a6a3272247c54d01790fa606785f3072617941c781d314d610ec0558065019e17cc1c083930bd608940f082f50bde17945c183df07d2310c5bf8de31c7e10940ae852b016e380403e9232816f033c2f98b9d016d0fa606783df0bde17cc2f285eb071e0e047338de91c9a0fa41648e0705422e421f4c0cf0bd6390c2f98de90b6a0fa4055806507020e4c11281e10b7a2e741898e6b0a9e36b40068535091d2e0e53580ab00ca033c2f98381072617ac11287930f1a2e0c6218c0d0c7e30425c1ca6b0156019406785f307020e4c2f582250bde17941c78e671bd239345c18077173e0b2470382a117292e7e06785eb1c8602ac03285f307020e4c11281e1072a16f42da8b9d062639ac2a792f11b5a14d45b84a6b819e17cc1c985e5071e074c0558065019e17cc1c083930bd608940f085ef0bca1e345088a6b07be2e645b28de31ca2))) (q (ReplayFast.packedGroup 6 0x1941c98173044a28440f041738bc2080206bc04907260e3c06b85e7033e0674006826302e6075206bc04907260e3c06b81a18bca074a06bc2a30b6a171c055806508ba0e041c98225072a0e240ee81e106264bc40ff81a108422e8c96483db0402178c06b84431c710f6e055806507020e4c1128b8902ba01240d78191100220d445286c10bea17dc30783db00da248c2e643db8f220f6c3c9878f0f1a1e0c52f8b3916662cdc5958abf08e208ec2c38a7f0a222c6c33e88cb11250f6e59a806d150106860ff80ab00ca0a8c1c08393044a16d42e3845d009206bc4da89b3034208042f192791be108061c986bf009106860ff8b9d0156019415183810726089436081a10bee17d20ffc395015601941518381072608940f0831325e207742da85c708ba01242e787930f221e3c3c6838f07120f6c5c4806f00ee310c210820103fe33d471a8ba3259210fc5398a5314de29d4538832f1106035c0e691ed02da399434a8a6091071b0436285f514c617dc12e928d05b229821edc0ab05460e4c024838f07b6220c2f181d2910737c41018e6687b70e54055806505460e041c9822503c20c4c97881dd0b6a171c22e80b70f221e341c4888308422e8c96483db04ba297453586c316ca2a52535cb6d00d62a6252ecb6b00d62a5a441c2a3015601941c08393044a077405b8049071e126c1ed80db001a05bc0e543db815601941518381072608940ee8049071e4bcc13142a399da01220d1c7910f1a068c8f7811c83471b0c3648c3e834316d42e380ab00ca11743c88c050f0629ac59183e90342300412e80d317ce219c55641a18f1e1e346048c0717e20fa438c8df5192238f2024c0b7015601942e385b50092179c2f685f308ba220c1518e2f165e38041ed81a10346260c006800f02be02ac032839525e236a40198c4d11c7133c07243db8092179c2f985b50b8e02ac03285ed08ba220c15185f11ca22cbc1ed8e4d0f1a078460a8a11062e39543ad804d15262ef2151c0490be616d42e380ab00ca17b422e85f1054638e4733844307b6033a151c04911c6068c0d088830be616d42e380ab00ca17b422e80b70f220e541c4838114ba2ad40678b910d8a10845c1898306324bc40ef800d174649cc1518a771c6a1d6c71e4a778886472a52ec3db0091095e12b8e3491c701241ed88e2910701242f985b50b8e02ac03285ed08ba17c42f383db1106394471c8e670886033a441cb9d009217cc2da85c7015601942f6845d0bce29747178e4d165e39543ad8a7703fa0684326811d118249b44414a77815601941ca81e106264bc401482bd188d297602480b707b617cc2da85c7015601942f6845d072a260c97888e30342068c62348e3872a02ac03280b7009217cc2da85c70bda1174067898325e210843c981dd16fe2e8c037807714de299c2fe8a5c87b717cc2f38cb280933424055806507020e4c02482250bd234cc05b854b015601941c08393009208942f485e10cba07f41ed88e31caa38044c189f9a64e348a471c0ab00ca0e041c98049044a17a41c783db059202dc2a585e10cba1e443c783950712238c63c80cf17221b141508e0d0842260c18c92f103be31645d182a30bfa2ee45d248e3815601941c08393009233e411243db815601941c08393009208942f083db1a39220e1cd87910f1a47c41eb43db816e02ac032838107260124112865d13060f6c26780ab00ca0e041c98049044a197405b8cf9019e17ac1ca92f102ba07f42e787910f1e109424986b511060a640ca8801106a22944718a771c6e1bbc36748838f22173c2e380ab00ca0e541c980a7156a17ac2f08b910d8a0a8c55c88c887c30a6497d43db815601941c083930092089432e80b70a9633e455a80cf0b0e17ac1ca92f102ba18f40fe84870f22320c24b86c90d8612745c881950842200441a88db07b6077c5d182a3079a1184282844509ba21b4466888287b702ac03285cf0f221e3c1ca85c70726097435b80a705460f3471e8e371c661cdc34d42a396be01b454840cf8f262ea406785ff0bf63212067c7930f2232fc2fe8c8680fb2a1c6414049816e02ac03287930f221e341ca81dd009201f42f585e50bde37c47288e6704062dfc1ed88390842260c5d192f114fe033a03ec049015601942e385b500fa0a8c6f885e90bc611745c488391bc50a8e03e804903c202dc05580650b8e16d4151930b07c22cb2216c4cf05321b9a1f0c5e10bd239446598b7e854702ac0ae807d00921e4c3c882a307c2178c31580d71c720fd41cd844318450f8605b87910f1a10b42fa42a38bc217a41f08e5080fb012405585c70b8601f46f885e90bc61064647407d80920784055820301ae01f4693815d0f261e342f486671c7210ec1cd8e1f13f1035e2f091f480fb035c03e82c10be901f6024807c81af02dc02487910f1a01f490d85f480fb17a46994049809201f45c286c1071e0e0416480b709ea00ac0f080ab00ca0e5418992f10546035a5c2c0b709ea2f82151c0b707c60f9c059849680fb012436080ab00ca1e342e385b5071e0e0403e82a30bc211746f48b89181229ac3ad82c9173a37d2151c07d0092171c2e18de308322dfa03ec0490d82078405b80ab00ca171c2da838f07020a8c164930b17c2133c03e85e1165b11744c1c549084901f63c9878d0bea32cc3338b7f0876) (q (ReplayFast.packedGroup 6 0x38f412b875b009918a60c58381071e0b242e185b509fe0e4c3de43db83160e041c782c90b8616d427f80b701ae05742de8389017a153c61a81e103fa18a40ef83db1c1a36d473a8d41176236c421182a101f64b2457643db8b6a16f405e854f03160e041c782c90f261e445d78c2f07b636cc7238e0b060214d46398c710bf630a2400c1e123e608923ded315044910fe0c580d726160c5c2e185b509fe30d49898381071e0b2417a815d087e10942958ca10f7a110c98a8c4a8f7b062c61a85c30b6a13fc989843f071e0e4c66b8c4b0406074c41c443f83160e041c782c90b8616d427f80490f26171c98a92d0885b01242e841958766104a06bc0d7032a06760249224832b065402491cd1a11065668a804901ae1e343c986610876198c0fe80b723ba1e443c688510ff20f5c21691c881af01248e680d71a1105d66f8815f1bba0e6c3c7878d0b8616d427f8ddf177e0f5c42888f9103a21c4248848d0a5605d412c82f5195e1cbc6fa4175893a1e443c782690d7237b4377869919b9035e06b878d00921e4c330866303fa10ec8e6838f070205740ba82c90f7a06740ca83d380920ed492e419d8f1a01243c9866301ae1ef48e68381071e05d4164815d03fa0f4c0cace391c7a37ec1508195100220d4452819d0a9230bc17a9220833b05740ce43d381ae10fc267927b07a51eee3dd91c88f7b1e3c3c68317091e1cba1edc4d9199d0f4e3c985c30b6a13fc024878d0cc2198c1cd91cd07020e3c0ba82c902ba07f421d843f1aaa173444e88f910a21fe41e9819107ea06bc03e8d3282eb01248e683db0f1a01243c986610cc6035c18981df173a07f421d91cd03c6057402485d104ce099414c826902ea05ec3de8e2f1b8606d40ca926902c91ef6132817b04d2099c14c815d1922472463684cf0ff223e43f6927b07ea078c6aa8bb118b217f40b28d048d7f01241ed460f8f221e3c2de85b502ba02f4985854f0c1e38f46fd8da71c6e38b418085350d6731cc9028c7481af01248e680d707b717441dac5d70baa0ed206bc0d70f1a01248e687910f1e0f6c91286b31baa377c0af80b10dca1b8c395872d0532133c29582f5246502c602492251baa057c6ef8d9f1bc61e443c785c70b8616f42da838907020c646fa854f060214d421180b118e631d42fc920518ae37b420880ab075e1ad2359c0d700920f6c91287910f1a057405e86b3186210b447446b380921e343c9866307b619840fe843b0c1f01243c8878d0dca1b8c14c84cf19210f6e06b878d00921e4c330843b239a0e3c1c082c90c1e37c46ee80490f1e1e342e883db0e5614ac2a38c5487b7367c6ea8de31bba1e443c685c70b860e241c083191bea0f6c18084111bb20fec6158c5d0d8a316a307c0d700921e343c9866303fa02f43078e391c7a37ec96f8da68cfb4c2c3c8878d05421b243638da1163a31ec07b8b7c8c1f01248e6878d0f26198c0fe80d7017a18a41cd866108764c2c0ef85d10cfa48741eb83d3099e0fec71385dd0c1d19f602485c70f1a1e4c33185d1239a07f406b80bd0c524c2c0ef8381071e0b242e1843f099e1acc2ee81710cf91ace2e385c307260e3c0e6860f0cfb104403e46299caa27e4700460f8b7a16d41c9838903f610d421192670a9d10fe1cd815d00921e343c991db0cc1035e3c680490f2207fc06b43e191161ef206bc0490ba2035c2ea91cd0bae0ed602487930f22171c2e18393071e072c209862881af035c69942a382ba17746e781b524f1035e02485c70f1a1e4c330866301ae17445ce81fd087647342e182a3076a37746f18df507360f6c2088dd907f60f4c42888f9113a0f840f181d704ca09a40bd8dbb02b600543f543e18f26379c2e6898d13e218c44fa43db8736378c3c987910f1e0e4c1c785d90bba37b40e68dbb1bce1bbc39b815b19d22f3c2e685fd18350ed602485d1076a0f6c1f086b3050e177a1f0c3db1aca01243c687930cc619848e681fd01ae174415184230a562e7413283e11c5e10fc71e43e182ba01243c687930cc607f41318299032a1ffc44588570cc20f6c6b2843b11920f4a1edc0d7097a0ed6024878d0f26198c33091cd03fa035c2e882a3076a35941f083da887f05740fe82f51c66173444e889f11f2237c3fc88fb03221c8c0da873717f50f86143828b0bbd0f6e024878d0f26198c0ae81fd07c2098a1dac01f0763171c2e1841907850a8e21d8427083a126c24c84cf093a0eec6b282a31bba378c6ec83d707f6213c8f383a68547359424e84cf02ba0a8c131829901b60654648800d0ffe384c007888b10960eb2151c15d1aca1274134828711920a8c1e88e2f1b86384c0da801518a10a8e0ae884f10ae23d444588450ffe0e9c8f5819082eb0e4c1c78175039908062e385c3076a104206bc0490f221e3406b81ff85821b9206bc049239a0e4c1c780d702e6072c0d0c5d70ba105ce02487930f22171c2e186290c46175420940d7809247343c687930cc210ec3318b9d1a66170c2da84ff02e6068406b8ddc83430a6405b81fd25d1067605b85cc82e7171c2e18393071e074c20c87a300fb01f455a40d7a5a637d205bc39b073a38b2055c5c70b860ec4208404981560e3c2f9804907260682055c0ab0092066c0cf85e707260e3c0ee8d8f001902ae055806502e616d42e3845d016e260c1c080d70156) (ReplayFast.packedGroup 6 0x1f41c983811bd237546ef82251ade110c0f082f502fe133c96a925082ff057c3c8878d23c102c60558049019e02ac42b839b00fa02c46fa8dd51bbe05fc26781a382be01243c8878d0dca0a64314417f82be1e443c686e723e605d614c8c76819f0b1c1d840ab8f1e1e340ba8a4302ea05fc055807d01ae171c2e185b507260e3c1c483811cea39ac72a8df51c1a0fa40af8db5063207840ef821708ba36742108443006620e42088e2b076e033c6e884cf002a31320bac0d702ea109429581a31a4e07fc7288e3f1b0a110c92941ff81ae05fc0ba84250a56068c693839b03fe110c6ba8d811b32057c61941ff81ae05fc0ba8425034602ac3de81ff0a9a349c2da8381072a051c2e184ff0736202c0148e0b02be170c2da84ff0f1e1e3439682f524d6063a405c421019e2f6c99841ff83fe39aa0d1c04903461ef60ba84250a5605fc1cd807d1baa2efc6ef815f153d05d62da85c701ae117421d880b02e91e7e10b81e107120e043de831882eb05fc03e8de302ea37520bfc0ab00fa01245ce817f1be907fe6ce844303fd033e0be87930f22033c3cf819715ae2fe43618bec901701240d1c1a30ba110fe6708dfc83ff170c2da84ff0f261e4473a8e55176205f465c8ad7196e17ec0cb8bb4834701241c9838f042e00940ee81a902e207520bec1a30f221e345c540ab81ae171c2da839307120e0438a80ab02fa07fc40583e9063207840ef821708ba108441c83b7005210fa41cc04907260e2421a81fb0bba1742405c17d03fe01240bfc393071e05fc2e8480182ee07523f0c029194d1e7e3c8878d009a33142fc8c8a83ff01f46f18df10eb61f84026417d81561c5403e80d70092171c2da839307120e046f481ff07d20c640f081df042e117421080290ba200340be8c3c87d3035c2e385b513061ef422e41ff8092174403e80d71bd20e4c1c7817f80520af400681ab04c605fc0ea40ab83fe02ac06b85c70b6a1e7c4008d5500520fa40f0821708ba10840068bdb1a661d6c26c8ab51b02065c22181a287d302ac0ff879f100200a46aa85c30b6a13fc38a80d70b8e0e241c083190f7a1174006842508422c645ed810b01ca34cc3c6875b09b22ad46c08197088629ac1f44801815607fc3cf85c30b6a13fc1cd80d70b8e20045d781e10a56085c22e880b0f1a013465e844319f920062e185b509fe1c541cd80d70b8e0e241c082f506321ef422e84250a562004405c75b1c8e3664221925090030e6c3c68cbd08864a1c6c047bd842e48e23cfc07d1be21d6c41c4201842e335a0ffc0ab0b8616d427f8715073601f406b8de91c86381c64c815f03fe2ebc295932483ff035c703815f0b8e16d41c4838105ea0c640ff8299246600a4295800d084a117410b920083ff035c02485c70b6a0ec422e84250216276a055c1ff040202aa2a5c2bd04cd10fe0fd83db80aa00321d8c217004a06b2100c5c30b6a13fc024839500520af40d680e5042e325497840ab8b8616d427f807d07260e3c6f18df1177e1d6c0558bc30dde07349848dec83ff170c2da84ff0736035c3c9878f0b8e39347338c9901561bbc73293091b96056c21685d91cae104471085cd07f600544518c971926222c3168c0e81571c543c8878f0f1a16f42da8cdd19be1c6438b8c6b19a60c4c2a7407d8f1e1e34055807d23f638f203ec07d00920574055839b114a1e443c686e505321b8c26780d7076239aa03ec39b0156062c0ae80d7071e0e040ff82c907b6152c73a8e6b178e01f426783b080fb02ac216854b1caa062c1c9838f0936125c2a48201261601f40ef817103990f6e45280d703fe170c2da84ff03160e041c782c901561e7c98a843f07b51e8e18b81e08f3f2ec45dd8c4a83ff02ac5ce8d3a8157057402487910f1a02ac4f886e50dc60a6426781ff1bf6489405b8e2d0c53173445191f9111632bc6e441ff8f2201243c689f50157057406b80490f221e341cd81ff0dca1b8c9128299099e18a40558caf264918a61cd815d076102ae3c880490f1a07fc372829901560e6c0ae80d723f2381a0ffc0ab0f7a02ac985843f0a922002055c0490f221e340ff80aa87630ec431483d687630e6c90e40ab8736057405582f504ce07842e6829903fa22748e791c881571e8c400852b0736057406b80ab1c9a3944151c75b0f3d02ae0c5842d10161e8c400839b02ba035c42284cf092602ac55a8d270eb6173444e88f910a20f5c1ea8c4307f60a8c71340ab8b8e170c20880ab07720ec2422c18b085a202c3d1849704022ad450888c890030e6c216818b01ae171c2da84250846126424d843b08ba109c055849d0776133c40583d70046213c00688f5001e21141d68e1d1c4e38843ad8ab48f47062c06b85c30b6a0e4c1c084ff0f460c4c40047a38b8616d427f8715085a062c06b85bd0a9e1094211843b01561e8c4fc8c9910162ad4508c75b1a6527e61cd83d718de216493189f88f471e8c72849f9831605741c9838f24aa320c0c881cd03fa05c40ee49f583fe27c606b871504ad18a662192fa887f4c2c06b8629087d263601188fb801e0032474cdfb02ba0bd48ff92151b85232606b8d26914b02f444fc3172601220e1c983811955215e02487910f1a07fa425c7371c9d20e60268cd50cda2c2a3dec1e103fa0e6c0ae85cd113a23e43fc8d4b2391095e71a8e391c5e))))) (q (q (q (ReplayFast.packedGroup 6 0xba495448638f224aca1d3c399074d0eb61cc83ac8df31e2437c46f78f121bda3b5c7850ed51db63c2876c8ed31e143b443ab87320eaa1d4c39907511bd63c486f482cf056c0b343d187360f421eac39b07a905ae0ad816a82d3056c0b4416582b6059204ec151013903a60a780e88e8b1e1c3a247498f0e1d2233dc78b0cf520d644b88628fcf225c3f34009906a0022411c83510451f7641a87dc8fb7222c3ed486d919a21b240bc8cd102d2206475888090bf23ac42f482d91d620b2419c9051065220e487888690f722fc46b47d9917e1f6243bc8df11611ee646f87b890a323e4454484591ea234a421c8f5114d173645185cc8b5b22642d64841912616b241fc8910b5920f644785ac907722342d64377907e0dda3d4c83d06ed00263d480088f331e64004448d873a1232248c39d092104d60a581348137054404d483982be47fa12cc15f04b1064e0ae8192832305740c843d787360f5a09bc14b026d19fe236867e906f1e345f243438f1e0d0a40fc15917dd204600d8aa08f9700843e5409982a20262402c02b25f11e5e02487968ff3147c97147bd85d24bca3cfc01925011e063c792a68eff0ba4955477d803a4a92054c1590151028e0ac80a2814f056405340a582b20292096c15502591a363c9868c8d171e4c34546898f261a22343c7930d0d1dee3c591c08eaf1e3c3ab47138f221c4a3bcc78d0f011c463c887108e1f1e44387470d8f221c32385c7910e15051e0a981468eab1e343bf47538f1a1df23a8c78d0ef51d3e3c687788d7f1e3c3aa467d8f1e1d4a307c78f0ea1171e3c7874e882f056420b445b867e4b2221fc3f50c0106f60de83d386ee20ec1dac8eb10090e561bb85ad259e210212bc1210225070e41b8376833b0ddc4218840832b04e404641758bd6116c01383f281af057491540b78b9a474445d407d816e1e3c3c68a4300fa01242e885d50b7a171c2da80d702ea11742108439076a063e00b933082eb095c1da417383fa078208ec39b0f3d033e4878810816f01f402487910f1a02dc37282c70d7d02de0678b9d016e01f406b83950b8e170c2da838109fe05cc0e187a7023a37ec0ba845d107105d60678173023a2e746fd807d03861e9c05b8049076205d4581411d819e2e7403e817303861e9c05b80d70b8e16d4464811d08ba1094295818f088636046198d98831f033c2da85c701ae047422e84250a5601f40b98b9d03861e9c05b818f0532065463b9300832b382c9298dfc831f04742da8381072a033c2e380d708ba10942a6814702e6170c27f89da823b033c5ce807d02e6070c3d380b700920ec4581829905ea0474295818f087e13649198d0c82fb10d40fd4173819e05cc4528ddc82e7033c5ce8381071e0b242e185b509fe035c2e3817308ba10942478de91be235bc221817c82e7033c5ce8381071e0b242e185b509fe02dc98a80bd177e377c6ea815f265e04763c7878d0e55033e03e80d70f261e3c2e385b5071e0e2408e8e351c7a065442b8dfb02e6070c6e180cf08ba2adc71b82971c6609bc39b8373184e18fc61240cf82e6033c0ca4173823a065442b8dfb02be035c71a80b700fa37742e6889d11f21fe40ce8d7d040606440d78172833b047406b8e2d016e065442b8dfb02be377403e8ab71c6e173445088bf103e228c4458877004619f41e988e9087607f430788830a56491c8f9419581ae171c2da819d04ae11740ca42578092095a0cec11d01ae171c2de85b507260e0461a8bab01ae04740ce8c348f3f05743cd46b383f6077208ec0490f2204743c68af10769033e02480ce8cfb008c1ca85c70b7a16d41c98421084a153c09c800d23b202321e9c02307120e040f092170631096e0af829904b50ed635f807c823b035c2e385b5023a11741da8195884201f402487930f22171c2de8029001a065431085d5002e10e21dac5b501ae04742e184ff00fa0ed49898c4b1776110c5df820307a50ed608e80d707020e4c11285b50b8e11742de887a823b012408e825787620af43cf411d8b8616d427f80d70f260e3c1c0819d26260b2412b8df51c1a39d45d882a1023a2f2c622425787020e3c0ce82c90b8616d427f807d0b7a0e2401191fd0a9e0c6421181e103be2ebc9648bbf084a05740fe8c2f175e008c8fe80490f221e3c21d80890cfa49747238e0b1b66174c29a83010d6649220cec5c30b6a13fc03e80490f261e442de819d062647ca0cec54f0846008c0068195076a18820cac5c70b86065203ec07d170201f402487910f1a488c12b40b185ea02ae0f181de80fb01f40558ddd00921e443c68af10f7a02ac0ce85b50b8e035c22e80b11bf6057c05b807d1bba0e542e1838109fe20e6212854d028e173445088bf103e00a440582f52601202e0af926b04b51ef6055819d0b6a171c06b845d1c5a02c46fd815f016e01243c8878d0b9a228c445887704ae10942958491099e1b8a12bc0ab01ae095a0cec07d0156377402483b1053202c46fd815f016e31dc58140b18156035c03e8ddd173a320412b40ab816206740554629862607821f4c7930f1e056c6dd93091bda379c39b81ff8cda291a058c0ab00fa01243c8878f0f1a215c05893010e561b9437182f50a560a6426782c71baa377c0bfc15f246502c605880ab00921e443c68af0816316d42e380d70162117405588570736) (ReplayFast.packedGroup 6 0x210c02484d319c2096414c84d71c8e377c71f8e45005a06ac33681af17b9135e3c987910f1e124461084d70cda01343648e6f247e1a5c67444d79c9e394491f86c906e5134e0248dd51c1637f47008e09005a124433686ef099e2f0c300443f8092174c2698dd51c1637f4700802d092219b4267804d07e21b0c21f44d380921e443c78ce104b20a6413486b9093a30847238ddf1c7e00b40d5866d035e180c02643b9988e14ac03180b30092227c7248e751c1a0e740af8b4524ee482c42188b92476124461084cf176200ac00683f107e60ee41fa843b1c562ef42518e550ba639c2031c0490f221e3c3c686cb1cc61cac2478de715e202cc3658e63113e1e343c7872b0e5a0bd47208e5f1cc6134c6d5848f1bce00a4295839d009216d41c0920b24761244267882507e6018c22886c9028e33846538e0489a7057c5ce8e0480c70dcc026852b073a33cc024878323aa482c3eb923b0922308426784d309ae15641f9841d08a2018c6c58469006620f408093210e8d1b2e0598e41073a1e342de85b50e2a1b2c6d5854f0a6a01f421287970876397c3ad8a3f054649dc17a88b903c207f432646cb816639041ce8be31c0a200436581a31cbd1b2e0af839d0f221e3c3ad92771982482c1b988dd104648ec3658491091a1a4c657849d1cb62a2412c48019c0a057c720839d00921e443c68393071e133c3718e5f104a1d6c015927716160fc41f9800d117210ec32681fd0352185c4004be38166390438a839d0092215c5f184cf189600ac1f9845118b6325414c82bd1bce31be0ae9213245d2f8e42b80b31c820e7472f875b0626099c14c82bd0da2379c4708be298d70c4c08a4c658eb6223a630d207168531761f0807a98b7362c6ce8d990eb601341b9866d0e6e36142e98d9298b315242114c55887204840874805a3ce0eb2059c0490166201403e4c51886a1082059c0b309ea01f25f8c4bf092d02ce24d8c51001a10742a484970b6a0e4c1c480b3003a005c5f886b298a300ac03e4c4f8e860e52625c8571049209e3618826989300b41f84c4780921e443c686e309fa01f2622d20b24761b8c621c4cf092131063ad86ca95af2b5c31d40bd9bda02f47384c3f802a0eb261ec01f23c530ee0da8190987310ec6484c05980a096261ac29904d2098a5c5c1af17152dae00a8b6a93f327e42124c0d8f4e0e6490585cd23ee4c5c1d684a31b8a30346fe4c3387321e443c7878d02b617345a29317240e0eb40b584a30d2e1a646038cee98634c640b54c2f80921e4c3c6844f0cc130ae9369256984f0e4c1c08027005a0892612c4a3112d308e47e87249837080c0c84c19806649925b5ccb1262e128c60b8b6b0755305e251848a982b4c8441e4c1382be1732608d2632391303e470920a981b09bc8e24c0b82ba4752604c01502cd301e723875b1c9130169188c2098071fb48e781929803214430347b38f660dda5fec3fb07524cac92b4bfb8cbe1de2420c2e70e210dd60a88841107e1ec43e6809b06ea03a25fcc12d067603125f8c42101122f9a5f7d1e3028d2fb601083c497d7090c3454be786ce051a5f2c51f0a2e0faa5f0c66d15ae18e2362cd771af2172a301c6c50c052f76377860297b70fd43124bcf803a06125e5c24101512f266588490978f13641eb4bc387ea0fc25dfc74526424b625dec66d0c021b0c3234bbb853206aa5dcc2a103252ede2678bb5893a125a5d7c5e10ba12eb6267849d09292eae2ce8146975310ec1eb4ba5a39e06425d1c339047a0e5a5cfc5eb07dd2cce399872d0ace2cca5ccc6ef0c0d2e5625186a097230a848e14b8d84921a2a5c5c269030d2a561508193035e2a540c34b8981ba147427f4b8789b20f525c2d2c30ed92e0e1448262970312742958c2096ff11fc40f4b7d899e12325b6c48d16d70fd426783f096cb0b2406e4b5f899e0f5a59cc5e507dd2cde1be81d4906f1cc43968365106d2cd6399872b066e1d5a599c33d0ead2cbe173870e965b07f48e44b2b899e0f52591c5d5080e0f1225cc4b909312c7629584cf09352c6e178870e963306d47434aed8e621d5c1bc877895af22b45a24ab98976125a04fc09f00b12a862f38aa0956b492c1d44aada4da0f5a550c1c515330acc0d54a97805a4ca254ac26923852a4e23e868a952311dc3454a8984d21ae2543c01f2571181633686049503174c2e84a7f893a308253bc02d14bd29d620183ee94e7179420383ee94e3007c1e14a5f8bca297a535d23b0921298e3f3837694c3007c1e2486d90da210252fc40707e1203e40783d494bb12741e44a438a361c3a4fcc52b092127d62ea85d093e3005476e49db84de470a45fc8bf0e59243e1fa849d078d24163ac872c91f31b3c2ff819291eb0fec1ea4897912e1732475c3d511d3493c24648df9042470a46bc1391111224e2ee889291a711fc05348cd8522062240dc8451035232623b824d25b9231e0d78164917f0d043ab48bb891a48c48e148b1a41205aa454c01102cd229e251848c914b225448b48a38bba0f22450c12100c122762ee80210791226601588c6912f32c4246489380420622448c6d109221d6429587328f570e743d547eb82b61faa447c39d250d14e62aa85388f7f0c9c3df488d82ba4912433c787263503ae28780ea829f1e2443340e7829e039a3a3c7870e8d222e0a68a88910f)) (q (ReplayFast.packedGroup 6 0x2a412081dc961318bc5844b618a361c42593c5e1150116ae2d285a90b561c641a58bbe964b13dc24b486385e2218a585c2d90d2a1bd2584c2350cf52b6e2cb83650dbe1d4a53cc3410d7d295e52b803f008629e252bcadb0082295a578c24f0151240e28c852701c5185e30b89028c134b743048abd95021d5a54fc127151f005c05f4a89805613f41f94a6b8a521c4a512c40f0c4d28462a3842293a707741ad81de916b15942b584989167018402d8247014d227e21b8420809301245d1488780922f6242bc04916f5214602492da9097012497048258092221a2e5c0490b950e5e0248396900b14ac64d4801884e1e9e21d84208c6b0bd40f043b78c6e18d40f183b68f2f080c9104793879e2dda3c8c0f916011e3e01792648f1b2fd45fb871717e51e0e3508c210d9732c446c46978876495a302c1af030d180e2c5835725d5134e26983ac8c0349dc42886048b872c245b080f718bd16f655e8b2701f62c922dac31703bd134e0ad930e887f0574675442d99623082024c04908590fa627e82c8879f31d407b8b16877306d4614439382ee00321c7c2bd01b90dce00a83a883ff4b3441f40b7816e33920d1c4a3075502f601681aa8167303c620407da41647dc8e1404d89ea125a024c04d0092349a031c3ab26323022026cc2f00f9012605980490c7a018c05e81ff03c601340d187370c66134c72285d90bb638646e283990725068e02681ff03c602f438a8063016601243c8878d06e6301c3728299034639141dc866d0c6238fc2ea85d71c32371400a807d03be0e3c17a8c0c877302f402680b30e2a0dcc603843f03fe078c03187930f1e29245238635084e0f3c1c041a38f2201243c680bd0e2a02cc0268373180e1b94371843f03fe078c03186910bb2174c2ed84d30cda18d421381dd084246fc8de8bd0809b07fc0f180bd00c61e4c3c7839d034619b40268a4723aa21dc9428635076f109c1c0c1df08460bd42958722809b02f403181a30cda01343ad839d03fe078c31e80490e6e18cc1c08e6f0bb2176c7138dcf0727056c00a91d5168a01f499e91e7075207741fa81fd184e0fbc21d92d6870319b4026871700921e443c686e3099e0e4c535838087271e44024878d0dc6133c640839302ba0fa21c9c39d153d068e05e81ff03c6018c31e83b70ba6175c0d187371b9a07a46ad807d03ba309c99441a3817a0dcc3ad85bd076e174c2e180b30baa13342eb839d03fe018c3c9878f034639bc7138dcf0946056c00a8ccd168a18c440241a380fa02f41ce80490f1a1e4437184cf03461b9414c83b70bae174c0ff81e307263734704815b190233041dc84d718210e4e05e839d00921e343c886e3099e068c2eb85d5071e1e9c6128df6871f01243c687910dc607fc0f180bd0e2a02cc2de85b519020e3c54781de871f175c3c9879107260e3c1ec933489af07f40ee43b7817a0e7403180490f221e3426b8691076e1d6c72886e3099e068c42b8e0089af07fc0f180bd00c6393c2ed8dc702b6077c26b83730eb63944024878d0f221b8c26782f5073a068c8ea8e01250a0c4c39185351b51135e1ce80490f221e34317804d0eb61c5c6228e5089a738fc2e98e44891f005c09080c6887f02cc45a882310ee1e44024878d0dca0a6405e8063087e215c6fe443f8f261e3c0af91d507324abc70c87190baa29243368e3e8773378c2e98dec83ff311c0ff4381873a1e44024878d0dca0a6437184cf0e6e1c640bf8e090bb61e9c90541ff817a018c05981ff14220134316837283ff1e4c3c881ff0eb60dcc39b83810baa174c2eb8e231b9a0e6400a815b168a481c8f38c0926460ea21c0c04d0cda1e443c783b71c7e17642ed839d1c3a371c00a815b168a481c8f3816b246e0eb20ffce47073a07fc73785db1b9e056c1c041ff873a1cdc31d88b3262e07fc2ea85d71c4e373c00a84a3075907fe3c9878f1ca207fc1c043b7809a0dcc336884a87032d145f088ad1ca218ec2e987371cdd02f63c6878f017a1cac03180b308460ee42ee843f076e0e0473a43b9817a01f43c6878f0e56374c3cb83b8870302cc3c6878f017a1cac724807d0f2201243728299084a11441ce863d07260e040ee81df044a0bd46408ce11c190ee60ad80bd0846109c212843b01661e343c7872b1c920e740318b4523aa479c99e83b903c607a40ee8d6103fa10d496b8e2b1caa00541d685d3094639c21dcce4902b60e745f08e550baa174c7158e71002a30ca05ec0630c7a02cc62380bd0772227c7248e75073a10fc6e9815b168a01f4189862903be481c1328c2703c60034134800f02d510fe72487930f22170c2de85dd0bb6175c71584cd1ce23954251866d0dde332a1dcc0bd016616f42da8b9d0a9d0e2601481a8817b311c295806301661e3c3c685bd0b6a0ee42a7872d091e0bd41c4807d087e176c3d380bc887f0e2403e87930b8616f421f8dfd1c1202f43d385dd0bae13346fb8e01094619b4512443f871201f40af80bc87131e441c78389073a0e646fe8e471c3217742ea85d9052e371471f8e4504de1bbc4e940bd80922d1466085cd1086208c658843f09a617542eb80bd1baa37f47048df71b7a00b45b540bd8bae17540248ce10532135c2488c21099e180405e802d0356185c1f846019072128c6e044d79c8a20e46e244d38b9a32c46608823168a) (q (ReplayFast.packedGroup 6 0x1eae3d581908d8b36bc2e2838d0e1e1084213815902aa20443cf86c502b205543cf88110b8a0e340a985c9072237346068dcf0826072c345862a9b5f10842138dc5090e17140aa85bf02ae2adc2f189f50ba2372426685d70d8a370c02a80c08d8b371424385c50b7e13341c68155070e055c3628d91006637646d746c58b7e0e1c6e284870b8a13342db838d02aa17240ab852b14961b140198da31bb330bc534c2970185292e0008a4a8f0709bc39b878280eb054c0ab8029058e0372038cd4d005e35ea033c15902a601c403a806714d1375614c80e09ba735240178d729ba305640a98db49b9317242df89f5087137166e48cf7006237126e7c15902a6087c22b80909b9b05640a98dcb804e11440464dc182aa055c6e04dc99a2e37246e5803319f5372e2a48cfe9b9305640a98dbd083a36d26e3d26902cd371667f85491a2d370e0ac815302aa016402f800b083a02326e0c269017d22c600088b09b7b05640aa8dba916322c412c4dbb802e016a6dac0230119239e0a9815711cd36ce37d86b69b631cdc56b4dad802e33da6d5c32f0e8936a624e80c29b4f0a6406e4da187f6344a6cfc2e50355367617482e1035536661438b58919b07cc4664d938a6a12426c7c44307f6495a6c5c23b08e22f4a3e0c2df0a2a03a43e0809a9b0b01ac1a981369b030b8c11f819703a535f616f86f49af349dc46e86d089e335f4133835d028e13c46bc4d7d86c603640a38d798b26126a6bbc535184132a621a8ca89aeb147c28b83f09adf108c223844d116615a42a749df93be0eaa455d3171155359695f82769ac311442104d5b8be600b45e883f30a32106a6aac5e70c49332e11e839698bf17c42e84c5d88ae1082161c029058606b2241c483014d2a66090810c8efb11f45f5419f999600a40cf41c198ba23020cfcccb18be067c6078d550efa332c62f819f0382303c6aa85cf153126ce0fa81de8727106c1f841c1999626cc10a820d18be303c0e0819707260e5a623c029035528761b5859f028d26ce0cf81e09243159c35f419f9996317c607819f041a08540eb8921072e0e4c19881971991257623d92bb0871248662f8ccb038228741468180833f332c0148c5f1996311c0cf81dc919317b4464419f9996317c60781f303de0e5c1ac819f005206920cfcc5f199605bc6ad819f0019246e490896312ba246a490c9b3124201dc49349b380d625744d94d5b9996303c62f81f303de0e5c1ac80290359356609680c29aab077c0f081f303de08541cb4c5383ea314a6a5c4770d0d350617383969a77175c54e4c5383ba077c4e98c529a1b15c46864d3387f60ea2525c4a317ed285e38c871d147526fe5258d33137e191450b4d338c8218fc4d94d2f8b5e10e2693c5910e521d4a691c36906be0782525ca211496190c4e44d1d944225d403689389a33149429087ca9a2b0d849584d1186d232d266dc0210bba336a686ca79148e1afa684c59b06ca1d4a682c8a3084133f63308cf98cd233d612192dc99e716342e585190a2e1f2a677c8570b2a1f2c28b85ca914700842ee88a308462fb428f858f0ac611d42e54ced884210941f783f3191f16346474ceb8cda18e266cc59917cd2576037806d12b9314e00c81f518a6334c66c818899d31cdc3504c15982a1d12673c00b19b7077c0ee8185031233541988cda99b30cc466c4ce3862e044a66fc3170e6133760ef81dd19b70d6c66cc23f072d33560c482e90309334e0fa801918a60ba40c44cd18046023a665c15f02ba3b6a1c9cc5f03e60e4c50e88cc923f247c49b862f12652f460168bd0998f12043464223804a17b411181ac8727317c6638ccb0b9e0e4c0d54ccf8e6e33364d28957007a24da665cc5f03e6175c1c1838503be0cc40e98cc9803a0602663cc5f0bae0e0c1c2800b03e6327c0ef8331030206640e94cc58ad6172a661c4fd01c532fe01683f2997b07cc0ef48d380b2234c0304a47866e077a50ec01d18bd28064ca8a170c5e28724cfc99f140226443178a06933f267c318862d1349267e4cf8633148d32ee37286eb0a361c4a65cc59b0ea932de178861503a932d62cd8bfa99670bbc06e4caf8dde2f665ec86069957163c2ca849a994f0fec1d54c83842e00942f68c83160532962f38a809943151c24d4c9f83c20ccc0ee4c9d8432077264cc3090246043264bc15b02ba0b6c1e9c3d30371324e212802d08422f44647c519110d322e18b8114990f0c2c0ef4c85886610142e54c798be600b463c4c83835232060ee835918f70b8c6254c7983520b8c0f0835918b7316c0f04bc3843217b45e1835d03ba00a40d681a90566312a63bc21503b1317e0ad815f1d8d316e0ee8c4b848a0ccc1cb495192a200f44cf4c4783821df42e781a8988b4ac40d24c3383de0772606c02518190e3e0a98157071d30be0a9815506260432612c15902a63032607cc25181d309e00e815502ae4a725fbcbf7075930960ab801d02aa057c05f82871a15303e0ad8d02981b085c0454a898bde2a22492c03d1249301e00b80c097ef277c6104bf5803e03025f1c15502ae03025eec4770cae090c3464bd9a4da22aa5e8c5f307dd2f0e10c81e0977f12043434bbd8a2e2ec62ca85ca974717a43b886e29193198c33488c903512e76123926e8d8f473c8eb83d50d8e064a031c01500c52dee144826096d7) (ReplayFast.packedGroup 6 0x1ea2155c5bf070e1c5435f87931bd217241c8863d0d1631c431f8159151608ec320875b02a62d440aa8afb18ea1584197858b06ae055c558878502920dfc60886911bc208940c587491742065c61682d1038620a4155474984760b6c0ce81bd121619b43a44de18c7a056454585c907221a2c638823b02aa2bec19781571562054c5a889eb181e0524032821714c630b46f2866d1982498c8e48de1156e37ba608c5bf070e1c5435f87931bd2318c0ac8a8b0b920e443458c710476054c5a8815515f631d4197858b06ae055c55889eb0f0a303c2db81491bda1174032821714c630b46f28737198230446f54de59cba379491082c11c05298e1688a63026d37b60a9839106fe055c22882251be21cdc6f68e5c9be3054c0ab8e6d1bdb13f416380e08f27054c0aa871d0e321e4a6f4c15302aa1c5c3c8c79116ad379e21a801b18a2108c42883c49bc735d42e54805908e21248eb923b24ae20146104ddf86d2196c11285f10ef1377611e81fa9bb70e741cc8f029bb30c140ef4dd5873a0e648b343939b6a0e4a407c39b07f6203a349c50d0d261bd26e9c5690259374659387789b9f0bb435687128153091c0544dc58a4613326e1c0330011131e26084c70b9536fe10f81e09b7b4bfc6478b9e9b7705740044db587e211d41f94daf884611cc21246518ca211dc3464da586264a7a6b5c31303bd358e2b287cb08f633ca6afc21b041e0e5a6abc26505c2099a6a9c435083d1f962d885b30fc9353e0b58d4d81620962451c41d114531ee1ac818918f6282a6a4c405078d2ef623988b509362ef424c4be58a8213cc2e58be5092d351625a84e50929134e1cc84d29a7f0d042b685710792227493849df8bc627d2447c3111a461cca446d1d5267a4b5a043c39d247901c62f284070baa189201bcdc502b2054c0aa81570a5600dc20e8071010e12746dd89df005e223c4468067185e35cc05f8269021a0bd4602488f806e14ac6e2815502b210746dd800b111a223a4efc49d0876277c0a98157099e13640708d5f05320b1c1608d451a9230844388879239e34f64118ae2911f054c0aa815700ce30bc0868dd305ea223a454c1e91151021e4468086980f05ac573d269239122360388037087637140a981570a56478c005888c810f00dc20e815902aa36ec0434a5b82a6055c00580de93bf0f5c927848a911b2a0c92c4087806e01c421d8dc50a56054c0ab8087053203841f4c4cf24b1021e033815502a6043417a8c2f1ba6055c0029233099e037c039c00b018101c66e28073010e0ee40338c2f1ba601c4016815302aa055c295810d05ea0fa4061849d184221e44118da7255d0fa6033815502a6043417a8c2f1ba6055c1348259104232c45418490877305640a98c0c810f00dc20e8dbc80e701cc01b841d1ac236f40338c2f00d101ce01b841d1b7a376c01b815902a605540388d4d006236946178df9021a0bd4444815302ae07f40438da7244101a61c6815306fe055c01580dd07d2037a033c067005e00cc69f40679a7a00c46b140379ba200da01dc771260500e61448a0a806f1084213803702b2055400080391b0600bc6a788111c3622341dc83ac8073108421380371b8a05640aa85c907220014003852b00e6204496e80671a7a36240188d63185e374c93b8cc12416473c411923b0922133c0348d6b13be36343368be1007600e452d406980d22b8e8e492af14df07f431a406982a6055c6ea4067806e17241c8807325ba05640aa88111b8a054c0ab8005000e14ac01780671aa6475493b920b267a473c91d80690922355c26789df1a8a37548e4488d909248ec6e2852b18420ee624e815502ae301a039c07319f600bc67b407399f6348403380370b920e4496e8005000e0ee48ea933d1a4a01a60ac81530cda4b5c039806914dd0ee6033815902aa1e7c01b85c907224b7421084271b8a14ac4ef83b9000a001c0008b452416479c91d8c4311190ee60038dbf0772375a4efc5ed04321992446c3a907ea36842f583ea8d8b128c4ef8c16806f36bc6e284870b8a16dc0a9815714fa0a646e28daf006e1b1424385c50b6e0e340a985bf07220dfc0ab8ae3111a153c5938a810bce179416484ff01be008c1129292911b05540a981570a560434446825d151d223617a838d02a60dfc0ab82c9040200a46b9888d01bd2b8e65280650ba63714243838d07220dfc16485d10bc2089461785b70b7e4a4c2a74a83899e037a53ec0dd01c200ac27f403782b2054c6da8dc50a5629f401b802f0066357c69f8c2f1a92054c0aa8157021a0bd49088d450052223e06e80df05322236267817e806f29f46e285b702a605541bf852b1a7a365c0188d630a9a30bc3a98d9b1ae6043417a888d006e223c10c92111ad5223e1c8837f044a36343ad888f099e136465f8d7a806f05640aa86691b1a1d6c5738037150529f66e285b706fe14ac0fe80671a7a365c0188d630a9a078461787531b360bd4685888d0cd236343ad888f099e136497b8d7a911b179c2f28d6b111a01c2362c15902a60014003852b0d8a29f40fe8067012234f46c880311ac615340f08d9b05ea2f146c44a7d9b5e1b146e1842102b2054c6da8dc5090e17142db815902aa0e441bf852b1b92179c2f285e109fe01c411284d924b229f45718069006e34f26e1c15902a6357c0178db51b2d)))) (q (q (ReplayFast.packedGroup 6 0x29b4154814902aa0e1c2e485bf07221a4c116823b16622dcc34585330c7a195c32a8b5d16ce12bc399846f0b0e1afc3b6882711491be63a28b768d27052409980f706920c843d787cd01d21e4a299c5c90722187496e434982a61e2c3c48b731bc22dd2155c15502ae36a2099c155070e16fc0ab82ab162e1d5c09986a70d4a030a17bc2370f6504ce2df838702aa0aac58b87570d22054c567834902b229643c985c907222c5416f85150a664b74589823b08e21a4c099831f063a0bdc56e8ae90d62174438d8ad90bf61be46ff88ed05121ec40fd803501391c6e1c6839102da07340cd81e0826705540ac8a5908e208ec28a82df0f121a440a98acf0b6e05241bf819d03860ddc47880cf0f8a1be46be85fb0d822b643bc81330e3601ac0368ae5196a2c3238dc63d02a60554567814914c6082c57786df15c904ce0aa815914b2054c567813301351b7e1c683910cb6065c93f81cc8d2705541558b170b7e0e1c2e1c7330d7d14ce2df83870d7e1d5c39984df8b6e0dfc55b8dd08557054c0aa8acf0692056452c87930b921cd419182ab162a0b7c28a84df0e5e14cc2fb85c3046608b411d8add15ca2c4c32a8b8c8b871cd4397851505be1e1c0aa815914b2054c56785b702920dfc0ce81c311e2234406786f70d821de431e8aab251a2c4c3298655161a2b94036820a8a670b7c3c3815502b229640a485c907224b74589823b06ee1f4428a852f85be03a226fc78702aa056452c8153159e0aa42db81490b920e441bf8e6109be1d4c257858b0a5e17dc96e8b13047619b45c2452f82a60554567858b0f0e056452c81490a5e2c4c11d8471033a0e5447887410df114be0a98155159e162c3c3815914b205242e483910d1618f43b68913122e2464966819d0df208b43a08ae5112a195c2328b0c89bf1e1c0aa815914b20aa40a981490b921b0426f85f70dee2394478890d033a08cc116823b15ba2b945898b8d0caa18f43b484ae89bf1b041548e610f0e05540ac8a590b8a054c0a485c90b7e0e4496e8e53162619b411d85f90bf618b4317819d160a2b642e18add123223c43b486f50d262c2c2578691161e2ba43bf83af099a099c36f849a85571cd415583758e5e0aa469b42ab8e6a16dc1bf82ab0e621d4a155c15302ae0dd2154c5b702a60dfc0ab871505561d4c15483758daa1b4c07042fb907e220426f42a9855616fc1c387150d7e054c0aa82a905f603f407d871b15a90bee38a85b706fe1d4c360875502b2055455382fb0a5e0dd407c8a5508e2119457e865315e914be1b8851505be16fc1c387150d7e1e443c385330a5e05640a481550b920e443c688950bee23bc96e86f50e760e5455280f914aa08ec57e4aa582b2054c532823b16a50bee2df83870e2a1afc3c883710b6e0dfc3aa863d0ea61b0455282fa954f054c0aa8b5501f22bfa3c8c15302aa1e42552c15902aa0dd407c835314aa2b84238865515f90dd60ac815314ca11c42328b530ca62d2a1b8c15302aa055c55280f915510bee1b7836d06e214cc2978153029205542e483910a2a1e3444a85f711de233c96e86f50e6e19ec5a980f915f90aa638a85b706fe0aac3aa863d0ea61b042df83870d7e05642e4839102ae0aa496e8aa705f62a2c63a8ab118e631c416f8515047611c41ba89eb8fa603a217dc15902a6052417d82ff0f2603dc5ba8b7714da27ac5b94aa782b205240aa815715f62c5c58a8a59154e2c4c17d82ff13d71e1c16f8515047611c40ce837591e2234437a87370cf50aa638a85b706fe0aac3a986c10eaa16fc1c386bf02a605542fb837506020bec17f89eb05522c5407b8b7485531e4c3608159029205543c482df0a2a1bdc47288ed11e220a4465819d17be1e3463480f70b12161452c8b0d16220aa4116865f0dbe2b7a634c63d02b2054c5368d8b045a2dcc32a8b3097bf18f40ac8153155603dc5368d8b08ca2dcc3298b66955718f40ac815514b2362c2328b130ca62c324f5c5bf070e1c5435f815302aa209c58b87390e7a2adc72c482781ee15845bb479382a605540ab8aab01ee2a9a3c6c78905be14540ff86f686eb18f40ac8153029205540ab8b51151631d457d8ab118e61e1c2b082df0a2a1bdc47688ef1196362c638865318c616242328894855716fc1c387150d7e05640a981550b920e440ab84af0f0a1e4c6f48b51151631d457d8ab10b1615841558827046608ec11b822d17be31c45d0878d171a4b7430d861d0cae31cc62b8c630a2a11bc0368374904f055457d85bf070e1c5435f8c750ac20cbc0a98b510b160d5c0ab8ab102b22a2c3c281490b920e446f28377033a246447892910d8237ac63892dd0bee209c639861918ae11bc2898394904f055457d85bf070e1c5435f8c750ac2054c5a8858b02ae2ac40ac8a8b13d61e1460781490d86145463488950df211bc232873718ae209c63183d91c6137ae0a4819d11a2055c5588159151617141c684711b160e542fb85150e2231ca6f2c15316a2162c1ab81571562056454587850b8a0e340a482db05a20b7c16b8ba1185a31cc60f8de118e211c46f287111b9e1b0436c8c67252231a428188a49bcb17dc30f8bd318ae233c28988949bc317241c8861b25b90aae2df83870e2a1afc0a98155095e1e4c6f485c9072218f43458c710c820aac3c64c118fc604da3a4c09b0f62) (q (ReplayFast.packedGroup 6 0xdc42bc85310af62d3c5a581bf0cbe07820dfc51502a616dc1c385bf06fe1de43aa86c10db61cc42e887570d221abc6be84ad1699047e2e483910ca61a2a074c34902a603ac04e8155023e06fc07485790afa2d3c1b684ae8693054c0758155070e17242df83910f161e143c38b53095e2d5c96e84df0ead06fe0a980eb013a0dc41548509169e0db43998d36823317241c88118823f054c0ac8a650b920e44238846f16a62d1c08cc61925b903a604e815302aa03ac562855506e2052444a883d0b5a2424404928f0fa604645a98de1163e0b6c0744119813a054c0aa80eb158a15540ac8a6506e20aa42e2838d070e16fc335823b06921a443ab87130e1e1e442fb85e30e8e18b43178b490b7a06fc5a6811902a60554562832f06de00d408f436f870e17242df839103f610e42eb816d075e18920dfc15302aa2b141c383910d32222c59d803503f605840b68b1f05b606fa1a4c15302aa2b141c385bf1b562d5c3ab86a702332cec16b80e881d703ac2df83870b860dd4075c0eb02b2055404e80f914aa15fc15485c5071a054c0a485c90722046457e868b25ba1c6c327865305ee2b8457a809106921e44116806b08ca36246cd87870ee22c9c6cb870f1b222a9c37886f3189d046604e815302ae04641e7852d06de2a9a296c15902aa03e452a8ae100d611c43c5857f06e2052428a852d0b0620ea296c1550b8a05640a983870b9216fc2a985510a5a2c0457b875705ee0d242f586590122360c6bf85f90976104457943cf813a03e40aa811915c2056452a857f06e216dc1c385bf06fe1de43aa83cf0d822a9c28a85610aa62c043ab86911afa23942c1c7e31b090466075809d0afe03e41b885b702aa0e1c2df839106fe04643bc87550d820f3c55385150ac2154c58087570d220d246be8ddf11ca01946084561813a0dc428a82df02b2055407c8a5508e21e2c2bf8149070e16fc44a88ef0dea1a44299c7570e610f3e0a9815706df1b541b680e0823305640aa80f914aa11c43c5857f06e2052432d865f15ea01b41a48119154e0db457c85090fd1046628a8118869305541c385bf0aa615445808af702672ffc3ab411982b2055452a847104761e2c0a485ad0f8e026a075c15902aa027407c8a5506e2054c1b7835702620d4c1a784af15c22bac38d86d515fa2a9c23887c0813b054c0aa813316a20464638809d06ae0d4c257871b17e502760aa813315f6054c5a885c907220464638868b25ba0bdc1e7832f0ac218f40ab8ab1013a31cc28a82df01d6056454582a902920d24257858b0eda245c48c8895033a11941168c630cae2fca1a4c5c907221a2c0ac8a8b02a62d440a4871b0ca62fcc631822d0b1211941ca42f7870e16fc59387568233055c0998ab1013a31cc28a82df01d6055457d81591516052411d847106920bdc08c8c368693055c55881591516054c5a881310f810bde11d87b2813b03ac09981571562055457d81591516054c5a882a90b8a0e340a483870b7e169404e82db05a20b5c5d08c2d183e378436a8c71095e11c42c582f70eae1c3c43183cf0d82315c2b085130c050bde0ab8ab102aa2bec0a98b5102921a4435686a718ce0f3c2ad850f182903ae099815316a205541c385c90b7e0e443c587850f0e31c425783cf0d164b743278abc813b04cc2d485a505ee055c558815515f60564545815316a20aa42e2838d02920e1c2df839106ee4b643d787c50fa214cc99083b518ae160c5d080eb18ce0d243ab8713079e17dc30c85610e8e06fc638816108e218bc04e8bd7006a07ea2c1c1330b52169417b82a90b0516a60a98b5102aa0d5c1a784af0daa30b22d2c15502662bec0a98b51070e16fc193832f183e1d941e7458382ae2ac40aa8afb02a62d442e2814906ee4b643e893210a66315c431834918ce143c07445338fa2144c07443498d221a941e785610e890bde0ac8a8b046e08ec5d08de118e104ce154815902a605240aa8793026603dc1908a6d05ee16842d485a50a1e1424289851516de2dc45ae8b7506920db425785830d26067411b823b164214cc5b946938b8a054c16d82d716422cf435688628b0717141c681531232242c3b586c10e1e1a4435286f886db17142db838d06fe1b4c3888dd10e1d0d260a98155068a0d2c5a086d5095d0bde0a9813301ee056453683210f2605240aa8349164208dc16d836d095e160c5b9878b08e20bdc1a28b410daa2dd42fd8c3705b608dc0a98155070e0e4401a803d0b7a03a40fd87cf02c2201c44d42f785b60bda2c1c15902a629b40a485c907221a2c329871b16ce0244598846516d20d1c678874886db1e4c16d815902a603dc536832102921e141a582f68693054c09980f702b229b43c982a9029205541c385bf06921a4c1b682d105be0b5c5a08b75167a37845b984710daa12bc36f86c10db22dc42c1876b122e225441387658d4e1d5a36fc15302aa03dc36a84af02b229b423883210b8a0e340a48bb30e222cbc4138b770e5e17dc3488e730e8a241c48488cb112a1d946c546d58b8a16dc1c6837f0daa1c446e88b2e8d2704cc07b815302aa1a4c1a3834506962cc45a084af0dbe1da432f84248ed316dc1bf87688dbf065c2db838d070e16fc1c8837f0eae137c36f81cd0ef21b7493f47698e621d5238dc5c9072219543454693826603dc1a4815902a6) (ReplayFast.packedGroup 6 0x3a540cf87488f5f20141d5479b917e077a3c9c1f7190d05fe180853502fd1e4621b85ca8f1b153c04e46cb8d961a7a3bfcfd71ace1b547ec476d991e10923b5c54714221da621b8b348ecb21e46bb46d58b9e113c27983eb0842227c212847b0da91d2604384d30e8f14ac21384228e8b128c379472f8562098a36fc0150dbd1c6e1328263061a0c1415883968df307c437ac21103b91bce246887110de475c8f386f1875a20041eb46df89460e642278425084214ac2138a4b260a308236ac5e917c901f60af807c8d8f0e7444b46af87322ad2356c15f260d1a960ad92028c07054464b43458296180a18ec34506391a4e0af8dc289a7005426946598bb631ea328cc930b05100e2018c848a730d3c29c464f873636ea324c5d91a7d182e10a8c448c1302a45b545c398f24a8a2dec5d5144916b61068c3281fb178c07e45ab804a30720e8c5d9003e132c1e341cf83a20e2c0e745a9802e2282111cc83044516960a98bc28b470da45fd437780520dda1a4c35f069116862908dce8b1300ac47345838be632fa2bfc5f3189115ee1798a6a8af31214578456d86be349a2b0c57114f115462ee8bec8a6300a455043438aea0d0a297c6c70c0d14b62518b8709b223a228ac75b0732099413182f505320a8c58e8d78814b11e405245138b8210e2287c3410a1315b435f44df8be61742257c3fb06e512b62218203192111be1828d5e88cb080c917864d079f4cf43fd43778be20b1c0d643758582098a1b8c5670cf90dbe126860b0ca10c7618e82cd0f510db623a842086931ca4197c5910ea90bde2db837f0bc617843bc42d78eaa4a6c3a942a9a41e064a0dfcb450293211435041338bc227d208fc75b0da10466145826481fb174c37d862081f722e432440eb815636c204ec15302aa044404e8cfe81d31d6c39b8a50813b17141c6815902a605240aa83870b7e055c154809d01d203f407d8aa314a603ac568878b047611c408c811f0c7a04cc257873306961afc3b68ad512222454486855306464c84465883b0e8a2f4c28a86910bee1c4c5694133823e18f408c8155013a03a407e815902a603ec52980eb15a211c43c58149070e16fc0df82d705ee362c467813311290bde04e80e901fa03ec0df811f023205540ac815314a603ac568847104761e2c0ab8aa3055217141c68149070e16fc1c885f705ee1b043b886bf1cc22b542a983230c5e20f441f88950b7a4c8496687450d221c4c56982df0bf62c2c1bb8abb15820d140b6877f15860afc0e642f78bee0b5c0aa815302ae2a8c2e2838d070e16fc3888ad305be0bdc099c5530aa22b540998aca85ef06fc0aa815902a6294c238878b02ae2a8c0a487c285af05540ac815314a611c411d8157154617141c685e10bd2196c32c8711157e2b24569806f0f81047e0a981570b6e0dfc08f82d70ef21b6c36e80e085af0b5c348811f0232055404e80e901fa05640a980fb14a603ac568847104761e2c0ab8aa312860aa46078149070e16fc257873306961afc7308e6915aa19b42a983230e8a394c484890b0bce179444a819d1be638ec284851305b60b443cd42d7823e04640aa809d01d203f40ac815301f6294c0758ad108e208ec3c5815715460aa42e2838d070e16fc3ab82d715aa1cc4257855306463984734834b0cda0bdc72985150bc61c3c569411f8232055404e80e901fa05640a980fb14a603ac568847104761e2c0ab8aa305520e1c2df811f0eae2b542a9832305ae12bc397834b1cc239a43368e5305ee144c28a8ac715a6184c2e842f782a6055c0aa8aa30b8a052441d8395121a0b4416f876b15862b4c3608b2e85af16fc1c387570ed106fe0aa815302ae2a8c2848515159a0db4569411f8232055404e80e901fa05640a980fb14a603ac568847104761e2c0ab8aa305520524348811f15aa154c19187451212225428785090a2a2b2c5668ad30d5a0db456084af05ae16aa08fc11f02aa055c5ff80c28233027407480fd02aa054c07d81570b6e0e1c2df837f0af215f456684af02321de43aa86db0ba21cc43ab86af0d62030a08cc155013a03a407d80fd02a615ec564857d095e0e1c2df865902320c8c18e8ad515821d5c08fc6b10ba10466074809d01fa03ec0a981550afa12bc2bd8ac90cbe2afc1a38157154615e4566836d15a60b7c2d0815914a603ac568823b0f1605243d940eb813a03a407d80fd02a605542e483910d1603ac2be857b095e194c56440eb813a03a407e80fb023203ac0a981550b920e4434592dd05ee2b5419185530f0e0aa42e2838d029222542d689090fa61d14348811f15a61c3c69b87710e5d047e0a9815702aa14bc551411982a6055c0aa8aa30a261454563811915a503ae0748153013a03f407d81550b920e4434592dd05ee2b5419187870c7a0564529815715460aa40a485a308ca11bc5648ac7023e195c08c84af157e2b4c1a5822d05be2e12074c09d055205640a9814902aa0e1c2e485bf07220dc40758ac514ca0d240748aa705be06fc2d1847108ca11bc5a98b4b168e1a2c08f86570c1218f42578b290f220d54116832f170906fe04e837101d22a9c28a814902a605540758ac50aaa0d240df84af0afa0dba0dfc349013a0dc40748aa70a2a054c0aa80eb158a15540a481bf06df16b416f89ea837f02740748aa702a605540758ac50aaa))) (q (ReplayFast.packedGroup 6 0x1b9238dc169035e2eec8e146f7857e098a379c65309991b160cf8611857a098a288c747075909c63b8876883ff09c40ff42ab84820892026c49d009909c6155849d04e210a42888017092e031c00684ed09c204a41f288bf0b95145623c805c8a23127424b839902b6127415585cd24da126429d854109ca172c2188421099e10ec1eb86f288533a9c2518e9e84e312747ef84a3112e3f620ffc6c50c223a5428a84d3084e108c210853b0a82111c0ff8d9111dd07fe3a485150e360e64605928509a6109c21084470846150429d852b14220e7c2e785df0bee07fc6c4889f0b9507fe26980150732056c2e693170756119c905887b0e0610a4137827111e22f1439b82f50e3e1a6c13287850eb61d8428886f71ae207fa478cd9b11dd1c6e6c688f08a2b3a942698427084610842a0845d0b9211e47538ea309a6109c0ad8a110e0609bc74c8eab0a2a108c2958a110732099417a8bc5002e410c02e81f10e351d263a48ff091e3134c2138423084214ec2a0844711df172c476c4e111a91d260ad839909a6109c2118a110a563fd47f78703178a09bc17a82651fc91b1636287491d2923a629e8422913f00ac20584e907e11d2674f815d0e911bc611e82248d8b3f4444d8fea8ca7158c2b584228c23194c1cf85cf11961b1424e86f3089e227c21284210bbe0aac30883eb0b1a23a437846118b9e1842474c5cb0fd3138424b46f18fd2364437847e989461fa2379c49d203e128c37990168d8b194c74a86c5099e3a74473c5cf089e4bda472c26f1721184620586110b96164433046c58d8a232c26984270846108429d8541089e35ec2e588db89ca235625a84968d8b1b1480b8d7f11491b1636288d5203d1b1600a8e9d0b9e113c015842507de14ac1fa86c491b314ac21148d5889e1094210852b084e21be437848a914b113c21284210de300ac6de46539d2a194c37888a5093a1bcc74f48d1802e0312465c449117f10c421048a5894640fc0ad88a4916349b465888948417033c10548a589b20e6490585cd247649b444ac3d7087627e2379c017112a125a378c6f30de1201618a82648de300540ad83990b9a134c3788427099e108422484230842005c74f88b3100a125a437c86f23ce30fa379c6f31d5122860f184d68de7005426c86f29137056c3a4452d87f614b244bcbb5002e225690c80c49117151c5088881977a1092378d26d262e1bc2425c5630b9520fe3768ba2907b4a543c98d411745201625a884a8fd34ce480b47c3862609923d8c4fd0f3700ac1f84783862e1cca3bfc015073209bc3e1476b84de1c0e00a815b0732482c66084d310f61fd4350863302d51b7e3278cc08dab07f461d46538ca61b7c36a876b1d3d1b5636f86d50efe0dd438146d5a03e364436a902a8e071c0c1378783093a20f43cd84250842227c21887b10a8220fa3d8ca89202d1e6e224844f202e005c24b8499018e138c42547838f06113c2108427187e212443d8ea319d23aaa3c1c01520461e0c80d47039ae63fec36a8ff88ca71b7c1ba819f073e0e642e786f90f62201400a86530fd21dc43c9876b0ed2177c8158d7f1ff614f4137879b05ea0c4412c839710421c0c93286e511620a640f184d724411fa624e88050fd22c948154863a4c63384413ca6f23911fa63f4819f104d20fe2e584e3092d20f60ab81550185209e1378015073233043fa87c382d6078c3e181de8fd312740cf839920063fec8028fff0e6e482c2e691d511fa49b443b8497076e133c33583d708761fa2329c8050732194c3b8876b0ed240ac7fd853d0f361f0e17a86a48ca720140cf839f0732173c2ef87c30ca6364481590412416134c8fb84270846108462c853b0a8211247e685cb0602138c38092af05321ba2329c6530842202621384d28ca709bc00a83990876173c9058cc10b9a21ec3fa926d0d3e05a41eb92570dda06bc26783f50dc6194c31547c3833e0e648018d731ff640147ff873724161734269887b24da109c34d87c3084120160cf83991fbe3f643b58fe31fba1cdc90585cd23aa21ec47e926d10ee0edc33587e908760f5c2678bb51ace1a6c3e1c6ed0f851fa62e784250cc214ac3ac871e8f87173c21d844907ae133c24d84970dc614ec25a92f48f631b7c1ba8fd11fe23fac3b587b1093a2c923b5c7710ed51ec67f2826f002a3fd47f787838e6e1a8446c88d511b64c5c43b92850fea30fc1db863102d51b7e1ba87b10f061dc41cf86f90dbe3a543e184a3203e113c54447c38ed214f43cd82f50a561f0a3c1c7b106ea1b7c74a8783093a128c80f8017089e1084063812702421f4e22d87d183be1f364e983188f071e0c2958423084a109c2278c3f203e408c80d884904de1cdc43d8b948f07308443791e7187e109c210844f203e408c3c1901a8dbf067c8018fd30dbe3fe23d8c3750df21ec43b887930ed214f43cd83110f9a12742518d91002e0e5c3e7c0ed01891f363b887690a7a1e6c18882f50a560e7c2ef87930df21f3400a87cf0f871f0c602826f1b211f3e6b983970e061bcc2678ba28f9b3f4c6b387c38f26173c2ef87690a5614f4610879b10f20bd41888823255e0e5c14c87030dc91da63b484228f63067c1cc85cf0f62127425190032082005c063920b024247dc91d88fd1f9a364c1808535099e4abc39287c185321ece3ac86ea8f63) (q (ReplayFast.packedGroup 6 0x1d6c38f4c3182ba056c8224c2d8612077a60fc5970e9d30760f18b4b9696077a5edc1af17b52be61cc8af8983307f49084827904e2e3a60ac36b0ef1304633986750ec61d841ca4c098cd6192a3d2c7a5245d300e150922e9677128c59d478d86fe16fc1c383190f192fee601816683cb07940b34bf785ce2d82568c1b515a12fce2cb875484b7133c12d470588161c143104b1f963e1b8a07ec6fb01fa189c1268a9095f3004c57c4bed8942127c1ca4be5a416238408f4b6d89fa2db25efc1d701392f5e37d86ba8edb3734228876d1ac12f4e0fa8874974b06bc5d24bc58df61b8a431c15d10c52f0e37d8189177b1aec287c50f0d6d2eee1cb8d5f061e07625d9c4cf023d1816302819297631cc43958ba186be1de25cac57108712e1662981f514a52dde61282170b852dd635e86b505da2d8256fc15d15bd2dce329849496df1b8c292839296d3056c0da8b6896db28743754a6982ae16fc1c38155071a17142668a6886e70e6421581e906e52dae0fa8b4b13652d4e00a8b5296d31e9460d4b6785261ae25a9c15b16a52d7e2a68422914306d461d88a118112cc6688854d0f052b765988adc96bb0e64215802f24992d5e0ae815b2131241639a890496ab0a643a44b5387324b925a8cb490a8614f440441c183824b5a5a7c0331ff12d361cc924c9697077417a92c49693109453284228e8f1d1c1d64b4788a237346764b4190f2213459d4b3da62e32c459dcb6d07552cc698b8cb10e8e30fa436c86d08892ca639a86b896431bb43ac86e2963f1ba41b28cb8963b10745e88c8f0b052c5e1738712962b0c440f0487d90c221f2363c4a30d8d2b961cd8ae49627498c69e4b1188762d7a587c02f1f812c360da8dc718752b3656686ea961700c40044a8b8bb615342da8317084607cc5454b0582be14d41808bc495c71ffc4108ae29603092496e4aff8bb6174c7bb4afd885634ca57dc4a3194d2be6018926495ef051c0704af5a41e470a579c82104b12bc62a3842484b7096c0704aef83a60602431c86319812b761378adc95d71c045614ae98a9a1092572d30f1a652b862e786fd0dc52b7e01992e48f4f109c3d3925695bb1fcc4108d4e95b30fec42c884d095f495c40084ae95ab0e6c60c4acf89b20a84567819295a706d43f987ff15a3059c4508c3a959f22c43ff4acd8eb21932565c39b1b852b2639b8b94958f1dc43314ac590b221e444a4ac389d62e8a560c5cf19f90ec661285cf042e0ec42d58c8116052afe3fa88231a9d1dae251876a957b128c3f74abb87f63b3a55ac21706ed2ac60d481ad05c60752555c21703b90dce2e691d5168a4c5c43b920706e618e42fe8c089553133c3d941e583ca18e2553c2c703551a5e8eb8696954b493c2484aa3862a077a550c1b51dc12a2e3c0873094c7174c512c5cf0ee233e401d48e7843e0772288d3170a211fbe21284210a56109c5fb442983ee37620ffc595084903ae0f881de809b03ac54b80eb03fe10a402687ee9093048406048098f22172c22384208fdf3a541348ea30e063a9a214c42910923a5400a839f0bbe09a43f7837b07160ba41768a63109a1fd40b581e303ba239c11247ef873e005c3f78e95052e29b45508a25072e07c46b5880915152a862df8aa090933a542678017001a0f9421284210a56109c61f88492476122c74f4aa18b8a13345f14a8b9ade1082531cc3f14c6109c227842094c7005461f83ab084e0fd4531842094db0c34133836103c10ce6182833903bd29ae21284210b1a15942a74a65889a1e42531ca910c5503ae0c780ea94b30a5c19d80c094ab0bb43894a5382aa056402c4117822e040248bc3fb1d411fbe19d8339122e0e1419d8339014e016231dd20705ea02ac0b544a7884212962c7854e876f0b8419882968743195431542ff8b7611720dfc3390662077a075c1ff14a603ac0df42318e6e1c8a0f3c16b0c76079643b87ee81d7127424b84990a56133c13483990a8e03ac00a81e5203e408c0ad901b0e6e2d14905920711fa05ac058872283cb127424b84cf093214ac2a380eb073e177c753849d094a129c1348497093214ac2a485470bee079400a815b099e0e645a2920b1982173490388fd24c649b40b5816907ae0f540f1823103660fdc0ef81dd05ea07f48e48eab0e4a1c8c39b87850b0e0d4439d8d870729079600a815b073235a46b68fef1f863fd439b8b452416481c42288fd02d605a434e872303ce079416e82ff037903ae7e88fdf1fae3f8c7ee815d07321cdc90585cd11fa49b439183d505ea0e8407541bf94a607fc13481bf002a056c1cc8a551b2240dc445904109a62d149059207115a23f40b586310c660eda52aca5503fd06fe7ee8fd102ba359c7ef839911163f8c39b81be94a710a452947498b9e1d2252ac2690e063a8a529c1ff04d23a5444d90270e0640aa525d2310919289613e83152526077c1338361009127e66188c3e80c304a403049eb90b20f5248bc06108fe01623c8c4310f2124562e7891492271c9c489491589c235d424b4913866e19f2488c4251b5e2ec2486c029056632cc0d5490b8ee21caa484c15702aa02fa483c241014d017e199805e91e34abc0d78299034d23be27185ca917f0da43aa46818d0211ec31548978fea208c38d481b8432170a0ffc18f03fd1d1e3a38c208ed3206c35047498ee2) (ReplayFast.packedGroup 6 0x27740ec8305062a075c1cb899b0596034c41481c3064a0cb419589d11476253c13f85750cf90766133819e819f02640cf830d014f0d8413340a3813201040ad815d014624c411d8a33019e029c1b38215043a25b47e8806d15222852053c0a3126208dc4bf80990466266c0eb80cf014e01040cf8c0f02b60574412839703ee097c0cb8fd1012a3dc2053c19f05d2029a067c099014624c4119899b03ae08dc4bf819f02da029c05189310466266c11b897f02da07cc04c81d7047628cc0cf8c0f19f20982051c041082e28cc11a8239133625fc06781f50145033e04c81d7033e303c0678197042a209412f40cf8132075c020819f03961ef4053c2e304bd02664dd8099045e08b45198417126102664dd80a70082067c607815b02ba026449881eb12da01ac1028815076a20b40678305061a0e5c16580d313ba0b8c0dcc1b912fd034e165815f02ba0a92067c9bb02ba029c04c893103d625b40358205102620cc0678151008204d4607815f13d2034c4a781d9068628ec3c3832303860b2c125839683b30cfc0ec424b82be26ec05381eb12da057404c893100d60814409883313d2034c4a78817019e054409a824b13ba27a41a18a3b0f0e0c8c18e81c313a20b440568940849727a44dd80a7013224c40f5896d00d6067c635813502ba0d9415b8a3f1f863fd407b82dd142d07ae4dd80a7013224c40f581e0840f067c0af815d05960abc6b841eb814e01040cf8c0f02be05741898305061a0e5c0a382cb055e16744ee8a15054a01bc41788170409029e0cf8355068e0d4c51f89e912da0c4c50e4099814e26ec0ae8099040d029e0208135014e26ea09ad293033d02664dd8041033e4a4c04c80a78c7a029c51984850d15029e31e86410c8628fc50a8d23197102660cf9293019e231402081dd0132029a069c0f706420c0a04cc5bb08be11fc24289ff146619ec3168a79147501060cf8227070a04d40208931049e091c125897f01a602644b68d4f1a8102660cf8d3f133626ec0ad815d02960d4c103881301324b2c01a81eb15460cb41958a3b05bb0d0c4a740d3808224c41278a33026a26ec1be819f0c7a19043218a3f142a4a4c65c409994661e2c4cd815b1026033c9658099129e0cac0e181eb03da0b5416e80430c5e274451b89ff14761a9c3c040999336056c09685730aea28ec4cf832d03d9010609a89bb070a089c0cf815d01a625fc122824d133634fc51983d312da01ac1a9820510321f1404c8035007a01044a789ff0c0715cc09640d3835e04d44dd8227033e056c0ae82db0c063f440f7899b1a7e0f4c4b68d6d01a5180e09a89bb033e01ac4b6862907a50b6e01482bd0349034e1a980d305b6180c4a043d386fa353c0a340d382a205740358353040a0b6c40c80cf12821f9c0e18137059e16144ee80d3145104d61be819f042208f46b18135147e2a8c3aa431fa14642943ad909e826b0df46b1823d048208fc4bf824314661e2c6b7814712da0d5c49881511336089c0ad815d05b62504301813513a20b541e941359336089c498835705b62504301831f0b160d5c0a8819f02b600f40f5880d25961f8c96c8135059e03dc4ee825d13d1180e192832b13a20c7e056894e85b7067c0ad815f02ba0b6c30181b9064a0c7c40189d113d220a412e8d71854a27726b7cd6b033d358e0cf8d631a9e31aa6b1c241126208fc11e820d033e358c00b8d671ad30a1c0c04d6782b605747624d638b5e266c1c2819f02b60574096894f007a3dc41438cc89a9f16742124d279a4e426a6a0c37d0482091c0a38d3f8626076269ec0a70df21822699c5b102ba167c2d28599147e28a477586c10d861b2451b89dd165e2c9c4204d2789b22d5a32cc65904c933e61b08243072d22ce02d8479010222ca67acba325364a5417385d50e252206440842299e3145c48845638ac6145c2c685ca996b32d41e34ce98ac612fc2a74cc59b5e4bd42124cbf991e10cc42b8424996b0f24647849899670f1c1e285171989329e21a83c48f4b057401787a4990b08f46424c0584d2301264bc4a30e8d2cc65988ae894170a545054c939b5e15cc21c47ef88ae1fba07ec5e301f92c161ce8b0495fb004c57e46ad873a1ab2301c2370c050d163c283448e0b17943824c919ac62272466c5d31b65227e00e88cc8f63179444f43b98bde1ec2111c3b904450e3e014838e990b0454641c367044932062298424981308441cb4b9f889e2e7a5fdc01d1d952e160da8bfa807700ec334847d19e92dde00c8b84876300941d8480190020ea25a0c02d16ed16ae01285e70b552b762518adc912f00b400a84a304de225c5a0474790f221343a34add802a2b725a3c027168d2e466048b9098f749b43d34c2590aa21648fb8bdba4c62a52302c4d90c092e468eb91cf24ae2f6c0c848eb894623aa07fc0ff092116ae6128217160616ac0ee8311038a312a257c3fb15a649b498b84ae962713641508b131589292e24e86bc8c0b292c246887110f2473c411860517212b261348ac88c0b09a41298604949713645258b8e98f3145c3744c75a22e10ac7c34c7388fa3192638c7850f0e1c82634c597117d319e3138c65849a1a2a631c4d90919315e26c8c6496170e640098b0a989f06bc0d24ad1a4c62b42624c4d91b253116843803320412cc659887a2987f473c9038ad0986f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d400c828718a607b60ee818104c6175c6c0415f82ba3b92048c991124a251a01ec2bb033e029c1868305181e00f41cb827b04c60b8c0af819f014e0c341828c0f007a0e5c0208313057609ec13182e503ba07d46e980bf003a0aea01ec2bb03de1bd4168819f014e0c341898091059e051c15d85ad03de089c02082790ada0c5418282f502ba08fc1218241030607b41b882091ba600f4894911f224e333c7c54209803235a201ec37102ba374c16c82ab041226544938a01129200f47c442d982ba3fd47f88fef199e3d2a168cc3305750b3e15d81ef041e077213cc19f014e0aec1868305181e0b3c1cb81ef04f211bc0ee42cf84f61cba13cc0a7033e0c4c18a830d0122051c02080b50471060e14485db03050826036863f126507b60ad800502ba258c104895b12de44a4830846302061f6c47f87230c5e0cb4584827903d90aae4ba8a211a3a01dc15589c8857706ec6b342a589fa17bc139c2c10dd502d659284f7058202d41ba42338e4a23f445e422b833e0c3460782e908de316a0ddc091033e029c1868313181e06ec0a382bd042e070c0ee88250c2106ee0cf80a7061a0c1460781bb041a0e5c1568029054a098a0ddc19f014e0c341828c0f057a00a406e82db05de06ea069c2af04c50246048854100810246053819f0082163c2108091252e067c1868305181e097406982e30377312c66e40d38b6616bc06985dd012e10e400c818081a716cc2d78183030e008404b4091833e01042c9858d0fc2067c05380410b1a164c2c8858f181e056c0ae80d3213e08ac048846f004606ea0f5c2ed04c506ee0f580e48123108404881bb137d08ae0cf80a70082163c210858d0b2616442d885b3062a0c340ad815d1fa208ac48d81dd00a2207a115c15b02ba3f4484f819f044a0e2c1218241041208ac510827306ea0b0437386eb0516178c389422b82b6057484f844300da426449c8a8904e508264ba89630c7e25ba069c15d02b6034c84d41bb83ba01442bc40d3808216342c9858f0b66067c053830d060a303c0ad815d114a2d5c069825d01ca038401182eb1a7a3f441cb82111235034e0cf815d02b6029c18a90a5062630c46dc8db7008216342c985910b660c3418282f5181e0dd485184d924ea12444b48a2f139e21c4439835711ba4a1439181bb01ca0a6415786cf072e0b6411380d28377056c0ae80231fa234f4036892c814f0784053819f043a0844607822b04960e5a053c1e1046608240cf81bb014e08920ddc1bb03c10a9e0248aa285070d046ec423383c208cc141819f181e0a9c6af802305490a9e19c819e854b0abc17580dc850709940cf427382b6057418f423383c209cc1194281812e1082139c19f181e09cc6ab8d5e84ef0ce412f4273833e092e19c82648473153c2b28420846707841b380410b26067c6078be703be08ac02487c28457355c0cf42098a96067a103c225037708f40ef41758cd2199c2f092dc8147440439b90fa8083028c08d804082bf075c66440a3814601040cf8c0f02b605741198239061a0c540af821f08de081c15890a282bf067c05182c11376067c051823904ba274418a830d060a08cc0208065181e056c0ae90a3040e18f40ee815f072e091c44480d9093628a40ba8d2682bf056c0af815d05960b9c1718a3712fe08ac1048815076a4ab40dd86ef04ed08e611980a30082067c0ad815d1b7e427c125836106ca0aec09a82388497067c132824b0146303c170804903bd092e0208dbf02b6057411980a3033e4a4c10382c1214508ce0cf82bd0145081e360815d02b6429484f8751040d028e05182328473428c85282078eb628fa051c207014601040cf8c0f0672357a11ac30d03c1028e0518041046a0ba40cf8c0f03c20c3462d423593ba26ec1a68065033e056c0af815d12fe08ac1678205102a0ed441681bb054e070c13e819f05161b042fb815b02ba1c3485086ef146d070e01281a48147067c1438232813312143464041833e028c04c80410502070a020c0a3033e0a1c04c81b90082303c0cf830d072e028c04c827b0467098c0cf4099808202641b08c0f033e028c0ec822d855e0e5a0ecc3051979070e182825e8373097c0cf40cf8aea04b2051c19f02b605740518fd1019e0af40e140cf82b605740518fd1019e01040cf8c0f057a00a40ec80dd060a0e5c098c2eb04c5034e0ad815f06521a546b240a3833e04c415e8131019e028c04c8041033e303c0ad815f13ba070c4b6834f03b20c140eb839713360b2c069882f1056201c96081b913a20c9413941b98596056c0ae82e90371070e0678041033e303c0e1825f040e0a0c1cb420784fa067a0e1c19f019e277404c82190082303c0ad8313060a33645f38a1d072e00a42988a290b66167451f80e30d1a285436482f314661b9c31f90e48263033c04c8041033e303c112863d026225b40e189dd045a0e5c0ec831319b22f9c50e8a290b3a28fc50a83510d92081c3b78831123108b60cf83050386077c0cf830513d20e0c4ee815b02ba36e46db80cf014602646078049257a27420e1c0cf01320104112819f181e07ac1cb830525da070a0f5c2af033d070e0898099033e2f9c1608d328263033c020819f181e04bc6358c310262070c1578397060a27a407b894f067609920e1c19f02b605746dc8db7019e028c04c8041181e) (ReplayFast.packedGroup 6 0x356c55885a30e551c3668b825102aa055c363801f0182242424e82690dbe1bd60158d128dbf054c0ab80dd01be0a6426788ba8dbb101c95c46cf801221e2363c5c50b7e13340aa81570182007453446c58b6e1e32357c00913d51a9e69884f71a2d1a560aa81570cb51a3e016815302ae13f406f42bb8576343a346c1fd18711a2e0a98155021d19f692b800910b119ee06f865b892603020bec387072205f2002c0050f1d081600282048cb300143634657800a2c2a30cc00517c918460028af88c07001436f4601800a477a2e6c00516b90dce00283728b7700146e14579800a2b9212ac00504a915d60028ad48adb0014565454b800a203a262c0051b6112160028ad687cf00149724087800a021a1e9c00511190ed60028600816f001405b40b3800a02ca1b8c00517c10a8e00282a286c700143cc4355800a1e521a8c0050f390d3600287a0868f00146604343800a482a19dc00516890ce600291d4865b00142e64329800a49da193c00524c900260028008864b0014626431d873e17242df8097070e0e4418e81fa85db16dc1bf83152526174439682670cb60bb2191c1af07ea355218ec31d073e17242df809700aa00dc1cc81e31a0600540028322863b00140a98155021e0e7c2e485bf012e0e640f1831d00aa00340118d0319f633fc00a80330647370412a4321852e242218fc3151a6d0c761cf85c90b7e025c1c3839103f50c0e2db85c907ce17a422e42ed8dba1de216ec01d052a2422158c15902a60ac216cc0050d5d0b460028b4c859f00b45cf42bb9b42346a158cb5b056229ec03b8a66856305640a98a8c855703bc26280c0854f130c26485ca851300ac6614283803a03cc062427b85e209de12281d284c3148c070424b8b22126a121c71116c2148424b423588861932119c1ab047e06b2117c51d0a46125a0b8c51b14a905b60b681710d7908b623a83d9083108ae30c868e844f0d8c071404f809e180a104c2890cb1018652985cb0f220182102c39d24c906ee46e91cf23ae136415088f9170d06e6672875b0465067e158827d04c5056e1638c46826b02fc062856f0259010e1318265030e062415782b9189500fe10e8c08800b010c01f80050a56067c18a8733181e056c09a826106ca077c66581e0826b00fc09a815b007e0014295819f062a1ccc6078369054d060e18a929e82b700fc0cf83151aad010e0cf803f000a14ac18a82830e6101061828276807f00fc0cf804116060af40ad8610808300142958425033e00fc02085ed0be6010c6d7845d0b3a1f82020c043033e00fc06980050a561094020815f17561f820afc3b10ba105766f1845c8087067c01f804301a70c3495b4043981e067c002852b0846010c2128595007e0104362815f05da0b84175826702ba034c0ad91c7028e29f20afc03f033e057c6078397041a316c16d415f860a092a0aec51d033e001429584250b2a00fc020826304ce0c340ad8147014d056e10b822b0385034e3a98cb90be208640d3882503b9029e01480dc807f010401f80050a56303c0ad815d1862429429a88812135010e24c88b519e10106002852b033e303c6358041014e010c1b180d3009235aa069c629033d029e0cf827d0083067c18980050a56044c6358c0f04be0d8c31481df047a0cfc116403f833e369401f819f04f6010405382e31991029e01f819f014b09ec1314041807e0e0c02081f5025a067c13d826305ca007405f40a380424b9a020c19f007e09ec002852b0846194c2b9921e807f067c01f8041060a1afc002852b012315c42114041807e010465e860e807f067c6d2803e8087067c002852b18d60c4c607825f0c52077c1b38048807f00fc0cf8c0f00820c141868042808307840cf828904ca067c0208c0f060a075c1cb823f03050106186836116f500fe0cf8c0f007e07bc0f98397061a01041b082870371010611a819e807f067c0ec803f033e303c2d68397061a31da01fc03f000a14ac0cf8c0f02ba108c6d781df19b633740ee830d072e09041218209087215cc3298499008202448928f912202247c66684a312a218bc4cc409182ba14d482f8ccf1ebd01060ae910f222a333c7c2403f800a14ac607815d225a418c29a8881222100f63298cf0800b067c607815d0082029c1898305061a0aec01e841d044e374c0dd8005114600fc1cb81ef014602947c6912121fa10ac4cf824f0121029615d819f014e0c341828c0f007e010e1cb81ef0085028e15d819f014e0c341828c0f007e0e5c0f7831500820dc4021ccdd030500fe15d819f04f6034a002c19f014e0c5418280410d220dc418982271ba600f420e800502be00fc4cf80430e6e028c2bc8090814701040cf80a7062a00f420e82bb181e05742158d052201010e4ab8a070086269201fc19f0576029c1868305181e07bc1cb800502be01041898315007a10743488371044e374c68280a3007e11e405440a3833e09ec0ae80a30856273434a8a05003a0bcc05f403f92ae281c01f8936800b0aec020819f014e0c4c18a803d060a1a441b882271ba60c3417a8c0f000a05746a18d471ebe3e447c482310e6e23fc47989570fb622b408182ab03c6075c0f78637138a0e5c1a9822f059609ec4ea83270f52205c102806500d6029449b42ab808200f420e899f03ba09e623b865717d5089e0cf82bb181e)) (q (ReplayFast.packedGroup 6 0x8940338d1b02b2340c0bd80390eae0bb20acc1b502c9019e01b838f062a099455187bd2526019c1fa85c5071a2c9c38783a11665055612d808b006e0c54133829904ca09a40078aa32526078c0bc81fd180e340a045c037185e16dc2df808b14b634dc0ac854f02aa24220acc15702a600dc06f802319f600ac6898d31185e33fc0ac849b1a2e14d493a84d916e201b454d408b806e17142db808b001600ac06d84ff04c60556134803702aa055c61380c102fa0a2c681849d0642343a045c4cf1a62022c9948cf68117054c0ab80dd0116349401a829904b600dc1c3839104ba47240fe8c270d65097601a8067006e30bc3ff926d196233fc69b8d931a2e16240be8d1305760f5c2f0843b1b921082045c15302ae037414c808b0ffa238408f8d368117054c0ab80dd0532096c0ac922f239207f40458cfa84b700dc1c78d06813b00cc102406784b6019c00b825c80cf096c689825b056200dc617815302ae162401580df099e37340338037185e33fc68b805b0a5614d418f809c8563003c12ec6f50019096e01b85c50b6e054c0ab82dd04b60a6453e825d0562309c68142b1802a0c7212ec25d02a6055c12d829901c2133c181425d82a6055c12d829901ba008c67d425b85ee0f2c01b838f0b8a054c2e481571a2e096c12e80e1099e341c1ea84ad10b2349493191c903fa0ac420c81330825096e01b838f02a6055c67d8d0700462a0c12d425d806e09742678a5b092e1274613817d121212fc6818d0f04d20c8669587031a41097601b838f07aa216493183210016341c8e481fd04ba0782190c8fb06050c760be8d0e86070f5442c856d006e30bc67f425b82a6055c0118da704b50bde01b8c2f19fe055c0a980370b8a16dc16e848714fa0a641c78d071a6213645c3885510b248ec9318d9323924a6469b42dd806e30bc0a981570d820b040708267099e0c5416e8855247633fc3538d931a6d0b7601b81530582055c59580e0806f00dc685425d84ba2422167d1cf06c50ac60ac8153150a2fa40358b3e80b70e7402d425b804605640a988890d1a02320bbc01502d1016e3678490806f016c2c480371a25053e1cd86ae806f016c1bf838704a2053c2a385490632096c1cd815302ae077c01b80e1053205dc18e8e29263a368a01bc05b006e1a540a7417780b605dc2c4825b05760e6c210843b0353495c0d0d1d7065100de02d8037029d05de02d814f02ee00de0a981570016037452d84930532003c01b839b02aa030c134832711bd05de0a7805b02a605540ab867b029e016c0a9815502ae05dc014805b04a20e341bf82c9164a178c128838d070e12fc48481a1052d05de32d80e0829f016c128838706fe0274345831902ee06a40a782b105ee1cac1c385bf059d0ac61c683870ba22a0415841a980b6126c27b85b7070e16fc1c8837f0052179c2e88a810bae2cd4994877903f632720bbc09d00b6126c27b82dd099e0bd412d85890b6e17241c882bb084a108c21d845d07a221548fb8177029e06a42d181dc83530c747128b8f1bad05de01485ed043200342e881a902ee2ac216ec251071a05640a9837f02ae008c6068b64859f2abc3ab42b18bae0c8212dc05b02fb05540ab84bd17e9053e02d8251071a054c1bf81570016296c06e84f7059101d62f389f480b7016c68b406985ea08c202dc05b04a201d40058069071a0e1c48486c70bba0a5a034c075004600a434780690796002c2e8929b0bc60c0c212852b08420e341c881d30b8a172420c837f044a07740f082f5056205f415d407580b6094403a801f0d8d01d65f1849d121209a436f405b80d20f2c12885c50b6e054c0ab82cf02a6055416e814f021e14ac08682f50046002c03a8069079617242df8391156e10442e785d90bb60aec96e848d04b6016c332842103ae294c21c405b82b205541c38391083a197c02d86b284b717240348ac10876495c42a91f71a2e054c0ab825b24b110461c68391156e074c2e283cb0b921064005837f0ba24a6c1818225056210840ee82bb1a2e05f60be83c701461274602414f80ea01a41e5815302ae037406f86e10db2174434885c5071a17241c885d90bb6174c208814e85630e441bf82b08d8b00c410242dd85ba1a3c36285e30fbd1b1603485c907960b742e286b188320742347c25100d20f2c2e285b702a6055c16742dd84a201a41e585c50b6e054c0ab82dd059f0b3c53e42dd80d20f2c2e285b70b920e441bf8ab708220b74014802305761a3c94d845d056308941588cfa8d1f094436285c90bb60f2c15d848d14c610ec92b884f10b2481c9318d0f1a06346c4508d068b4705542e485bf072210e420e8bdf11a512361e585b70b920e441bf8d0f08ba0894210831d03b90b762e485c500d20f2c55b84110d220e340a9839102ae037406f82c70db20b742ed814f839a4b7415d800d02b2055c0aa83870b9216fc1c88dad006a10e40fd8a5718fe2acc63e8ba70bf6053a16ec15302ae037406f86e10ba10b3e2e285b7071a054c1bf815709fe0b2401480de80d31c3468b82510b8a054c0aa85c902ae344c015806901ba037c2f9868f0532133c16e849d0996123443c8823255e0bd408686c5194a106c5ff82cf106d0b762f982dd04a216dc0a981550b920e440ab80c10186007c13491c3104232c4248852b021e1b142e885d30d62) (q (ReplayFast.packedGroup 6 0x487a523c5210fc902a610f81dd0152023a517c5b3145d290e189825e947f0e0c0fb888680b3048402c4a3b89fa17bc374482d8bca101c2ea86210e0a1c04290882c90a7214c672490b889a111c00f82a712160f441e44a3787360f9a3e4c87f0f9128ce1e68461088928be2298cfc94530e6c1cc90b485e714a4179871094431c9c490438f8a860e3a50bc1ad04c528562178362928f31446538c8d08ea251a505c5210b4221041314a0784ce1ba437385e90691281601783249403080c1e941ad835a099a4ffc4bd092927d61cd832c85db111c176427b852a21d448f827b0d750d7e37486e506be2fca0d6c233035a367419849eb8baa1bd24f4c121151d12de25b836293bb007c2ee828712ae098a4eac547155d27462ec86f4939f173c35d45cd802617324e6c32d08862ab24e4c52b010d27162258420937f10bc15349bb90ae10824d2c023244d267e2b58362933700ac90a408388f2020a4ccc28b06e926562b784cc93230a2c131497f805223ea464c33106ce0432110c22111920d940d641a987f606a24bac5ed12df0854161496d87f62e1a429c85307ad029615680a48f1f04bc471427d84fa1e3a4b4c1ef1a460c824b1c23f07160df42df46e18b2a1b824adc6fb0ba6178c58f83d901f9255e1ac8189030e0b8c2d149518a4231e24a7c5e31789252627d844d07d9251e26383af0a86108a109c213034925062f48ac684630d0c47e823092730c5449bc26506c2099a033c49d00cd24ce24c84970a76138c1b149318b3a260a496c01f018a2f3413140838106241a493c6ef18020ca21b0c2e106c2078215cc2b9061a097a492c01d113e061c0c48245064102f62f980bc923f0074505403b8ee200ea48dc4fb06c5246617781d29223335401f81dc9217007c1e283c708e60a9a484c0c505c2237a481c5b911f303bc44048f380561e6c06f841b81de106a1c9c903072523be75a83fb1d71237e52c80c4918b10ac0f3c1e903cd22ee2e784f70dd122962678bb50755221e0ef81dd061e0c2444348a3870a0e2c14b48a1836a05da400d26d262e200492b488d8a9a338a445c3fb1e21215e005885690671524419849a860713dc1818b24863f13d418f4887841a0c8234fc69f108a0cea440cbf9018120ce2a4883290e714740604857824222ca18fc49b00560c7a428c8d11ab1212e005841d078620f624b853b071920de5d1852119e920ce01e8498816b354427880b490631464116482f8056101c5398a5f0f6216542238751898e0d8c21983c086d318f4101875b135627941b4875088b31164307482d8baa1b74916807100160bc45218a5e841308245c1482b86660c44190461d849a187466347e5881e4ae222cc341148d104e20984590fc920a60119328904b1654072481f89f61f922b9c56b08f60d8a054c47f0151017e19a805e813711c404d44ef89de126a029c57300a604b2198c33106b60c8240dc66d03c920668fb923b11fa096461088178d321c8a40ac1ef0b6e0602409c54d19bd203e64685631aa520361ee8475083120262108387084506861cd81a1170d201e0188b0e900b004c73d4803828204e404487fd83c2327c18c47e798460d0a3f1c52508ea0d8a3e2c7c51db51f8609c80dc8f8b3ba41378ec48f7b3bbc1fd8ef08f433b2c55d8ec88f3b0fec77a45998b3213fa386c1fd099e1c32113c227028d08ee8bf83012269026e11d809a8deb007c25e86f48f3332543e183130c5209f41b0c1df06c201223cac58f0fc91e46011813901bd1e3e18981e1009235aa3c6c2c709fa1e321b5c59f06d62ad411187788f1b17bc2bf802d017a1e341c9861f0dd11e3629286e881f719b407d83288f0311cc20683c48edf0e0c17481348e5f145c27f46f58dea125a386c19124b60f5a381c8cb0d4714f41b140438ee22e8c57086a306c614f44854037806e010a104c03704111bd601b8cb4807f00dc01f46e1806e32ca153c037054d00f601b803c8dbf00dc66246cf806e2442363c0371101158e01b85628d6700dc45246af806e32fa0aec03702b91aa601b881a8d4f00dc5dd4695806e2c72347c03716a11a3601b8b488d1700dc445467b806e1e4232dc03714c9194601b88088c2b00dc41e44c7806e131a2e5c0371bcd11be01b846e8b9300dc6af45c5806e323a2e1c037192116fe01b8c5a8b6f00dc66e45a3806e312a2c4c03719e512b601b8ce6891b00dc6774411806e1942201c03719b50f4601b8402874300dc6764397806e170a1c8c0371a09012601b8048871f00dc443438d806e215a1c3c03710a10dfe01b882486c700dc2e54321806e0e5a18fc0370b9e0fcc2c78db5092e2454425431d8b9e1cdc1a1887b11fa1a6c590871e8607173c01482c703561ba430a82f10d52148438942f7806e10946d7849b08a623ba176c42f084102a602880a885bb0e6415dc3ad0563479c19d42898bb2317a12ec5e52505096e1f592a1084105f62f289f482cb29fc1e1415787f60b62030c01700c1055625f828b0d79054e14588048117004412a406787ea1f2a01cd1cf065100de01b8c2f0b6e054c2df815700720b0405a828901c2099c68b8d13099e33fc18a854f1a6e14d464d92588073096c01b808b062a099c14c8155252600e40fe8ae6807300dc1c7831504ca2a8c3de81e3252609a412d83870b7e0e441bf800d0046) (ReplayFast.packedGroup 6 0xe7427a9170928f0e641ce84f522d5246e4f2825313ad22be1cc886d87363c0242ec5a3126d1db61b1865312651d465488a9308411a362d785b30b6216342ca868d16c11d2e32189ca8d471ed45848dca8b472b94182830d0b4616da255c85d258e12aa276c39b10d9079e0f38a4513f617f44c241e783ce25f42fc898083cf17fc2fd89f681231cc4542872a810b079c04286b301221a8c27684f30a8e2cd45428aec8db735843b689488d47079c0488ddb05da246c27481e689f300b44f0424f89f2093a27fd1ab236219b48d443df8bca101c2ea8a66845b080c87c409183ce14f4048872b0d661cc427e8a84812314f40484117822e031a0ffc39b073a3c420f3c39d0736033e3458f10810b27541ce8399019e17641cd9159010a13f40ff40cf810a165c1ce839b0ba21b6c4ea822d03ce0f7c7d680cf09fd0f7e11685d1010a165c17683df09d21d42116c0850ba21b6c0ffc59707320e741cd91590d6629fa07bcddd03c102164ea8399073a0e6c04286b301ee45647d687df019e17a427f858d03fd03de1cc839d07361acc8ac85d903cd02161cc839d073602148ac85d901ee079e00d894681ef0e6c1ce80850732456407b86af01ee02141cd839d073245643ef8fad019e2eec27f8ab7045a108207bc08507360e741cc81d122b1033e1cc839b073a45642ec91890006146428d851707821ad44e787cb084e1cd413481e72189021627484fb0e96021439982ed0d4502161cc839d22d245ac3478bdf0e661cb47d1916714d2153429e874d019e0d8c5eb839d073241cc33684270d2a11f487c89ed149a28644a98be10c8a03dc85b89c112e22f9c04292148e970e641ce8bd7084e1a3c50a916b1f4622bc87c86950e561d2c36748af87320e748b48bdf22ce19b45f090b724fe17bc8b78be3115e06bc48f4be385ea0e641ce81e3062a077460c9130915f0e641ce8639115e473c18a8bb922612f8600181e9036a07925efc5e5150128562198a1497af10845348422978b1084211844711912efe55990f8977716342ca841e97570e641cd82f5060224dc8974ba789720d8a1b6c36d07812e866b085650f6925260158451129210bc1f684e906c52e7e2ee86f4970b27d42218c2a96a317946da8b5107e12e0e29f842496ff10ac5ab4b7b805e016a5b9c0131ced2dc62eb8b7696cb164451748c98a8223221d4ca7b08490ac61cc82b107512d861b184390b1a107a37bc0130ded2d7674080111d912d6e00a8ecc96af20141d44b5188160d8a130c51704c12d3617482ef01852d262b68ac4876f0edc1b0483d8f3224e42a743319956086c41e84988437194c28f83628093083c10d80490662077a5a2c0331e952cfe2e786630cca166c3a94683807e1a0c3314243897e090a59dc20d060a0c82453c75b01f51b2e25186cb114d05de1cc833b068e481c9318177186a064a595c4cf0dd12c8660e8b84963b16e444042438932174c13289f904851c0e1458702961f13644fa8cb11b250fce56d8d0907e51e9e26c8ac4807700ec21046d9802a180a173cf370ba63caa121c49704c61ae417386d904850e9e93693170f4e0e9a50bc5cf142d2c2e0cc83eb004e17945bc81d28a3b147453d4b0988fe29ea049c023012501460288b7e95f30d046ee4ae785d60122572c2e305d2098a098c2e50261215e42b932895c30c340cf83208493077464f82491602232c0fd41718ee24a5494d81710dc92b5e1508ae295ab194c28f8ad188aa0d8a413c2a1104d2b2e0088e7e958f0bbc6cf408b8062022a560c205073a0cb226bd1cf09ae30ea1f7cbbf1a960fba55dc2a105512ace0fe839695631fd456849dba45e080c3aac29915990aa615489da811707a404546279a461d52310c62718e61882533cc670c4128ce1c5838303f61f42464c53b06c51fe65dc82a1035e1b34376862a865f1bec4a786e906ca0cba37bc42b005e0b62355c6b70d7a148442041ad8dee0afc0d644138ae60ebc3fc8027082505c635581708eaf0df446444138b66104a2b3c5670ead19f61cd867c939b0e6c4e6403b8bd200ea110c5ed0441231600988c492d307cc4b448158716205207ec5d301f9185637c8614925b0e6c1a1444f889e299a2c0c581146520be2ea882e8e07132c49646238a861c0a141c28d05050d5e2e98622826f0d5c09b4aa78a924a2a02cc01700b1084e0128212929300ac4a44805802a20123c0c5d50f011c162e987049443174c5eb49f9866e28822b9c51f0ae5244e2b389128b3f167c60a4707802a27e2301c39b0c05188e2f381c50e0e188a120c24113a608922c5c771197504de2c5813690e7145c4394aa388e61174127c4e706c502661278098953703bc06f4a8f873a08146094a8d8b260d740858146950b165c5d04a838a86109253fcd230ef129f62c684fe94f715942c6836294f33b2478281b51db929a62c7853d088e0d8a2c4c5ef09e60faa0abc01302ad12361c8842f086616242468424940f0b0464484f70692098c24d8497140e1bac2f185a0947700ac6da430782460c1c08642858772179401582c7154e187c51d427f84fe0a14190476984de1da441c4a678bde13cc6508b1f14ca14ec5b94a65889a111c1b185211265298623e8b8c94b74c5c6588b3a94b30cec336927c94af4cec5308475054d29561cc83fb0af231ec1964a53852a)))) (q (q (ReplayFast.packedGroup 6 0xe748b880f981f2322c83940fd873a0d6c1ae835901f906361ce859f0ef234441b280fd92be26f44a285391355026e226839d07321acc20e847300ea0d8c2b8856b092a45c404d85ef1761026e1cc839d00ea1074226847306c615ac24a91710ae21cac3ac839908a20e7480486b322d61134239843b00ea1e6c015809b22de17443c690f908ca0a6437480e30c26106a04dc6b30d8229fa03ac1990336254c0cc81cd03360e741cc86b300ea0794226841d128e0f6404d81cb0eb613d48b784e7049e06342b882d70e2e1cdc51a916d0cda03f48b342d7934e292451e86410e3a271c0eb89ee83cb01d41ce839903361acc0cc82d703ca45aa16bc19b0136066416b875b12a50b5e03a819b033202141cc839d03ca45bc1278b8314d5079627083a880eb066c359809b03960664042845f08e611ec23e80750ac20b5c4a9407580ea0e6c4bc89a1132e263c0f2858707750b5e23e847303361acc04d875903960b5c17b81e5034e18fc320871913ce075c4da43bb888a21a43bd42f78332066c359894685af11f4239819b0d66026c0e581991492268450c871913da075c4e08645128d07964d08411132d069e3448a48831b11f45308a7b06c626742b88717134d026e0cc8075010a0e641ce839b0136165c0c6866b034e45640f28d230ea61b4c27188b505ee1db42e2868103ce456a0f2c0850b2e189a0d3c597010a069a0c6c597010a06340d3c6b30c4d06360c68597010a2b6c0e681cb033201d421385710b8e1afc0f2837905ad0636042819907320e6c8b28adb039a072c03a83bb22c21cdc4d389871492278c23e8a61160219542f089c7034e063487b43bb8332165c0428adb039a072c03a8427077607961cc839b0006173c2ed85d31452456c0f281b521ee189c10c81a6877702142cb824d9a460b5a04dc1cd039606640428399073626a42b08a510136293423e8b0114c21acc2f091650e6e2a048b0409b810a072c4d4856114a207340cc8399073a0e6c04d916522b21cdc8b08aaf010a072c4d4856114a207340cc83990736026c8b2873d0e6e0e748ac8075131210742e28493144627f451384630bfa142c1fe887d0951026e0e589a900ea26240cc86b3049a10742e28695144627f42fe809b004e2ce427a8dd4813717f423183990736014449d83ff10ca20d43e388cf01361dec036864912ee08f4641424d810a072c4d4856114a201d44c48399073a0e6c3da8a4100a2154c49d8471084a0f644fe803d0bfa289c1ff850b095507361cc8085033245fc1ce839b22ba1acc8bd916909e645f43ad8c1f039626a45308a4d00ea26240e689fd0b8a0f6421241cd87320e6c2fe867f08da233c41a83fe839706640cd897d073a0e640cd86b303c607743be81cb010a066434688bf1a1a01d40f481cd049a45ac8b890b70eb645bc2f7927f22da1cdc524866d0d12459c1ec85d70c49093627a819a839b29443178a4c8397066c27a819903361a340f181dd073a0e6435980751f4610c421b865117d6146428d81e70c56459a0cdc8af033310bc2198199071a1714212419983320eec1de86e10ac610920ccc199086a10cc0cd84250a92147400f888083372a1c21a81990f96109c1d48075073a0e6c28d819b2312072c862419b8a3601d41ce86b30d0e079c78f41998f9601d41ce839b0b2a073450a851b0332431435983e307ca0f7c1f781e721a506662ca8a150a36066421a842700ea066c27d81cb873a0e6c0018fad230e07a40f3866b160207944c785ff1345066e28d8075010a0e741cd85bd0c560f8c2f185e114c246447d6918f2316307c0f4875b1351066603a839d0736462435983e307ca0f7c1f781e7234501d60e2824d00ea16540cc81cb0336073620e84988337071412680750b2a06640e5819b0a320e3446484b88397145c25b419b94e207120ccc075038a11d42398a7100ea11cc1268493084501d604281c5049a1d2c28c8517084a01d462885d50a921f2c21083bf001a2174519819b047e06640e6419b8b7e077464f837d03f501d612681c50e96170428c8517084a15243e58085101e174403a81cf033621745198b370b7d01d60e2874b0a2e09342e08519084a152440787cb010a01d442e8a3303960df411f85be8e970714210842f07511a26528863f143d19c68cd919d0cda4652324c63f0e95187631689a08c1f0bb4464841e89f70f944f04411810a18fc32189a918d2262a126c24d03fd0d3e01481ce849b1acc04281c509d213f427d8a150056307c126834f082116de1ce8f22869f0e741a7875b1e4510461ce8f26869f0e7479442d3a3561d6c8d6424d873a1acc1268a0d149a0b4c790424d849a18745488b390d110b4e318862d1352294412283410c1e192435f41c5915e13d40e28085073a22bc359868d0c4e254c4a3839909d213f48b782d308a2358453581390d450b4e3ad839d073243e40d790090406306c4e587fb047e089499e837906f60d9c67285b712ee10ec036842100a224ea0e2c085073a22bc359868d0c4e25f44a989470732001c1cd84cf08222d041cb843b088e0f640fe823f032e085463284f51c2e385480484e909fa0d8c8b786530eb6339451389e513fa293446088bd0a1611b4336867107c223841fe916700f6310443081c5069e0b4c3d4831b064125f61cc839d09ea45a24a9c0850732) (q (ReplayFast.packedGroup 6 0x43ec101900c84bb404c10190fe84b707f403b863d009e108c0f0834905ea14ac210843b07320e741cd915922c6072c8b2875b0e4a23dc45c8647009e28341cc839b13f245743168a50839b13845e2407780ee0e641ce839b039a457c8b581950452111c47688c8849f0c641ac92608453013c21041cd87321acc4364077809e01dc0e6822903fa07fc00f819b07860f242e78499092e150428c838d06c61204332422989960e741cd822903963c42114c39d073608a425e918c845312f4114849d03fa0e741cd9189226e464439b804f073a0e6c1c881e1218a0bd43b44229809e07f425e84c91272108421186290949073603b839b1e2d072e0278a10833b20241e2419b8a7612e20ccc4210846112446440e987ba003203bc0e900ed0656027842281d30c7c25e804f2675039e258840507820f0c005891481270bb430788c9089a2e9a03bc6b30b6d01d601489e080df0a841b4406d939e066c35a406b80460652029c5650ad61252027c07500a6072c24d8497009e0664668847f096a2322028c02707d9013e0e580750126126c2a084970ae60664074805307320e6c02790070d660fac2c485e5141607842d181dd201629840f3404f80da024c03a80530396260c278849b0a82125c2b9839d073601bc509896513e616140a5835300d61414494847f00a223244cb822f0a4208a449f8a1b0f120b7c26e8885033a0c6c195804f129501be036809300ea014c0e5898309e2126c2a084970ae601bc03b847f12d62584464852112e6039c20b897081cf118428283990736190c2fc8581039a0ff2036c09300ea014c0e5898309e2126c2a084970ae6066457880e9073a0e6c4da89b912be26bc2c28505049e01b4491847f119208bc290893d13860b7c073424f87320e6c80390150d661624807874f202605063ad89ca81270664029807503962bc44c180e907320e6c049814103c2327c0ee831900a2348c1ac824f136a26e44e5895f1356248c364806d20262a24803424f80ea014c0748199012605041cc81cb13062bc40f08c9f06320d640ee80510736093c494896500d6497c803424f80a6072c578898301d2066404981410732078464f83191a460774028839b00de401c3598a61049e403a037c07700de2472127c6450c8629320a0c0930332014c0f08a8d0849024e0cc80530126066402981cb15e2260c0a087fc83cb11fc483419981d20e6c1cc8f0100a601d40e580e9073207942e0847b08fa0fac1f685890bca009c0cc8b790e22079c78241e5839601d4029842511aa23220e6c85f10d5072e0748dda833308fc58540e980a601d40cc80e9075e00ac1f641c1896223220d3c5610d7e0cf444940e9833201d402981c10b6215dc21786b304ba1a1c21a8425092e16442c985431a1a18246e581cb034e03a42f7825a81d30e7407481e4834f0e740d38f2281d3093c0e68a0f01d224aa0e6c24f0ab2140c0e640e982a201b44b389710ab2140c074424f925e284c036896a839b093c50c892902a20732127c24f126a24740a580e8849f054403681cd12e10796814902f0eb640b20e6c39d09fe03a450986c90d8627644208a1a81d31e1423180e883970e745288a271462288c526897712761e1c281855908e2052c03684ed204e19b481241c1942a0f441f583ed0b9e002c6a4419b867a1afa0ccc07500a607fc4c18433085e10d400f89ff097a23241178880825f149c44040f981de0302074c5870c7e13b2029c05300ea107407489ff03fd03a6029841d00ea0e641cd839d09364562073c0e70f921372029c41d0d8e014a04dc5ef14ca2c7a029c44d00ea014c2bf83d11bb5014e2268053142a376a029cddb0b72014c38a8451089a1acc239843b00ea0f4404d8d4b01fa1f2c68c84c10b8e0ee42db8715073a1d3c78f81e7035e1c541ce812f01f2444c88880e9221d04be1ce902b204e03a481640f9873a080c60d87fb267a193496b82d28137297c1ef800b148d014e22686b3083a01d402983d1142a15fc04d80f90f9603f495c800b14bd03f61ce8d4b1e3e16dc1ce81cf1e420e74766866d1542260207cc053089a26fa04dc4b10929014e20e86c700a501ce8c0901503fa080c1cb910080a7026c228839d07321acc8b59171201201cc0298203177d014e0298759073211441ce90090d6645ac21d8075000e193446083e100f604bc0158a9a80a710743c1841d0e660cd4029933680e7026c07e80f90a4201ca07ec399073a45c44468075083a026c07e8451143a1e6c015818d8a4e037a039c075083a026c07e80f90a4a14a403983f081f3070403a841d01fa0e641ce91710dc606648b7818d01f2066a0c6c18d1285070603a841d013616e407e8399073a1134097879b0fc61b8c0cc916f031a066e4a689590d8625520ccca4114560e641ce8a390dc61b0c8b7418d873211441ce90090d6645ac04d8501087601d4003818d21f215fc559840b1baa07048b4418d8aaa0e641ce8e171c2a001c101807b07c22304326864b0afa14dc441883b0cde45a207ec39908a20e7480491710d6645ac226843b0be617bc87c916f0406063439980fd0396066c0cc8b31028d06661018007033225dc4b586c90f75066e17a8399073a45ac80490f9040625340cd895883970bd41cc839d22d6402487c8203145629040cdc6c924420c5489841998732) (ReplayFast.packedGroup 6 0x21600380bd00f301e4001807314be1acc03b80fc80e7013c0738002800f02141ce80771e5204dc00180850d6601dc074802d0be6001c1f98073032e052c5f5807117ee05020a5c1970be600b41f9857f0b0629dc2028bdd108205061ce81411e3e262452685fb149d01ce07485f3005a04dc04283f3073a1acc03b807313960506791875b1e4d04de16380e980f2000c3598077009e10840be80fc80f73c7c0da8ecc80f3000c027839080df020c2104007888e29d2001c085073a0e643598077009e45ac70a8e17201245c421084230876111c226852b0c4e000c87c85f3072e01bc14c819701d244c4003815b22dd001e039804f000e1d6c67281b9141a262446088c3117a0bf417c83e11046238447e807900f6470c36886cd186e08dc23582d50b0a141c2ae839481d3083410a8399073a01dc8b5804f057e0ab48b78b3b06421d6c0ef8341141a29448b48b8d0c5a2932037c39900ee0e7400190f9005601bc8988a1709bd01be1cc8077073a000c87c808522e21acc0278421089a189c01584230a5610ec8b585f3035607140398399073a1e34071916f0eb606e4583891a800701dc1cc839d010a45c4359804f084200ac211852b087645ac0398003226201bc17a8a8d037248848b78299013501be1cc8077073a000c898818b0d660214804916b03c2077c11e82251a2a03a41cc839d22e201bc8b740e98d6607840c581df047a089468a83670056026e27e80e48007062c03b8399073a02148b886b3009e108422686270056108c295843b22d601cc00682a522de026c67281b9116e0bd490381df047a089415c81e307320e74001817904d205ac85b409b87320e748b8916b00e645bc3a78140810b013c210802b013602143598077009e03a444e8a5f01fa15fc2028bd681d31acc223844d010a013c4748b510d0e2f5c04d8b5f01d20e5c2bf8be7031903a61cc8077073a24e48988dd50a02013c211871500e643e407489b1136e07844e0855705ea1ca454684692442272c4af82a1068903a60278b5f17ce03a4293852901e2079c11f81d281d3021407082991a2a1bc45a5409b809e2d7c04286b300ee10842118653088e1134534821b0a42026c5f3802b16a21a1c0748dd503ce360413040e9889a111c153409b80ee1acc042804f0842194c223844d00e6086c4d7842314d214844e1802b07320e745a8815d01360a9c8b3409b80e617e42ff89c106de25ea03bc04f01d23584508804f084601dc04d819501d2013c2a08421178a0734259891303bd026e0ca804f01d2108c5e281e10966244a03bc04f01d231640398077013618d44d68423193e2a34127409b80e601dc074839d0d66013c62c8195138e08a4223844d09ea26e44d8855d0f0e126c278853b1192257c04d821b0a0214840a585850e9e26bc4e181cb139501de074822904f201dc09b844d039b013c0748c5917ce1acc11e8447032a2f140e6821b0afe089468a826080ef03a421d804f18b201dc1cc86b300e645fc83b917b0846113c295917d03720bd449b823a832b013c210819501d2111c3f488c8844f0e1411240df844e037a116c9330a821262110c3370a11072e361846705f503a602784230a7610841cc839b01d208b416b915d0396077c4fc81368397013c62c839907361084211853b01d20b5c83881cb22ca08b4295843b00e6000c0f182df0ba6176c5d5915b14522c3487b80290606458c0dc915f0432088459f42df87320e6c0278421084614ec07482d722ba316483881cb22ca08b42a0852b087601cc12682df0966124c0cc8bab22be06e48b1894f22b619b44e081d713d90b7e07485d1009e108c29d81cb00da125c0278c5907320e6c21084230a760b5c83881cb22ca14ac21d80730a361b5c5d5819922c606e48af42d78bb212ec55c838d078108b623b827903ba2c045938b8c81d3013c2118421045a11dc464827903ba2c0407485d5081e07041e0422d8396116402784230a761084116825d05bd04de027813705ae18bc3198a0285af013c16b42df809e0e641cd916522ba458439b813705af28243188a4884bb007c12e422d809e108c29d8421045a097407442d38602096212ed267097a0e341e140e9839611640278c5900e60e641cd80e8845b072c22c804f18b201cc1cc839b003e03a68b2907122ba458439b89c703ae2eac4f7407381d201cc027822d084212f412dc3c308ea0cc2116c01f00e507fe2258ad081d303a40ff4137809e269c30e899281cf113407340e980e6007c0278229088e113415380e90785039e00f844707b2024e15383c280ef039c049407380ee18f40fe804f0732001c1ce839b0842108c0f081dd0a560bd41a480730d8208b47078e1122b2072c62c916520e2096c4e288c90a02138c12e8b8d026e28c4506872512ee293447f858508d21f6c26d810110fe157c41d413780ee08b41cc839b073a45640e591650ec2190431e804f0842108c039825b04ba271446484e30a0201943608a2d12e2136c44287ad026d0976503880284b708b41cc839b00e601dc0fe900704060ddc87b422d80e6013c210807703fa0e641ce83971ac2113c116407380ee18f40fe804f07320e7412d83971ac20974169875b00e62844116c22d20110b4e0278421088e35840fe839700ee18f421181e1069207741cc8a0d13f22e345288a4d0c5a))) (q (ReplayFast.packedGroup 6 0x25741dc84a8812301f449c80cf0bca2a0404880fd00623d3456e8f5681fb00540048c971d4d024603e85e5002a124c2408bd7142a109c359803305b200ac1fa8b3907e20ee453480fd0121124e252807d0d66124c007801116ba39dc74584c304061b7458c808489271ec406c8493006206a47aa44a9895210a47fe84692065129603e87b1090a1294254c0311ced129600a849388523a8223ec015085211f2242c03316a511f600a85ef1e6211a477a4405878614ac16f43d1803610d420284c307850d563da8543174211446b080270db60f441f6407d86aa01f40078015002224e47418f011de23c543ef843518a23c64211843b0a86295c2ea800d1e2606d41548abb05323c6c0118e9d07363c5c0bcc1790c45117e30a8d15252901f603e83c583523c4a0bcc4eb252901f61aa80cf00fa24e40bc83c508be3bc456e8f0088bf006c21a85d508bd0f165408f1882f324e41e2838702f22b745a78456878b2a0406c901e84e309c45758622870f006c21a8c51084617541c383c488af002464b407d86aa2a04067893900fa277c22b912f22ba45847d081e904de0c0a22bc45708fa2b7478c447da27e44ec251819680fb0d5449c8a8108fa0be40188fb100fa3eca23ecf9308ef00c417c44579f622b747c9435586aa115c23ac0111d05117e4e2842311d20f142a1840f06c5115e1aa82f900623a0a1aac93906a9073e2e78ca90036073a1aac457001e00541aa8f0088af20a422f8f13089e3a72054c02318ba115c054445f8bc6178422f800f002a11d423b85cf19523234628878115a911de897847122c511d61aa847522bd0d562e7835488eb401c897916308db00e46014463806611a222fc5e310523a740198ef108d23c6a1aacca9039f10d44044179a00e036601982f8819f05e434580cf127217942f585ef08da119406c8d61039e11dc23a41cfa28a451c1aa8ffa81b303647db845f23490366240846308ea113c23b80d91742073c1e88948839f117c7d140d98316073c06c4477889e117c7a940d9873e06d4213847712ba11445d080510872170423e86a30b3e036424282a11e4d12165cb8b930c7e2e6a240c44d150511de7a98473204d11d67da91a9006211a2231d14508c63e52239c01103d2206a236c5e50b9e17bc2e5846c86ab00cc1aa446d9de611b400a916f08e30a841b4446d9e3e113c74f801723d111a618a8ad682f31a2c0bc8f1108d21ec43474469950211a2235cc61065111a649c8ef31d0a119e7928f2108b309bc045417988b21a2c0bc8f1088cb00447424179968e05e474f44638022117e018842882f34ce4101817918761ffc1f38e8482f300cc5a380f51f6a004449c914502f20a64150802b2352026e5b6809a88b3033c34586b31e45113e0198428888b11142f785e92105111684a85eb210d10fe83885eb20f110a618a8ad2883700944f0433782aa2abc08c83371241105e1018ce4849f08cc12741eb8e1e2cbc0f5425581620952208cbc913e9102e00882f8835b00a40d6440784de0ff21ffc31510410ff60a5832b23ee1fd438d43f385320bf2121c28b04850fbe4ba85be87d7176494d43e7802200121f2d1cf23ae1dc40c98191053207f494a8b110cd10f8e26386b487c31fd419543d9a3ae0c7a103c20703c10f4e101808487930c5457943c18df210a45368320877f479c19443bb99120b041af43b5801221321d7c2f7063d0ea600a81a9863e30fc1944003800606a21cec003114d0e6e0018a008117000c0454039800600e21ccc00314b108c60018230871b000c493437180061f9a1b7c00318dd03ee00180fa863b000c18e4005800600121b4c00310c50d9600187a486b3000c30c435580062da21a9c00315bd0d4600185ba869b000c98e4255800609521a4c0030d250d1e00184c4868b000c242434380060f4a19ec003076902de00180b68677000c60540b3800602ca19cc00306e10a8e00182a2866b000c1aa433180060d42196c00306990cae00183468653000c19d432780060ce218fc00306510c5600183268013000c004430380061faa17ec00319c10bee001922885f3000c1f340ab800609bc1a386a50fea0bd40558b4285ef22e45c842df893a021a16bc4cb16c501c603885a7105a2c6a16ad1f702950b3e61a8168857f000c35242bb836a0a640d541db965a076a15cc4a31d7d0ab626c854a80fb000c13782a100f90a960da81aa849f075456380dd81ba3364071415b8be2056a11fc7190c6d08ee17a8c88846f000c2628737084e297435042298bba0a542658a2104f508264ee929e83cf101c1dc41cd995e2e1a033c0210bba309403341cb8bba36640e48287057224920e2c02109960312033c0210bba18140338b868373068c4558b988357000c21f4197800610ac15d4037803a00da0cac00300f9063600f8908806f0a1c01b417980060b3c917415d803a08220a5c003068505062f4877117461484003413780060cb207ec4231b5e2e52074c439097612c436f8b3481cf11cc4cf40939602198a042c003185101e655689f480ef000c40c834280e7000c251869e809f0a8457a91c8800f1b8c58b86ea800701dc1cd839d1e22013c6b0804f0842013c00182ed089a001c00583dd0125001e03980070006297c04280790be608cc07381d5158e038a073c04f00060bb422682a71139) (q (ReplayFast.packedGroup 6 0x440a384a9094a1ed42958d61004e114400884ab096206d40b387f31962124426783ed08f60b62258c09b1d7112ae04d81e91d7512a6138907f210e0a845904147828e3ad2252c165013639e40b2809b00220be40178e9288bf00ac4f04271927241a20b2c7a30b6a2be44094141805e002204dc1411052026a0a0c141001e478c04d4141808611dc73d40ff874e04da06dc5ef168d026e04d827102ca036c21a8c51084610ec295925324b2133c0218435039e1f7c6288387001e3b5c1e5818b000d036e0218e9501fe09c40b2809b008603d44ef800f094a3b4c4f087710bd20fac0a080db01a205c465d844f870604d20a0ccf50282240a07fc09b01fe010c16bcb131dad0596138809b079603fc021818b05ae0e1c0e7801b086a31443ef8423087614ac9299259099e05947f0800788be001a0b2c03306920592138c09b01fe09c42274459a5364a543a4851b0c46108c21b86ce84e3010c74a8b1300863b5c22c8ec90f263b4c46586f904e24a6c51292dd1d9e177c21d894107f607f401f8c6d0dfe2d52138cab704e1116622c84a59d9e124e2398ed088b3178c22c447985322b8a227c2d7031b20145ae40e9a182004c7bd409b81fe026c07484350846010c07a83d1070e314421d844f2196188c2a181cf0fbe094421a801b098603bc0c688df07860dec4188af687a30f44347444f9fae43241cd90c681d3010c07a82d7001e3b2c176848101d216e415388f881d312040744365801e4cda04dc09b00864ce4765409b81fe010c22790b51ee62d740218fd50d6642f407a836505320a84860802b0bde026a227c80505ad0ede2f785d0871f00c40198f4885af010c16b80d91e910b5e02180f5100e0be2154c9f502f332c493684d91129051e2f28b4681ff010c49c8ec681d328545eb404381d220a4021407d80fa108421285430cf501f622a81ff0cf623a2021c68b01fe010c074807d1d3e0b5c0a380151e063c7c7908435039e06d421187df071e3c9423982a91e460a640bc438f839e1f7c0da8f2515763c9a16bc147002a0e1c7814147828e3a7c2278f1e828f3a7c019846304aa0f9207fc0430d1624e4779404381d2005c8f1893901d2005c03e83cb031603d41c783b701fe124c16b80431d523a6c21a8c51039e108c21d87df0a5649642678478808724e400b83cb0316010c21a8c51039e108c21d87df0a564964267814708f3001c67a8837252a03bc0c640078846150c22e85c108f2001c02e8d230e5207c491a4147802e10d42118543039e1f7c7988f431e7206d42398f3f0552232c3118299054e03bc46f80e106f6051a021c18b1e1a29e47828f0708e63c2446586f90bd24a6c3b892dd0bbe298c5178941008610ec386449381b206a47504467907e181a07fc07d01d20e3c1db838701fe0b5c7868e9b156e178c22c82711e1111662218203139a0cec2678369267a1d5207fc0e9070e01f41c783b701fe3a6c01983f184aa3c3455b8f0a876f02441db84851d410ede00a80ff15ba12141f8438f927203a403e845908ce0e3c24989391dfa3bd474c843518a2108c29581cf0fbe10ec49c8ef708e6496477c84cf19ea20dc94a80ef076e2342249c9391ddd0e3e777843518a20e3c2114467870e3bba22cc93908b10b5e3d38acf0542208c16b4459890a3a6216bc1632385045e24e8489022d059633e887907ea0592074c2d708b203a461e807d01d20b5c4c6846701fe3a3c2498e8701223a02249cab71d022b747464467927239fa07fc4690f4e13641508ad710464abc65880fe85a30b447cb43e59e4e2adc792438f8a5610ec92942d19f3e2adc7ce41718bd205c2074c07d12720b4416b80e9071e0f9422cc68b1d090f9673b8e871d1206d42398acf1d163a3c1f585e91d1a0f9413787ed103a09640588158871f0b5c0748f971e9a2b2c22742d78062102a074c38f1cee0e3c16b80e91d090b5e019838f0baa2a7422c82d7001e3a3c56b926d1962119a16bc5d5153a11a412a82d71f7911667cf87a7159615b21c7c0310022175454e838f01d23bcc234825505ae46d2074c547142203a424c438f8062004432787a708b2095400885d5153a3d0c16bc01f09960b5c0e887e507ea0e3c64d867c84ab0c54410826f04aa20e222cc0310022193c3d385d5153a3bf2168c93905a2124c7fb8f4f002200c421484692016404c55b901108b24032249c2d100fa2d7423ec033146d11ce221839a88cf318c4878b8681d310bc2b5854701d10b4603e809105a203f45a942d180fa005449c847308ce3a7c73b803105a1119e00a803305a23bcc74284631e4e2adc2334473890a3a6473b8add0cae1e9c1f8cea706ab2adc75442d18a8e2844212842708760b445d6832481fb00c40198f5481230054257407d81224ce403e40cf84820772048c07d019e062c0488b47004e358422887b506aa179429580fd14f20b6423d847f07da023c0fe84cf0f550b661aa8ba10872358207ec07d01221ed42958d61084e2d1c49c85e50bde173c1aa8ba108a2009c24080cf002a2af42898363071e11fc1f6808f099e21bc24e80fd16ea11f40188e8c81fb2be439381de8123124c03e848117ae28540488b5d084e062c359893901fa2f7c06c8a79201a402c7a78473201d03f67408eef1e1611647834091802a124c03e848117ae285449c8091090a) (ReplayFast.packedGroup 6 0xf5c213843b083d04962a481211a8a043c498867b18b102e62a480b925fa351424a81250d9d09fe13f8262864b110c192451f89b2147a2b8c02302722e2498a456789ee126a2b2c9eb0131157e0f1855e8ac70a643c74077860214d403b456183fe2a0a08fc4d9023d0d36150834c8a3f110c1018852882f110c20b44bb88862f1a245c4d913990c1e21a885718a10b2e3898cbb0b6222fa13ec2af0641092640683c281ab18a46b5821d1bba09f418380d51485055614c8a4281333b2c04c8ec702aa09241658ed71d9e04dc936896d1d910b2e94d89990bbd092609b926d1962007c1658ed70bd235440cf893709c60f0410882490cc619943bb843b08920a9c92b83f5078610cc47c8a148597121c26c81a1178e0fd421d8421084a10cc295848b093a0f1c2e78b65107905560aa90ab0596429c856843d8a96133c09b83fb08790b2e09b926d05960e6625e801f13c24a2c0cd884b0a8231442108881045e2852165c549130610ec25e851f07ad05561cc90d3213a001c871814b11fa24dc36382f50a561c8c39a815505950e661cc8ec489272324220c4b504590e661cc8ecd0f423b242a58137099e10f65da83a687333b3400389370d8e0bd429583991db208c476843998d8e24dc18280a9000e02d476a84bb0bb22ae44908b748133026476742cba1be08c486d40999d8e026476941b7884613042c78129107902667658ec50132124c00383351db23b4409b824b08761084213843d08820ce41cc81e30f0e1cfc0ee81df03fa11bc04280fb05963b2468087a1036e1d8c5f683a6892730f4249455f884e0d1a20acbcb00d5026604c88331d99026604c8eca84b710d400d84bd04b6314204ccecd1d8a3b1c04c855f13c1026604c8ed3000e0cd42b0439d8bea174219ace950886092e0018ec88133157c04c904f21ba42f41fd800d001e0cd401893291ef1026676780071db2157c00384150aba092c3d08ed10cda3b5c3ad839d194607f404c8d4b011d15868718fdb0886080c05b80b521c1124e2498e948abf008c76980071d2a3b6405a8443040602dc76b44f3888613ca19ac335029e479c452455d89ee281c24d43938bde0ee427e82c7072515662e786bc8aaf0054781455585420d6227ac0c5132a02fa209c5f3112d0ffe215833887db25bc19042e590462f6a088c11107fd037e06f802709ea125c2288d6108260fb2164c791262a0b9468a82c883b300540098f70814b02940ec4553867243ba2a3c01924190d6e17a81df03c2078c0fe866d01f6241431b422783ba077c1ad82270f990ffe18083fe8a7300bc17c42b7851a0c820ecc2b703b1111e29c86c68813111c2048bd08497307c125874e8a730bd429582a28a6f09a43e143ff87fe2e3a23dc26f0e6e231206fd337001613d441986c7092e150406f8523178a232420e847b07d914a61cb83a103fa10ec05b4521957e0caa28fc4cf0929090e2a48aae82a7054c12145058a0a3bba28cd09700223e020cac1ab17160652289c3bf1db9142e77780151d8d14264f88ec48a0f2dcc74d43d187a23a52282c0131cfd140e78780131d21140675980131cf113fe78680131d1d0efe009897f1cf9033e0fa80cf0f3d09de0c3827703110eae1df83aa89f70a345ac44f3840602da0ecc5ad03b20c82197c5e3065d0cde51d88f280f7058403d424384860cda0cbc013032d01b62e7806c89db007406244e7806a2dfa271c30515c113862ca8aa289bf0dec3ab44dd85de1dba1b6c42f06d9136e10a8b3a834f15c40d344138a3e104a263c385102913162c687948983002c4594155848605520d6c5f1035912e60b08006896f175c5e1427b8bb609ea258c26f065218ec15f40718bca01c41ef8a9107161c3a255c25521f912a64568cea807300e48e4441189b2104205cd1e301724bf2216c49d08590fa62518efa87a3005474d43af8dea40921cdc20308860eba19ec01704ae2a6419e852b06ce3084573849d10910cf62478b8104ad0bde18b87a3190a16d216cd2631046209a138c03f162a0c820b1c0151e01051e2b3872c82230a840b1408b84d2022a075c299056a0b145a581f10641026e221820305ed02261348116800f1a2c0034043835e0cf2003c0071d9a026c044868b0086001c75b40898a9a2d7c574808902c9026e3458007008603ac0c5809b1d6d03ae0b28043000e03ac3458f671f920044017825508d210a48479091156e4222075c043000e24e4345906a800f051c0038b5f15d215340758089862e1e8c2da808900ae0442075c18b0137153457483170f46223c07587330cbe0892040cb5f111a015c2da407da0a22adc826400781363ab40a3809b05b210d400d8c51084623a421d854304e2001c03e8a570986489c2ea83c3116602041fa8527024e017492b885103c6213c134920702b23ae2003c09b028e0b641388c51086a0e1c00d81cf0fbe062c21d84230a56494c1e58ec107d2001a138c829086a108c2a1801b039e1f7c628843b11d20e1c1e8907f1f8e421484081b50736420c4658623054e0f0c28c87e31746421c55d827085b3026c0a382d926723ad2252c6ed0dcd051e0b2809b028e3ab20b1c19502c606aa0a3c4a5187a059404d8e79028e0b6604d893905b23acc0488eb885b33acc7588b1315ba3b0455b8ebe828f129404d814701b63ad20a3c09b094a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec40384143882a335a02aced300aa24e40258055126e0bd4363852b0aba3b641518ed680e70dec03940559da6012c345805503820e7c28580550382050c4bf8ed907020804001839f07a206342848ecf079e0b0c76b4201873e110c1e841c183823b1a0eac381049d07060a1804b0796038c1958e9506923ab20d6c07f00b1050e0258055105202e409b8e7b0c223ab2072c43113890156025868b00aa012c0a190a72186003c006898d1faa039441986c7209214ac18090bb088608c485f8ab7049642e2072d0c3214e43041e78029212d0156025868b009620cc02a80e48287012c091c8330731015602580551066048c85390c320920c0485d85670a5613dc1188bf1217d048e0258b250ace478c0e083bd1389015602a804b0796038c072c0e5209211f47ea40e58796012c071825b02460be2071c549130631646d7845d0b5e24c45538c5480ab012c071818b079601542b290a680ab02e48f18c3d21864304824875b08d20a8416c830100622d2c48087251ee6015446c40e380963b1403ec0251606085c0af8c9f106601e62f3831906f60df40ea860a80973b4c0258ecc80e70e2c157827e809701f403c804b01c624e412883cb035a0dd404c82690bc62adc1dd86ed00e63b52071c939073e1e6407180e500660be476b85090a3e3b62072d055208a147c82940e38052003400782f90066161a025c07d00f2012c49c8fe304a20f2c0718fe11aa23f0429a86011fbe2adc0d6809881c724e47f189370f320bd47e080a78a6a315a025c3cb00fa094416d8099127201e40538ab714da012c65c85e306ea0eec13982690dda133c3658ed4814f01f4977802323c6003c17c82a920a600c49948f7a8097109449c92ef0096050c11c407d9d9a01f403c80a71d8e15c42c480e50f26038c62f813704023ab44bf857484030134652820681cb15c41cf8123031a0be2053c0a71d8d02360fe808c814f01f403c80a701ca0e04071c39f01c606341e88443066a0b0c76740e381c6000c1008ecf01c62adc1bb82c38bc604dc18f926d11720f5c76284cf01d60b0a100c0e30006080476743779fbe0b1e09b84a30a221802100cab70bc6038c09b831f05f249b445c858507ae0da4267829904020b0e1018acc84033d247ee8fdf02ff128c0cb40e5814e01f40728029001a003c17c932902470e3c4038f5c81cb01e4014800d001e038c99480030052003400780e51fb614e47bb40e586ee083417f8ab70612048c089852b0c023b52071c43b0886108421284270a5615e43008fdb156e3f7a053c07d01c603940bf844300f20e7c014800d001e4ca4053417f9fc63f042c68fe081c7038c072c0e509163b5a053c3cb014e14ac09cc423084a36bc697845c81cb3f445898fe081c701e42ca80e3026e000c0bc90e081c700a4006800f0b2a14c4443808d041a075c17f8a3f067e044c29580a7a4a63f8429c8f7a811b14c42f382c30b7e0e2203ec07d1d99012e8f180230842023423f804b0c1101f67638079014e01f40038571208a038c30889f481c7001c4148f7080fb1624011807d01ea038c09c830102fe133c1f980e482ff14d407a817f24b20a6421d8a6b01c904e60118065058e04e4471829915c62d2c3088f7d03ee03aa09ccac50cae20a47be407d8b12008c09c90450402152c32c807c827304e464c84e1099e4c5468a82b50642172426081dc89c3152c32c8ed5156e3b3a260c24711110806267836905320394071c143100608e421240a780f22f5455a815f001e179c0538a5521c1029e58183cb04020c442b884d905ea085c64f8ab5004a2b1441192af04b20a6413481c30b7e0bbc07180a70286166439784a58b722142100c217193e077458182011a2a0acc18c83210272091c606420182be179c10b8c9f03ba2c0c55a820103860c64122837b03a901e676980791d91107611890be85b7034c10b82bd03ba0b6c1bf826280f301e476683cb0b1201d44ef809887db14ac92943258c5237746b542ff8a62179c1f642c7a14a2ad47f1424f844e08ce6ee81fb03c20df418c40f78bc6189203cc59300f2001c2b880f70afa425c82485cf07620b1c0ad80291faa08cc0068033001e0c9465b8b2a81ef15c400380f713be15c40038ec5040f17c4163837702b600a412740f7956a41148f189a5001e11dc7b840799d9a164c7648075187a0e0412882ff00f2089c0f182070a5603dc1f1c4c1244d0e061bc8385044a327a103c423084e3b5476c83471da101e617f80790a56081c64c830701ef3b5476c8ed1016208c40a58737084e0bd447e80f7070101e62ca83cb084610946d784270866138422e859b1daa01e476c8ec51da202c40a5873709120da443d869b0532129217fc3cb07c610742cb858f05fe153a2cbcab7084208e42178596883b2adc2cf43e38bb22adc1e5859f0a8a0f8c20e8a56840f04ec085820687c710842c0842f1a1a0f8a2cfc4251b5e11742cbc5b10d6116562218e94816308c4058834687c7176437e83e28ae302040b24201840211542b845938b123b32260c43518a2108c260858f0252153a2c6c5350602315a2c4c2a91dad160e10081390896160a2c3c2a920a516167e8802f1ee1160e3048c0c8b0310842128545142915f60038c5f212d15de1fd831f23ae0f545db83aa879f300c1e78416883f188420f4573875a) (ReplayFast.packedGroup 6 0x5960f4834682bf057c2588ea682bf12c403a818f1d1a07ec785412b82ca2d7c21b854d0f260c5c299411789261b1a089c02f1ec1040e1da81a2819b15b464b404580520112038c26f05a5011647d804505f23a4c01793291cf10116022803100664ca473b4045946e00b6022802d1fae00a499489e11eea063429c402d8d5201c40228ed31da217cc01683a108760e5c0fe8343016e3b3c1428ed680e3011413f8ed880bf1f648fb805e808b01140388e9c819717b410c8c9d03c2078c17a88f102cd016e01983310fae14d4103811700b501c60c78070818710d405e8c59073102f621a8c5110ae0f8a038c04500e1020e293841880e311d429c8e82808b01c404180450d6600b42f98ef90a520a1477e4083808a1acc01685f31dee3bd40f38ef880e309fc77f804584fe0114038809480bf48ec02f407180e2020c01685f301be02f48178529050a40b205ec02d0be6040c2948285005a4ca47ac8413207e17cc1d0844d072e083410a840904f240e41ab870506420d8c0df812b0ca6030c06687f3104222a40d780bd0532032c9578c9906023f3a066d3171962139c1fa857f099e03346c98c991f9d040e209802d0be60e841cb90412652174c7ad801504f240ec09b832b085607a498b87f516ae0c8c0b34083805a17cc06f8397074207f421d8083204a0d0c81340838be600b41d0843b072e07f41cf80830a521e3400a90331b2a09b2041c02d0be60e8421d839703fa020a038c071012b1acc7524083a06a0d0c81d40718d6600b404180711d35020e01685f3072e0e840fe843b1d420d0c751405f860214d46c98083255d011606f827f0d66057c0228f230be600b406f8f290a520a14793404582be13e413f804500be1acc54b81fb1d15017e3598f08808b011402f40838ac6040a022c413002a102401685f3072e0e8410a820d089a011429481fb050a4ca47de808317ce3db401983010a6a08143568821099e202a022c5f3005a0e842268397041a08542098409008a4ca47df84851ede020e13c83570e0a221c190836303ae0cfc29f8112808b0a147a3839703fa17cc01683a1087634e469a820d0bee0bfc18d8f3b005e005401685f3031610ac0f48329064e0ff43db9207267a09ac02288a90c9a02543b381bc80bf0dac02f85f3005a0e8421d839703fa02dc14293291f51017e2f9802d07420e5c041820d1f561ec417f865b03ee017c0ef436b8be600b4008802f1e1e14a41f8415f89f209fc0af406183ee0182136c02d0be604dc19383fd167a4cf4135826d0942127c325864d0f1630421a0c02f0815057e0af80df06823c820afc6b302be0df479a8f3b0be600b41d0843b072e07f41bb8137064e0ff499e826b04da192c326878b0cea19cc3b0876306d50df600a8f0686ef00b42f98f051e662b7429482e718be3cc21b5cf071a3e2fb459e415f8d6600b40af836b26523a2a1b5cf2d06e63c220afc5f3005a0e8421d839703fa0d0c799852902be3cc21a0c6b3005a17cc06f8f1f1e46079e1cb83a103fa079a19bc01500223e82185c56b09990ba62a68b5f1926044a13fc27f1de209fc27c80df1de60ba42b88481072e2f9c18542e98a163bec01685f305d23bba176c02f00663d9213fc27f05da00a45fd800c811f17b404742ed89f2037c2b88481072e2f9c766802d001a003c2f98ec906163b54174ca5b026d0956019825484ff00a44f0868b04fe0ba2149c293153d0ba617682e9066e00b49948f4f031a12041cb857117ce3d8c185803304aa3e9a19bc413005a4ca40c68481072e15c45f3830b1eae3dac19ac34906550ba60169329031a12041cb857117ce0ba41858fb885db063c741427f84fe0bb424083970ae22f9c00882e906163c2a176c481072e15c45f3801105d20bb4185cca5072e083410a85f3005a0e844868337064213a4185874d14d21cc2176c397041a08542f9802d07422434190830b190e0d043988f3714d20dcc3d88f2e85d300b42f9840684ff3c040fd8e9c84270dcc78a41fb805e2d4a0afc2850725023e10c83890b4a24341f7407d80961a2c03e404b9682012a03cc5d30cd61892025c21700f24a4c111808f00963bcc10b8bd5004a0774581800f04fd023e10b807925262f5400781dd03c62c0c17a8ab5004a023c0fd914102be433a0fdc025042e01e40ee929317aa003c0f18b0305ea2ad4111805502be3bf2047c025042e01e40ee8c9f17aa2e74047844b181a0dac19a82e908360bb429e81ff00f2085c3d192930a56077458182f5193e20a407781fb1ba6258c451821301860a6424e8c2106ee21e2174c335004a085c03c81dd193e4a4c5ea8b9d011e112c606836b16060c4400781e305ea2ad41d885ab08360bb429e872703fe3b2c17485bf034a1aac134816b0fe247dc12c8ef085d30acc38481c305d21ada1bbc823255e3bc219ac025042e01e40ee8c9f17aa2e74047844b087630341b5841b07da0bb6211872b07b62e52161c4d9112109fe17a81e302bd01e616d827f00f1012e02590c484ff0094994858282bf0ca417e92070532313c0b34079842e00940f0815f193e01e2139c14b23ee0c0495787c106e1092e2e08701081e299a11cc0031e3d081e1a8876484030a641b74027804e11443da8d6114d608e402884c5076647a20f3c43b068507061ee840480e30bb4539882f03ce)) (q (ReplayFast.packedGroup 6 0x2f34020803e86073a4476184d900222d2217fc01115610bae02481dc85af498c61d81fd15620b0c13f42cd9d0e0f9c75042c383ba07840f182f5102e056215ec6d50c510a260088e9084ff00447464273a0424a6c80e4243a3c63aaa11bc1bd0aa2227420682a68177043408a80bb015a170c07041758bba007c0ba409b803e026c08091e3046d05d60ba80a2846f100c0f18391084e062c0d38eab068e3a9a0d3c1a70289071680f8ff9160a3f1a080cc3d0059026e032802d013604040e241cb88a600fc33341c5838a062c00f81450722100c21381e30bba072c1a3821b86563bec1728f428397177477f832b05ca3d1a0e2c5dd0316007c6d282870146151c0bac4dd04ed051643a891f038a091448c410181360194016845f028a062c11481010722100c21381e3068e3cf419c8f2e828b04041c88403084e078c799832710ee18e433884731e8104062f485dd113e007c1c88403042a10bc10c8a1504362c0429384ed051a00fc4b486628137019401681a7013604040e581330722100c21381e3028a0d1c0ba918d236a46bc1e7914882eb0d1c0ba8f3d1e320f3c7a14175a27e455c28f827e828b04040e581331e3a3bfc0a291b708da46ca0a2c0671e8d04060d381c1003e1b7459184c3085e1acc38783de8137019401681a7048605f411b809b0722100c21381e3068e3c9204dc5e300ca00b40d3817500ca00b42ee889f0382007c1398b770722100c0de81ef06423cf478c809b0faa20744388101005e05141428ebf06020b4c6bb80891b2504060a282851ed614d4019830105a604046bb8797059a156c3df42858a8a0c3c08a42378412007c11b817504fd08de77d85dd02960f4c43d81af030e061413481e3046d09fe8a982738722157c201426d807e2444127c1e103de092e1878320848705f478e85e30bba05d41cd8f4082eb07042ee889f007e0e4420181bd085e07bc4b4845302e9069e26581d1123e09d414a861f034e1ae211cc5e30495009e06f8026841b2b2c763420588ca3b320ecc1d90a31071614a81c48403005c42441c98096426a021c161008501f603e80288383072427d404b809600a2034c6c7126e14ac0344113884e2724211402d805a3a52069c6b30bb2007c13a84cb1a921c0c06940dd84022642069c0290702242c21a8581049d026600d9227086a31440e08422805b02640168ecb026e00ac994818d000a39ea04cc45f1d9600b606e8ecd005a034a030c2a1037625b440e887110aa044c5c7402d805a00a403083cb05ae0264593805480c3015401683cb0052018404c85d3253501861028055005a4a6c106805511961be42f48ab7042a04dc1b488b10532133c37586e91a461bf437f8061064108360c68a8f005e3dcc52a8afe840b00a402a83cb041a00b416b85d925360152016c0291d8a001c01641e789461732016c0291d8a00b410281e71da908b62d884530b01079e58980551dae3b4476c85e9026e1cdc496836924da21ec47e829903ce0f5c26786eb0dd21d64376871f09121a6a10cc19d137e0f1a10ac5e90eee28ba102c0dd1d9900b610280dd0052085410c822d1d8e354449b82f5005a128c09b8cb11d5a35dc76c402da18642ec0168230845b01542f490b121d2354409b893720a232c417a853509220b045548370843301542f483cb2156435c86c90d50e6e0c9c942893701320bd41828721033e138c3ac8682842b00a402a83cb041b04cc04c420581ba164a0f3c43b084a10842958427016106f600f842f08660a9c3f2836281bb048c06e41a586022e3a06ec0df1d961a2c02a80dd0bd200a40d290c3217620cc82486c70a5606f427b8272837b037c8538099126e2adc17a841c834b03740d280550bd21b1c4198029037a3b141b48299031a232c1168951119106f609b85751d59069606e80df0052026455b86c70a5604dc0d280b5216642bc85880b1074a0e8c1d341a581ba0cac41980b50ada411a0d1c19f0781037606980dd1dae0cac16c8ec681bb094401480df013201542f08a810d8e217446d81eb03321a0446440d380523b12016d0490a6a430a014c02d0f3200a415e80d3126e098c06e81dd06fe06920c7c43b074105e60188fc481bb0af401484db05d603720afc43511b1056e17682f8829f07f40f18d3e811f47dc496402d805a010c0478054823f188c211842508a619ea089c8e105ea0b0a004c00910b20fec6c7814f228e13648aa40cba3ae12ea061c033005e3d8a046c42b068d01d60198112808b160434b831e808701d4021818f0319010e0218e99011e011441980cb00ea010c01681a307963be404689f5170a110c2f8926d0f7a030c77a40cb80ea010c022802d01960f2c07140cb9dde3bec7798ef70946065c0c78e7e811b3bcc77c848b1df9010e0af804304860112021c043011a0cac3fa882301963a92021c075034602340af802d023e2adc74d8ea31d42056c1fd8042823f0234022802d0296238474f863d07963aac754811f0052104414c852b084a36bc22e813d104902360468833008902360d1808c81871bec2e983d724ae133c1fa832f163e107a046c15f005a023c17c802f0d2205e47918f291d0a110c0618f0304720f9404680b682f3079c55b813702f206f20f3c13702f206f4144818f03af3a1c52a8e80837b063c74741a38ae201120b3c1e30605) (q (ReplayFast.packedGroup 6 0x2d2c0f98092818305c494a80c101a2113a080c04701f3007401e818b16ee227c8f180afa5360114057813501da09da06ac03d1e09034e25183fb0f5d03062f4858a817b0fec2f48771017a0a6494a86e5099e1bb45ec88f4817b064c08e87f7099e210c23340a3828e1cca023c1c1008e21d40f7882b123e06bc04dc1730109020e8cf8fb3233205fc8c7407b9d6e1844742407789fe0cac754856d1d81011e0e085d7113e01b41908311003a175c0f081df03fa02140d7809b030d01162a68b5f15d236bc22e859d0b5e315201ec03d0972011437a85dd02010116022803d09720402022c45f008e01141048ef0808f117c023404986d20a8478d4047808a011c00f85dd06560b9478d4047831600f403385dd25360edc54e8049008e028a024c391086610bc201807703de0a9c3e5808309da0a34024882b03c101de2d88560808b30f4022406780ee0512022c045007a12e4016818b0a9a01ec17b404796be10bc05d845d15d1011601e84b9005a17745bb803d097200b402380450412062c0338e9901633bd477c84731ded011e0588045007a12e4016818b0722100c21381e300ce011c06980d5067240e45899026808f062c01e84b9005a011403380b101f2011c06084730179019e20181ef0bba227c0334047807a12e40168045016203e400f818b028a0824019804680cf09c41468174808f011c2388f26808f100c0f18391084e17740338f39064e04dc1b4821b068a1ee443b88b1053e0a6c3c387410e8618e426a84d10cee19e41ca8151029a011c6ae40f99e622c4c78f40d5a07a019c81440d3897200b42ee83af00ce40ca060d09300ce422a05ed09500ce423205dc5af0a861dcc59a40b1807a12e4016818b008a028e11485dd003e0e44201848d085e116c05780a304ee0bc41718b4d0dce1dcc15340af851a026c0c2896303a5026e0f7896910562cca045c4cf01c1011601e84b9008a00b203bc1d10c2e247a022c1c10806022c0f789690a8620ac399403d8246062c01e81a7003e478c022406d83de071c5e74045807a058404d8f21007a058404d804508be3c52022c03d008a0e44201807703de10bc24685dd113e007c1e580af00da086422e8a15054e149c212828309da03041908109020e345405d406d913e01b42a2813d0642045414680ed12ae0382057c03d003e0e4421a80450316100c03b83cb03de10cc24685dd113e04b40ba828d12d20c8468a80af098603e203bc07700f70e4421785dd113e007c116826d142a0a9c1414077803e0e4421a842f0866177403b8219142a0a9c09740778d660e4421784031602177444f85b108a6106421287cb0a56164424e81cb0cce308414681fd10e22e940514045807a100c0f785dd113e058404d81c1041208dc1908f211e760114036c13f0509011679b8ef700ee3aea01ec01f23c601b413a8d0d0bb2132c1b68c8d03a200f408080d3040a011403d84190a4a1ae413483e102d1011601e806d0bb2132c64681d10e06034c78883f5003e062c04587e5016201140ea406d817a01b401e8101040a06a478f406d807a040400f85d5070e06742138f251e523c840b28e84807b040400f803d23c609d4686843303a21abc2ec84cb06da3234381801f0316034c06a84190b62149c292824d00da1ae40df828f0126075422e842501820424083836101c1024e01f809303b9035606981d107ea17642658c8d0e06007c0c5808b0fca02c40ea858108760354099c47502be3a0a06ac3d924ad02c613a8d0d0bb2132c646870303a2114c11685e1084a28cc2c886690cc2084401f822b16cd00f600f91e3007902be38986e7073900f601e8101003e02f409993370316075405780b1011604f42a2811505ea11d40af8f93057e3ec2057c18b03aa04dc06a88b10116133c2d8813d0a8a1604087843b003e04dc195926d24c6495c1fa92b9015e038414c836923923a641018ef8826702f401e81010d6604cc0ac415f85f200bc74e415981620356195926301aa0044106827f1d0e0afc5378c3a81ab0cac55886031d4200bc74340b188ea0f12045c01f0baa06f40ce4041802200c4301403d803e478c020803d003e0034080818b0702022c19280b102b2109c06a8535026e0cac19380870fea4a1416b82cc82b3007c00684230842163c41e85b909920922058c32b1e660bfc748408b886a06dc6284041807a007c080817d23c6277c2ea818b07020e1c0ce842700820c9404580d50a6a2c3c79c80b11e85035675f8ebb02ca39e2045cec305120d4c12140419e3a3c6478a81651d0500f6080804102be00f404580d502b214d419583270552021c3fa9263250a3cc47a186d5058505661548ec081ab007c006830701a9022e6a8819f0bd20dd41608c89197609a40df82f50eb200fc0ee81e3011614d41b8408b9d720f840ac403d820201040af801f001a0d3c1218f451e663cec0da803d01163d1c0e683f507861e6421a8302811735440d183751d86022c748403d9e663d1435984c3099208543858f470dde13645e08a7d00790af622980e6842b067c10a85e9058232ec41e86de82bf1acc78e82bd1e323c4c0da832b064e02143fa8ab1250a07f423a815f05850af67898137065632c49318d77057a3ad2020c01f001a17542f08387033a035421981bd08a6109429585910cd2021c24e888101da) (ReplayFast.packedGroup 6 0x1474240978ade17041308097020e108a056c5d7015903ce359822681d70c6491a40af807e0232027c99b003a013c14380af0197151c0fa81ec815f013c1438da5003a027e132830d060a04d409884c70641020e00e828d09ba061a040c1f5003a048404f889f19a61a9a027c01d23c600240c5804f0bae020c04081f5015b02c43e84083810201660fa80590b5207940ee4081815a013c2ed80811de211c404140ad809e175c2ed8081007a02b428283e9015d02b658984ff015903060f98c2c815b2a3c03bce8f005e3aa2027c89f0012007401e804f00ee151c0c4809b803a04d407780ad1ba6026c379921e815b02b4211842508b6114c073921e8137374c90f865319d216cc2c7828080ef020414a804f16ee01dc060808308e241a406c8ff880ef020401e80770a0a026a03bc03d162601da04dc32b1d6215b474c404f803a013c0c381af026e02140d5809b196207f414c892505de031405f849d03c204145be80e0815f1e741d5404f913e02041348295051a02bc5bb808d010607f4027913f1f2605fc89d40af810202bc00e889f051a09b418f8ef91dfa032c74c40af8102007444f828d04da0a5401e800d162612b4056852b0c023d0a056c425084636bc04b85af08b9020600e91e30101023612781dc810300f40c580ad0102173c2ed85d7003a02bc263808c81ab03b409a40cd803a131c046837b070603b418c89b3026902be15a80ed018a254427a408d83a606040f9896906420b1465d4081815a033400e8187035e151c0c4818b001202bc0d58299048a02042f184dd124a227c09a800d1a460234068861b0dcd02362a3801d030e13744928d23035e02140fe8663003a06240f18547001203547518e770486023475340d583fa078417a8547003a002410180931d7a016c7a040cd8316002405680af003a061c0d7803d019a0bbc17180c5017e13d4042826103fa04140f040cd803a061c0d7892501370c3c04d40ad85220a3414a8009015a173c2eb817b03be07740fe803f019a00e614c8038819b0b2c1af40ad851a0a4400e800d095a07bc1908d1512d22ddc14a80091a7604dc65880d5018202b418a82ed019902b609d830f022a0434045c52b015a022c24840d5826e32c418f91d71a2a035407586e70af61c4c2d08b1c81d7133c5d48a6a81ab04ec1878115021a14ac05680e1099e152c60b8f2e819b408c0e2901a8187056c060c0131d0502be14a891f10ea176c00e84b7015d02c600e838507060a440fc8aee815f09dc13d82f10a1d028e07687e080131a2c00440759ea2065c80d403b897e294a004c183001200ec779400983060022022c50505f100264cd801d23c603ac01d80091de22a2c2eb85db007a011403a81f503ba274c3c9801d023e00fc2d880f305060a345f7851703023604070407581623ff480183fb094603fa022c075002601148a88fff019a41ba03acf4d1ec23e7428280cc808b004c0228ffd01a6400a022c42b002601d40ab906d019a453a004c01d007a062c5bb80a3018200ec075801d16ee003425681e3014607bc44f818b007a03541388045015e0022022cf93227644e41ff913c801300f402280c31ffe3e648a5807500260022061c0c31e9a3e5c2398f9a81ab2ddc00e828d01aa061a061c42b007a01140618ffd06724002061c075018611cc0bf914e8147007400684ad03de227c0e0882b12d207840fe80a3123e0a5493f8733035e183429581910d7610b43ff40eb807600f477740c3a29a454c7cd83fb0026040a05ec0131d09024e0098e8a808f030c0bc8f4e8077266c023803b1e21011e01d8047003a00f40c5809317a60302049c01d031602f48f18b6b05320a840498f1a817b02f400e80eb232e3ebc251801323c61d1c0a0901a81d700748f18e8301d605fc80f40eb802614e2060c0d5123d02f601e8f008077007405e803b03ea26cc0c082f504d20b5412c403b818203ac1fd803b003a478c7908e850dee3a7a05ec0c101d600ec023801d031606bc07c81f513a6258c5a581dd23c60a8411280bd1e4d03e601e818b01ab258c0e980d509b903ae01d80471e3d030601e8f030077011c060803a81ab0c5c17440c1923e21d45e981ef035e00740c5808503fa1e8c040c4dd03a5018601e8f0c8077011c01d801d01820354030808123c63aa2040c0d500c20fec01e806501d607d44e98b6b01020a6479c8f4308e623ac79f84cf023e16c40778af681d70fec79c84ff0dee034c7de40d5803a03548f18b132065035606a8b6b05423cc206acb13237246ec0f38fba818300ec01e80bb96263c3201dc047007600740c591e301821e4c075809383ea07742da89d3003a02ec04940c1803a03548f180c116e6034c75340c181aa03e400e8a8b01823a2479b801301a5030600683fb08e61bdc7468e8b094603041d38478815f227c5bb801d015d0476017815681ab007406a85cf23c604743c980eb1d421164796832b139a110c18f9263099e22e44ed411d803a478c5458eb91d0e3cbc75080130199035600e8b7723c63a1c7978ea103ce3caa01dc04700760352080c3110eea028a01dc047003a062c08091e301762a2c01d879303ea274c07581dd01272fbc22c8241019e089402e84c70cf602b427580e080772a2c00e800d23c6173c01e8f071d3611cc784803b0ee203042248299056a)))) (q (q (ReplayFast.packedGroup 6 0x2fe081852080233b7c060801100f2175455b8239065604dc3fa882324da02fc2c0843b0206096417a81e103be495c13c81e307ea231c07b40bf80f20cac4118ab7020602fc776401182460ca4456813719620cac41180e301aa0044082810304b20bd40f081df1dca041c17a81df03c607840fe834301f610ec6288f9081f719b411f80fa820f443419e8f86820b00442ec85d1039e39f206ac5210206035429040e3865222b4195882301c6040c12c82f503be078c082905f20ba419c831866d0e6e18da082c32b10460b4c776410382c21f12071c0e300220cac41185d901aa17440e78f5f05a63e42071c32b0a4209bc06a90630ada007c8f18ff081ab09a42ec82750996343435e40c18182033e76e8ee3002a2952060c0791dba00540b080c10f8a1482060c6fb0ba614841348bbd119a288411081de80f3058403e8edb0182117c03c40cd9fde0d047c4407980f20302061cff3005e3e3a03cc0c304de01e2061c3650a4101e60b0807d1dd2058403e8ee5065222b409b931706561fd499c8edd1cfa0dcc21581e91152139c7718639035e0fd42f2807880a3310c02840c182c201f4773816100fa030477580c302463b82061c2a91dbd03060b0807d1dd6058403e80c11dba058403e832b0fea00543bf85210186440c884868b17e22abc88584cf0a560d6412982a28187058403e80150a4209ac19587f50efe04dc06188291dc2038c062ce970aea3aba061c16100fa3b843458137262e3bb47728e7d1dd22bf40cb842b03d22fc41a284cf10ce02ca060c2a9220e43dc3b580152212148413480c100d612745a9848f20b200cc4148fe8818343dc7c1819706e610ac0f4849d220a0d142e987350d7902fe1698eae817b3e040178fe681773e0c0178fe8806300c47e1802f1ebd00c60188b448163481c04b40af807a155a056c4a30fdd026e98b926d0a92126c24c84cf093a15ca04bc1b5059e0a92049c0fd1ed1023e21084230a7607fa046c2a11765022e55b8e8e810b2ddc2eb80b081032ba42a683170f46197c399406d8a823202035c11305b9016639b81490651013e0a1847f00d50026004929f050e098c00e8da501960202022c0c1024202bc067403b9196045a004c01d23c600ec027828d0706175c0228009003a062c04b883301a9013e01e804f1dde013c0c580090076175c02280df007a3bc404b850500b1013e027803b031600242eb8045012e176c042806d0656208c1b4829911b61c4c45d80ba810b00f402382f90a06140418082fb05fa13fc14c88db0e2622ea036c03b031600242eb8045012e037c061803b031600242eb80970bb6173c01e808b000200bc0eb404f9066011201dc04f1d32011402780df007a2ddc282803b1dde3bc402cca551de900ee004804f007a2ddc02280df007634ec5d78139063e0c9c29588b9250a016489f913d228644ec8a08737186d016677f8efd082e3be2027c0bf015a00f402c80090316011405f80df003a01b480a90071f8a013c13b8269011e0b4a027c06d017e0164004803d202a3f14180803d1a76013a036c009017e00f402c8b77008e062c00e806d011a09da036c04501be00f469d8baf00da3c0203ac0e101de0664029836280db2ddc004801d007a0cac931882300da0d2454a84fe80db41f483c84f320f50166036809300b202b4036818b003a09dc0498009008a016444f87d103de25a41908d15018a02f202cc03d008a037c02c85070136021424e8075122e0eaa049c0bf012602b66698082812701b40c5801d04ee02fc022889f001200f45bb87d112d207bc1908d15018a0cac056821d0125031627b8b250b421b9a05fc0450136021425a898318b20af404f409b913e02fc04d8320817f007400681ef0959027e06f80e280db227c0e0806d0642027c04d8009153a02f6195882301773a4c75581a51d51027e0e0889f00da0c8454e809b003a00f4195926310462dc454a809e815b208c931801d007a078417a809f05422ee45c591c48127498c5bb80931806027e27f83491d81024e75e809308c63cfa04dc045061e04ec2a48114809f0bec809403b897e21d448f8aaf007605b419f8920809313dc3754045803a027c0278009007a062c02285d7012e0124781409783ea26cc99480b103ba1f340d680588093046c022803d009e3bbc024803d008e175c77785db0b9e022e004803d03160cac04582f905b209a406684fe810b00740424049803a4cdc02280c1007a013c04b852b0091025e2ed801d084636bc09c8439015e16e414680ed09e901261b48299026e32c4060801d010e124424e84cf009202bc042c28d0f9d01262e78009007a04e42a286270dd602ec024404596ee00748f1899b007a013c0428047008a0024042889f0fa200f4027804701360236134808b86560be4411850305a61402042c085007a013c78140859336013c01e8eef003a003425681371962227c01e81950532022c0c381af010a07f404681e101da031405f856f0212041404b86cf01c1022e00e800d095a07bc44f828d04da0c8404681390276022c26f404f803a013c04fc2870196369404f4081860a2f3409a404f809e07d40408009031602b45bb804e8103007401e804f03ea2f4c02c81210b52020405e921f017e148c185404f803a478c02740bd82f60a34175404f809e02f409b80f99d3e) (q (ReplayFast.packedGroup 6 0x3fa042c01d010a07d406587d081df128c16e40ed8a260be2064cab71dd10116092812b0242005c9948829008a095c0878423084a36bc17a8309084e10d421b859d06c60aac07793370246080422e8269093a1be446980c903c600b4383832b0fea05ac28582bf1e1501164149329024a14ac022810b03be26cc0f1802d01da08044f48307093a09a4195814b0fea48ec0b58c210aad01162a2853f10524ca4092812b0242005c64c933113760c1c33d82ab10e603bc09180e105c2011414b40c9819204ec15b89e881db03b40648a99066607c4125412b86262a646b581e103e207dc1b38d570641048e2478dc513d1047619081f101a9006600c80ca81f724dc182830d0d8e20cc46586f90152232419084f1045e03ea065c2870195031612e842080b70c0401980c500b50456137846a822714e474b410d80aa4262058c1fd2659016644c802c805300a402c80b101af2adc753405980b23a9c058c327250a1a2c75580691d450166014868b0ba62ebc7558ea91d4a111c49b402980b200a401e8e96814b0024016832901623a82014c029173e016602c8e9700524a5c02c8e97014a00a202cc1531d4e016414c80d70219026e04d8136821b0be4004802d002a0a9480540d7800200240168327054a035c942806920610166753818b04c604341348059001200b41949207022622848064113801200b406f90192016005451b410d84c60024016818b0002264475380590652481c04b903081af1a2c06f90230d1640542bb903480b309a402c868b1d55016606f8e97001200b439b813700b20ca4195832724da12744229263250a126424b869d0a56133c28682310e3e0bd41a582670532043480383d50326472406b83d708c210040d886450416216a086c059093a1264295823105ea099c14c83290656498c9038009005a2d0c0f181da82133dfc0178fe4820f113440f40818a9a020417b4105a392040e134815481f7139415780e081ef0c5474d802f1d0103a659287110d71038e3cc802681ab077423781de81a7005435980071d5e3b7c74b8ee90ada2c9c56c8ee2800f002400340c584d20f22060c223005102b603e82db0051028e10f88e71b7e235c0118c9f061e091c19082b50145026625c8015012300f4787406380c600f42f685eb1dbe17a42f68eeb055217b4770803d00c702640488063015a002485b832b0aae2ac204cc0910bd23c3406080990122018c25c8f0e81330aa431e85eb00c602440568099018210fc05490070066058c2144099815a024403185eb0f320cac09b82d924da44bc04c8b86815b024403180090bd617a42f0916722ee456c85c84b922f202b483a8799162644ca056cb0f22cd02462f080911e3e018c04880ad0352024403180091d9902b60048b5a8123018c00480ad00c6034c06285e90bc2024479840d3818a018c00485eb0bd2178406690cf0352464a067c2bb1321033600a8eca818b018c15480a9001200b400a85eb0bc20f12060c063017f0024056c0a90059018e05680bf00c617a42f680c1055243fa060c5ed0bd2178405480c11fe60ab47f640c18bd217842f680c10a56173c0628421084e03345bb802d002a2954154911a819b033488d8f8709b2004c5bd40cd819a04747c740cd89b22a944b640c58a5610ec9298eea818317a42f085ed08461094213843b08a619740ee80c1018a0efc5fe40c5a2363e1c26c80131409030621180170cf6015c15540bf8bda43e403180bf0bda17ac88190f90bc2295488640bf802600547c28bd30391018e03180bf0bda3b8205fc063017e03042f68edc818317b42f080c1018a14b477140c58bd217b477540c18bd217b489585e1055a446205fc063015b17ac2f68ede80c717ac0318f01063e02fc0318009217e12e48c285e122ea17a48c18f0323ae06ec0568b86817f018c78180bf0bc2002485c84b922f217a48bb832b161e208c83a88e50f3244ca05fc06300123b2403180bf0bd23c3205fc1b50972018c7818abb039a3c3c056c0631e0602662f587bd0f322c3c75940638bc200242f585e900c602648c691b5234e435c1fd81b506520c7c421852e8133018c2f58f190bd2178479783fb034200241d490e680c7026405f84a3018200540da80ad07f62bec031884703c6135a056c1b5002a17ac0628add094617ac2f485cf0c7a03348a08799088a081c0568272819b06e42f580cd0f323bc2066c4a30bd617844778207015a3a72062c4b91e39030600485eb1d96002401685e907f623ac26c882901d2034a05fc009013202fc0488ecc817f00242f585e9218a463c0da888b071902662f08f1f0bd6178478985e10bd23cc42f0809900123b3a04cc4d9002a1d1203cc431088219ec46484ee8087129c211401180f2004455a804280233b6c03c80110bde02fc5a380df1dc23a5c04c83411cf902fe03c80110bde2d1c06f8161017e2adc062812b13e203340608fe720ae00cc25540cd9fd6444412a905a818b01e400885ef168e03140608fe713e212ac01793391f01031606f911521f2443c888826f0e6e231499c8f8481832b7477440bf802201e42f78b47017e3b7401a80cd06e62d4c0178fec817f4ce473e40119dce3b7c03c8011156e277c4f880be802300440678329115a0cac4118ee301820414772810306b60962060c01f026e05848f185710189) (ReplayFast.packedGroup 6 0x37c78b4037926e0bd4363852b0006001c06f80371e2e00e678e82a31e3500de49b84e3006e045a01ac023126e0bd4363852b0006001c00480df21a2054c86682312191008e0118003007a002406f8035005a42d409b80b91052412c3088f74806b00e401a809f000600f406f81631d3a0cd475a40358006001c41480df00063c5c18f88dd1e2a037c7418f1d007a3c0401a837317e2023403740239066008a01acf011e3a3a0c23d8f18804700d401180a9007d00d60548035007f000c004802d01be04ca01cc0df1de100d603680a900ea07845f381fd000600d40fb803f09ca03c401c80e080eb000c004806d000e0ccc18c82331a2a0d7401a88cb09ca01d203ccf47156e3cca039c00303160e0400380ea80df3c4c55b8f1a80cf000c003800904661f4202fc003000e00240c581d48023000c0038011011e109c6868a4b07590176004818b0bbe0e7202cc305061a047201bc5c10d8e14ec050803680a7000c0df8305193e097c14c80b0806f083c0ff8cd0804b000c09b8801064e4a1405b8c3708760f3421083590166109c14e886705b9007e1fa831f239e052c4708327267a1d6c15087f906b219ac1e6864680370054194920703d210ac0cb816b0d320d12006c26902cd000e0068003004a007c01b80a91d2e014c2a4801b0a260cac76d83491d5d006e029852b000600343458eed126e054c00d40538846000c012801f1b5e10e402984cf001a109421d80df026e49b41eb8ede806f000c01b80b9013d006e17a801b1dd100de0018025003e003476e8137001a3abc012800d0c2239f201ac06d0cf60662012c00d00061a2c12d8085006a00b499480250846150429d802303ee07c40f18509008a0cac3fa816b04d200dc3e28937061a09f4131403799d22fc40688850806b000c01284230a761a2c006802303ee078c12d80850a12037c62e808f021a0cac25a80450fea05ac134822f10a1009601280028063236c46486cf0935008e00b932903ba008c02e802588621b1c46d88c8804701fc0f2806e803b005c03c81170a2a1082001c003001a3b8200cc46b044a09a468a8a42802312cc35d851b092d003665680ac801716b400540038006121c656804a801700945ea8aab042e05bc0f9860b03860acc1904003801a24e47768019029623f4001830506260bd4005801d113612742518ee91d5e14d4391873500e60a2c4cc86bd0d72174c38882f30949000e005801d00320054001893700221acc87682c71dd20aa487a8ab714aa43ba00cc0191dba24e43818ee91dda1e64757802305ea24da011c535003708c47724019800643ac005801d002202a400180c11efe0424205400b80323b740058edf001a24e4776801b0bae2a747758b0f1b4a3aba00dcee3001a0fec09b83a70946057477440198bba00dc006c0031db5002e0b080590806078c3598391084e1774001803702fa43c42a990f28007002c0b08019000605f402c40038006003476f40198006003400580190806078c76f86b300350066001800d0016058402c8ede8007002c0b0842708420e4421d80591dba00c4001801916ed000e63a8003004500c600585d716ee109c1c88edd02c20164211852b084210ec011925300623a5c1df8e7d005e10ac22b80c92245008e7c1842b220d006600c800a801b002c01a8edd00ce002c01a8edd00420034011840303c63ba402f80811dda0d1c772405f9dd2002c01a8edd080607bc0f981e30bba2ddc772808305520c841a38eeb02023bb201ac03500be0efc52a80ff156e3b8a02fc00b00322dda01ac2a91dd500c608d800a80370ca47728ee709523b8a005c01d0016006c0658251002202a474b86b3006200bc02280bd01762b7452a82a91dd23e1c55b80c280630074005801b01960be200dc251002202a474b83410035007601680a9003a0432005c251002202a400580350062017c205801a80bf094400880a9001600d474b81d901b2415a005c251002202a474b86b30016121482c400b95ba3ba400a8a550552002c8328ab720b9002e128801101523a5c00a8add00660cb40698eed00b6002c02f4035806a006c76e401980320212060c161015a00d476d801b890e05840568251002202a4060801b001e39f462886f9086a114c21182a90a560b7c1e180c511d2047c3f18ac31dd5031621a8423090620442b480450085006e060825100220584056801b018a0fac1548f8e818b058405680c4803705840568435003606742ec80c589623ba2060c25100221acc128801102c2030476f401f803e066c94584bd154e1504440822f142a0312042c0450109041e015810682030de408040199516006203ec07d0591042e019811081ff03bc77440f3802a014622887b51ac214ac21382b102960fd491d805080b33b7402c801da3d20074762405980b20efc0898e7c816f02dc53782a281db3d0c4e88f0c819701140ec4019995a006406580091dbd032e07f80f301da00242ed8ee907f604dc98b83a709463b94065808515fa3e1207fc0f301da00242ed8ee90bae443482e80ff0196447207fc5350c0103ce00485d71dc600640768009087a3b7a076c5dd00123b7200cc0ed0b9e2d1c065801881db00242ee85cf168e03b200cc1f5003203ca076c03101d9032e00e93370012177476e80090bae176c774868b1dbe3b842518ee307f6))) (q (ReplayFast.packedGroup 6 0xcc73f8ef3002a0f2c2578ef500763a640058ab71df605fc77b403b80220c9c99e813724da3bcc25d89cd06de080c11a8efd099e0a643ac85e30dd5007e00180091d8d005e0018009003e00b40178055002647a400b8003001200fc016401f803e00ce0088329240e000c25c8045002e00cc01d80c7093a194c2698427008500ee00184b904d206fc5a181e30fa100ce0088045024e04a43e880570085007e0088015000612e4017813700663ca4791803b095e200478f801f01560f9201dc01100063a141959263002a12e4009803b1d3e2ac46018f1f07ca006e00d8f20806700bc01980490026012c00a8003026e001418f88dd064e4a1425c839f15ba0144290889b1d4a3aac0278269093a041c313805b1d520a843ad85550d9a12243768b29186d016e01585ef156e2dbc1dc404b8092004c001801516a6014423884fd00ed012600a8003006601041e58137000a0cac56e84af162622c41b48801099e0a64024804b00b62adc98a8ea680b74c54750404b8006002403e8ea880670054017800315ba3a340198013095e2c4c0458e8680672b7474680031d160cac93180150972014473b8c0315623a3c743895b151100be054802f009600440198137002a018c359801301f200540018035065604dc25c8b5305b22b7444d88b10a420da424484cf0532094c03b804f00f21ecc1b8404f9d4e0014746404b805e00cc09b832b015200543598013006a2004022801501560044009804906923a7c7508ea705520d52024c00311de3afc16c8ab71d8100ce05f8002805f000c0048ec701523a64025802f0066012400186b3002600540d482a9058e0b440228eb08097000c35986d90025012600880151ff601240fd8f948093004417c8033008a41aa01fc00700773584228804f004d00862ac86ea8027000c01e80111e22004c41481371e02000c00480cd0026008474e809d0076000c004802d06563c04066801300423a7409b809d000e2b745a98003001200b4558804520d241fc16c803e8043000c0048f01019a094402480031d6a0d4c74e40139e023a0c01080131de2012602480031ad618a40f181fd065611ac93181048093000c004802d25de42a2009c01308ee3ad2010c04900423a0c00a86c10a4209bc78c821300dd012600180091d9500860018009019a001c12880211d3a02a478d8f171e3a0a8417d83590602133c03e8eb48043000c1958137000a0b647d9400b80ca0084024800b0012012c77e8ed7002a04dc01292ef0d8a3b02025c0111e4d002e025800b1dd5012e008804b1dd5012600180210092016c00480cd000e02a47788f1d1e2e1d6c19d933d250a017421d80b70c9a14d40fe86291d69017621284210a56109c99980ef05ea046478c405b80223c42024c01100420aa477989f510524bbc03d4021800600f4010804905523c02024c0111e05008600880611e1a3bac025802117a900fe022803f156e311201fc045002e4684842805b1d4d00ee0229068806f01140c6403180c2000a012cea910523a3a011c14f2659007602a8eca8023000c0048023002200b405480548023000c01e8011004a3bbc00e8011004a02a40018023002a026c75883531d310096001803d0656000c004801d01f602a405a893705ea1b1c2958007004606345588153004a2ebc01880371d223c3c00d8f3a806f000c01186c70a5624dc17a801d01f6002405480b5065606345588153004a2ebc018814b11fa04dc1b88c710e4601a439c873b1e0e347c79c880102ee0fe41fb875d0ebe06c40d98394806300240c6814b11fa0cac3fa8137000e0b9c7a28d2d1e163d0c6948e8d11520dc4391880107f20fdc3ae875f036206cc39f873d072900967828e871e56006c797401d803a236c0a9855d03d61b1c29d803110ba000c01e80070046037c0a5813711fa017401280991e1e20041fa862b0d0a1d42012c1530aba24dc17a86c70a561c9401280691e721d6c79a40259e861d6c79e401d800600f400880070012142c00e86c709ee2c94295832b17e212745588eff1df63bd454e831d1ded00760018009007a004428580070046121c18f832b23ae22e45588efd1dde3be477f8025082e3a642958423084a00dc6a2845501cd004600e801100761a444e886c70a922fc400180071e1e3a6c759810b09ee03b201dc003007a00740088003001200e40c680f7026d00e600180070656208c7878f0b008a01c4759401d9052000c01e8011004600740208e80803b0044001803d01723aca008c023002a0074008809b007202ac75f403980060cac3fa80410efe3a3201bc023084a2c4424a40118d8e152429d801d0046000c00a84af073e09440038009063e04dc8eb931717e212fc26783d70876108401b805f00ce28cc6868439037e170400885d301d100de0548b27026e00545a9809301fa00147e5401d803a1b1c2a4854104a2000c003802317e2005c267831f23ae0f5c21d8421086219ec28e887305261f4a00ec32b104600741378d4d0229007602280370006094400380390d8e045c00e803b0bc6150407281f100e6189c68a80488073000c7a18f45069a3afa01bc023002a000c25780ab1e5d00d60d48002805300f40014023806a008c3cc800301be00f401b80a900520cac07d833706a23ad201bc003126e0bd4363852b000e00dc05a80df0072) (q (ReplayFast.packedGroup 5 0x3c14759803700690066001803d0006002400680052092000c004802d0032036c00940198006002401680a300a90036001803d001a0062005c00b000600f40028eee803300140058eee801b000c23880050061002e00586b3002200a40068017800a3c0a006c00b2672002c0028029000624e40718015001a011c560400d8006002c00a80091272038c0168d6b001a007a005c003007a006400b800b002624e40028799126e0bd400d8023156e00ac80a8fc52026029c807402b802e000c00d89910532004c002932d04063c22011c0030012002c01680170036264414c82a5000a45cc1b7900a8037000c0048017164e002c016800513220a641528f048033004400b80030012002c016800500322c9c067916680330044002800b2012000c00b80dd22d5005e00880170026000c004800b005a24e40028029064e4a147858091015e00dc78382a91d661cdc786853504761c8a00bc011002e002c0028029026e3a6c7818045013a3aca00bc013001600140148017008e28dc00a8002802f004c029800300120c92005c01104a2002c00c8003000a002400b803d1e063b247408f0703d204dc19586c50fea3acc29b816a8033000c00a8017833e016449b4015801200f40c64005800a00440018009002a2d6c19580191d6e005c1a88e9e803300440018009002a3b34189804502323a1400d8f24802b005c01180190029007e001818b148634546b586f10c5100661898003001200b40c58d6b0d6607840f1823d0031005601180030012005c0168015003e00ac0358bdf057100ae0018017001200b400a802b0046007c09b809d0d8a39dc54e8bdf009900ae01180030012005c0168327267a04dc658832b002a24e401583531d563aa46bb853509463a9c08c82f505460252015c003001200b47498ec11d8600ac00186b315623af475c82030bca063c67240238006002400b802d064e4cf409b8cb10656005449c8013005e00cc011803b1d823b0c0088013000613640d084171d7a23bc32c806315023afa01dc0031ad618a40f181fd08d6040c9964023800624e400b8009005a005419581371962004c01780330652481c0118e92806715b47558c491d51008e00187c3192a09a414c8023168500be0018017001200b41948845002a24e46a8801f005e3b0c55b8ebb1d7e2b241ba402f8006005c004802d002a354400f8013065615b416380d6803f0ca49038009005a025c09b80a5013a3ae200bc0031272094400480a901c6004c0058055033e03540f1846b04d20dd2002c017003e04dc00a80331cfe00bc0028e98805f00440178013003e03cc779402f802200bc0018ef9003e) (ReplayFast.packedGroup 3 0x60024000802d001a03d400380a9004e0072000c00b0026000c006800106a600a425c80f5000a009c74d400b8022002c0018327250a04dc658832b001a00041a980290972001402084b105520da445885211562003c14c84cf1e1e09a412980390a6a35dc1b88723093a1d6439a80210049003e7d48fa7156e3e92000c003007a003c000800309720044005800d000a3c3c29a8301065604dc04387dd104632c412c808909210046001803d0022005a006c00300320014014800b001a00e400a84b11e1500360068ab70006006400280290012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40275 : (runProg 6 (evenMask 217) (s40275,get4 s40275 0) p40275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 53] [15] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 57] [63] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 60] [15] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 60] [63] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h3 h4 h9 h50 h51 h53 h57 h68 h69 h74 h75 h85 h101 h117 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s40275 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,Z7124,(R u1 Z4 1)⟩,⟨Z1165,Z4605,Z1165,Z1165⟩,⟨(R Z1844 u4 4),Z5560,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6512,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z333,Z3719,(R Z7456 u118 118),Z333⟩,⟨Z1338,Z4823,Z1338,Z1338⟩,⟨(R u112 Z2073 112),Z5760,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2872,(R (R Z6721 u4 4) u68 68),Z2872,Z2872⟩⟩,⟨⟨(R Z643 u9 9),Z3872,Z7596,(R Z643 u9 9)⟩,⟨Z1485,Z5146,Z1485,Z1485⟩,⟨Z2242,(R (R Z5973 u4 4) u68 68),Z2242,Z2242⟩,⟨Z3086,(R (R Z6839 u4 4) u68 68),Z3086,Z3086⟩⟩,⟨⟨(R Z930 u81 81),Z4299,Z7765,(R Z930 u81 81)⟩,⟨(R u96 Z1647 96),Z5332,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2406 48),Z6144,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3262,Z6961,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,Z7143,(R u65 Z71 65)⟩,⟨Z1192,Z4645,Z1192,Z1192⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5610,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2675,Z6556,Z2675,Z2675⟩⟩,⟨⟨Z389,Z3771,Z7498,Z389⟩,⟨Z1375,Z4903,Z1375,Z1375⟩,⟨Z2141,Z5784,Z2141,Z2141⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6742 u4 4) u68 68),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z3993,(R Z7624 u118 118),(R u74 Z702 74)⟩,⟨(R u32 Z1522 32),Z5203,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z6010 u4 4) u68 68) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R (R Z6864 u4 4) u68 68) u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z980,Z4355,Z7795,Z980⟩,⟨Z1723,Z5368,Z1723,Z1723⟩,⟨(R u48 Z2457 48),Z6308,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3323,Z6992,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z263,Z3619,Z7171,Z263⟩,⟨(R u96 Z1235 96),Z4707,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1994,Z5685,Z1994,Z1994⟩,⟨Z2796,(R Z6636 u118 118),Z2796,Z2796⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z3824,Z7529,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u75 Z1402 75),Z5060,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2176,Z5834,Z2176,Z2176⟩,⟨Z2999,(R (R Z6791 u4 4) u68 68),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z767 75),Z4101,Z7703,(R u75 Z767 75)⟩,⟨(R u96 Z1560 96),Z5253,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u101 Z2332 101),Z6048,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3175,(R (R Z6880 u4 4) u68 68),Z3175,Z3175⟩⟩,⟨⟨Z1017,Z4407,Z1017,Z1017⟩,⟨(R Z1759 u97 97),Z5405,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2481 112),Z6364,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3394,Z7068,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3656,Z7419,(R Z298 u69 69)⟩,⟨(R (R Z1302 u81 81) u121 121),Z4771,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2035 48),Z5726,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2834 u117 117),(R Z6686 u118 118),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z3855,Z7555,(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1440 96),Z5104,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,Z5863,Z2217,Z2217⟩,⟨Z3045,(R (R Z6811 u4 4) u68 68),Z3045,Z3045⟩⟩,⟨⟨Z883,Z4215,Z7738,Z883⟩,⟨(R u96 Z1603 96),Z5280,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),Z6100,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3225,Z6935,Z3225,Z3225⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4503,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1801,Z5505,Z1801,Z1801⟩,⟨(R u113 Z2602 113),Z6426,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,Z7093,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z3514,Z7130,(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R Z1171 u21 21),Z4615,(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨Z1850,Z5565,Z1850,Z1850⟩,⟨Z2660,Z6524,Z2660,Z2660⟩⟩,⟨⟨Z346,Z3741,Z7468,Z346⟩,⟨Z1342,Z4848,Z1342,Z1342⟩,⟨Z2084,Z5766,Z2084,Z2084⟩,⟨(R Z2888 u118 118),(R (R (R Z6726 u4 4) u68 68) u118 118),(R Z2888 u118 118),(R Z2888 u118 118)⟩⟩,⟨⟨Z654,Z3878,Z7602,Z654⟩,⟨(R u85 Z1500 85),Z5160,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2249 48),(R (R Z5980 u4 4) u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3094,(R (R Z6844 u4 4) u68 68),Z3094,Z3094⟩⟩,⟨⟨(R Z934 u81 81),Z4311,(R Z7777 u118 118),(R Z934 u81 81)⟩,⟨(R u96 Z1651 96),Z5337,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2410 48),(R Z6150 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6966 u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3572,Z7154,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1203 32),Z4673,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1941,Z5649,Z1941,Z1941⟩,⟨Z2679,Z6566,Z2679,Z2679⟩⟩,⟨⟨(R Z405 u68 68),Z3794,Z7513,(R Z405 u68 68)⟩,⟨(R Z1383 u11 11),Z4926,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2157,Z5788,Z2157,Z2157⟩,⟨Z2986,(R (R Z6746 u4 4) u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u74 Z715 74),Z4019,Z7629,(R u74 Z715 74)⟩,⟨(R u32 Z1532 32),Z5224,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R (R Z6017 u4 4) u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3147,(R (R Z6868 u4 4) u68 68),Z3147,Z3147⟩⟩,⟨⟨(R Z985 u81 81),Z4367,Z7821,(R Z985 u81 81)⟩,⟨(R Z1735 u50 50),Z5374,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u48 Z2466 48),Z6328,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3327,Z6999,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z285,Z3637,Z7401,Z285⟩,⟨(R u96 Z1242 96),Z4715,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u101 Z2006 101),Z5696,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6652,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z543 75),Z3828,(R Z7534 u118 118),(R u75 Z543 75)⟩,⟨Z1408,Z5065,Z1408,Z1408⟩,⟨(R u74 Z2180 74),Z5844,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3018,(R (R Z6796 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨Z777,Z4157,Z7715,Z777⟩,⟨(R u32 Z1575 32),Z5259,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u101 Z2339 101),Z6058,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3184,Z6887,Z3184,Z3184⟩⟩,⟨⟨Z1030,Z4417,Z1030,Z1030⟩,⟨(R Z1763 u97 97),Z5412,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2485 112),(R Z6384 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3432,Z7075,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z304,Z3680,Z7435,Z304⟩,⟨Z1307,Z4776,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z5738,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2839 u117 117),Z6698,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R (R Z590 u4 4) u11 11),Z3860,Z7565,(R (R Z590 u4 4) u11 11)⟩,⟨(R u96 Z1450 96),Z5122,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2224 75),Z5869,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3049 u121 121),(R (R Z6815 u4 4) u68 68),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R Z907 u50 50),Z4229,(R Z7749 u118 118),(R Z907 u50 50)⟩,⟨(R u96 Z1607 96),Z5288,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),Z6117,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3233,Z6940,Z3233,Z3233⟩⟩,⟨⟨Z1114,Z4533,Z1114,Z1114⟩,⟨Z1811,Z5522,Z1811,Z1811⟩,⟨(R u113 Z2612 113),Z6436,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,Z7098,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3536,Z7134,(R u1 Z41 1)⟩,⟨(R u85 Z1178 85),Z4625,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z1865,Z5576,Z1865,Z1865⟩,⟨Z2666,Z6535,Z2666,Z2666⟩⟩,⟨⟨(R Z350 u69 69),Z3760,Z7472,(R Z350 u69 69)⟩,⟨(R u74 Z1350 74),Z4865,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5774,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2946,(R (R Z6730 u4 4) u68 68),Z2946,Z2946⟩⟩,⟨⟨(R Z668 u69 69),Z3882,Z7615,(R Z668 u69 69)⟩,⟨(R u85 Z1507 85),Z5178,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2259 48),(R (R Z5992 u4 4) u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3103,(R (R Z6849 u4 4) u68 68),Z3103,Z3103⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4333,Z7781,(R (R Z959 u3 3) u51 51)⟩,⟨(R u96 Z1655 96),Z5353,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2430 112),Z6158,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6970,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3579,(R Z7158 u118 118),(R u1 Z199 1)⟩,⟨(R u32 Z1212 32),Z4691,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u101 Z1954 101),Z5668,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2750,(R Z6582 u118 118),Z2750,Z2750⟩⟩,⟨⟨(R u74 Z499 74),Z3813,Z7519,(R u74 Z499 74)⟩,⟨Z1390,Z5007,Z1390,Z1390⟩,⟨Z2164,Z5814,Z2164,Z2164⟩,⟨Z2990,(R (R Z6782 u4 4) u68 68),Z2990,Z2990⟩⟩,⟨⟨Z738,Z4029,Z7690,Z738⟩,⟨(R u96 Z1546 96),Z5230,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,(R (R Z6022 u4 4) u68 68),Z2308,Z2308⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z6872 u4 4) u68 68),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z990,Z4387,Z7828,Z990⟩,⟨Z1750,Z5381,Z1750,Z1750⟩,⟨(R u112 Z2473 112),Z6340,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3335,Z7006,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z289,Z3644,Z7408,Z289⟩,⟨Z1254,Z4731,Z1254,Z1254⟩,⟨(R u101 Z2016 101),Z5706,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2819,Z6668,Z2819,Z2819⟩⟩,⟨⟨(R u75 Z547 75),Z3832,Z7538,(R u75 Z547 75)⟩,⟨(R u32 Z1419 32),Z5069,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2191,Z5851,Z2191,Z2191⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R (R Z6801 u4 4) u68 68) u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4173,(R Z7724 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1579 32),Z5263,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2349 48),Z6080,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3206 u118 118),Z6892,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z1039 u68 68),Z4449,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1787 u3 3),Z5416,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z6398,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨Z3437,Z7082,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z314,Z3699,Z7444,Z314⟩,⟨Z1322,Z4781,Z1322,Z1322⟩,⟨(R u48 Z2050 48),Z5743,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2844,Z6708,Z2844,Z2844⟩⟩,⟨⟨(R u75 Z601 75),Z3864,(R Z7583 u118 118),(R u75 Z601 75)⟩,⟨(R u96 Z1457 96),Z5137,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2228 75),Z5883,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3055,(R (R Z6830 u4 4) u68 68),Z3055,Z3055⟩⟩,⟨⟨Z922,Z4239,Z7753,Z922⟩,⟨(R u32 Z1631 32),Z5298,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2388 112),Z6125,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3248,Z6946,Z3248,Z3248⟩⟩,⟨⟨(R u85 Z1124 85),Z4553,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1815 u97 97),Z5534,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2616 113),Z6444,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3493,Z7104,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3542,Z7139,(R u65 Z67 65)⟩,⟨(R u85 Z1187 85),Z4635,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z1869 u68 68),Z5585,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2671,Z6544,Z2671,Z2671⟩⟩,⟨⟨Z377,Z3764,Z7492,Z377⟩,⟨Z1360,Z4882,Z1360,Z1360⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5778,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2965,(R (R Z6737 u4 4) u68 68),Z2965,Z2965⟩⟩,⟨⟨Z679,Z3886,Z7620,Z679⟩,⟨Z1515,Z5186,Z1515,Z1515⟩,⟨(R u112 Z2273 112),(R (R Z6004 u4 4) u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3109,(R (R Z6853 u4 4) u68 68),Z3109,Z3109⟩⟩,⟨⟨Z968,Z4341,(R Z7789 u118 118),Z968⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5360,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2434 112),Z6164,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3319,(R Z6987 u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z250,Z3615,(R Z7165 u118 118),Z250⟩,⟨(R u32 Z1219 32),Z4699,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1976 u118 118),Z5680,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6596,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z503 74),Z3820,Z7525,(R u74 Z503 74)⟩,⟨(R u75 Z1398 75),Z5053,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u74 Z2169 74),Z5825,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z2995 u121 121),(R (R Z6787 u4 4) u68 68),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u75 Z761 75),Z4045,Z7699,(R u75 Z761 75)⟩,⟨(R u96 Z1556 96),Z5234,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2318,(R (R Z6027 u4 4) u68 68),Z2318,Z2318⟩,⟨Z3164,(R (R (R Z6876 u4 4) u68 68) u118 118),Z3164,Z3164⟩⟩,⟨⟨(R Z1010 u4 4),Z4399,(R Z7835 u118 118),(R Z1010 u4 4)⟩,⟨Z1754,Z5394,Z1754,Z1754⟩,⟨(R u112 Z2477 112),Z6351,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3375,Z7019,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3651,Z7414,(R Z294 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4763,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2021,Z5713,Z2021,Z2021⟩,⟨Z2830,(R Z6678 u118 118),Z2830,Z2830⟩⟩,⟨⟨(R u75 Z557 75),Z3848,Z7551,(R u75 Z557 75)⟩,⟨(R u32 Z1426 32),Z5083,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,Z5857,Z2203,Z2203⟩,⟨Z3035,(R (R Z6805 u4 4) u68 68),Z3035,Z3035⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4187,Z7734,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1599 96),Z5267,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6088,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3211,Z6899,Z3211,Z3211⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4483,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1796,Z5480,Z1796,Z1796⟩,⟨(R u113 Z2556 113),Z6412,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3446,Z7088,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3706,Z7449,(R Z323 u3 3)⟩,⟨(R Z1333 u10 10),Z4803,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2065 112),Z5747,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2853,(R (R Z6716 u4 4) u68 68),Z2853,Z2853⟩⟩,⟨⟨Z622,Z3868,Z7590,Z622⟩,⟨Z1473,Z5142,Z1473,Z1473⟩,⟨Z2232,(R (R Z5956 u4 4) u68 68),Z2232,Z2232⟩,⟨Z3078,(R (R Z6835 u4 4) u68 68),Z3078,Z3078⟩⟩,⟨⟨Z926,Z4255,Z7758,Z926⟩,⟨(R u96 Z1643 96),Z5306,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),Z6132,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3258,Z6955,Z3258,Z3258⟩⟩,⟨⟨Z1138,Z4577,Z1138,Z1138⟩,⟨Z1820,Z5543,Z1820,Z1820⟩,⟨Z2645,Z6498,Z2645,Z2645⟩,⟨Z3500,Z7119,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3508,Z7125,(R u1 Z7 1)⟩,⟨Z1167,Z4607,Z1167,Z1167⟩,⟨Z1845,Z5562,Z1845,Z1845⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6514 u118 118),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z336,Z3721,Z7457,Z336⟩,⟨(R u74 Z1339 74),Z4825,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2074 112),Z5762,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2873,(R (R Z6722 u4 4) u68 68),Z2873,Z2873⟩⟩,⟨⟨(R Z644 u9 9),Z3874,Z7598,(R Z644 u9 9)⟩,⟨(R Z1487 u21 21),Z5147,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2243 48),(R (R Z5974 u4 4) u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3087,(R (R Z6841 u4 4) u68 68),Z3087,Z3087⟩⟩,⟨⟨(R Z931 u81 81),Z4301,Z7766,(R Z931 u81 81)⟩,⟨(R u96 Z1648 96),Z5334,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),Z6146,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3264,Z6962,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3561,Z7144,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1193,Z4647,Z1193,Z1193⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5624,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2676,Z6560,Z2676,Z2676⟩⟩,⟨⟨(R Z400 u68 68),Z3773,Z7499,(R Z400 u68 68)⟩,⟨Z1378,Z4904,Z1378,Z1378⟩,⟨Z2144,Z5785,Z2144,Z2144⟩,⟨Z2983,(R (R (R Z6743 u4 4) u68 68) u118 118),Z2983,Z2983⟩⟩,⟨⟨(R u74 Z703 74),Z3995,(R Z7625 u118 118),(R u74 Z703 74)⟩,⟨(R u32 Z1523 32),Z5205,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z6012 u4 4) u68 68) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6865 u4 4) u68 68),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z981,Z4359,(R Z7818 u118 118),Z981⟩,⟨Z1725,Z5369,Z1725,Z1725⟩,⟨(R u48 Z2458 48),Z6310,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3324,Z6994,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z267,Z3620,Z7172,Z267⟩,⟨(R u96 Z1236 96),Z4709,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1996,Z5692,Z1996,Z1996⟩,⟨Z2797,Z6640,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3825,Z7530,(R u74 (R Z508 u73 73) 74)⟩,⟨(R u75 Z1403 75),Z5061,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u74 Z2177 74),Z5835,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3005,(R (R Z6792 u4 4) u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u75 Z768 75),Z4123,Z7704,(R u75 Z768 75)⟩,⟨(R u96 Z1561 96),Z5255,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u101 Z2335 101),Z6049,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3176,(R (R Z6881 u4 4) u68 68),Z3176,Z3176⟩⟩,⟨⟨Z1019,Z4411,Z1019,Z1019⟩,⟨(R Z1760 u97 97),Z5407,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2482 112),Z6368,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3395,Z7069,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z299,Z3658,Z7420,Z299⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z4772,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2038 48),Z5727,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2835 u117 117),(R Z6688 u118 118),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z3857,Z7556,(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1444 96),Z5109,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,Z5864,Z2218,Z2218⟩,⟨(R Z3046 u121 121),(R (R Z6812 u4 4) u68 68),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z897,Z4221,Z7739,Z897⟩,⟨(R u96 Z1604 96),Z5284,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),Z6110,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3226,Z6936,Z3226,Z3226⟩⟩,⟨⟨Z1095,Z4507,Z1095,Z1095⟩,⟨Z1808,Z5506,Z1808,Z1808⟩,⟨(R u113 Z2603 113),Z6428,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3460,Z7094,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3515,Z7131,(R u65 Z19 65)⟩,⟨(R Z1172 u21 21),Z4617,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z1852,Z5571,Z1852,Z1852⟩,⟨Z2661,Z6528,Z2661,Z2661⟩⟩,⟨⟨(R Z347 u69 69),Z3756,(R Z7469 u118 118),(R Z347 u69 69)⟩,⟨(R u74 Z1343 74),Z4854,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2105 u9 9),Z5767,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨(R Z2890 u118 118),(R (R Z6727 u4 4) u68 68),(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z660,Z3879,Z7604,Z660⟩,⟨(R u85 Z1501 85),Z5164,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2253 48),(R (R Z5986 u4 4) u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3099,(R (R Z6845 u4 4) u68 68),Z3099,Z3099⟩⟩,⟨⟨Z936,Z4315,Z7778,Z936⟩,⟨(R u96 Z1652 96),Z5338,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2411 48),(R Z6152 u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6967,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3574,Z7155,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1206 32),Z4675,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1943,Z5653,Z1943,Z1943⟩,⟨Z2680,Z6568,Z2680,Z2680⟩⟩,⟨⟨(R u74 Z496 74),Z3799,Z7515,(R u74 Z496 74)⟩,⟨(R Z1385 u11 11),Z4932,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R Z2158 u10 10),Z5801,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2987,(R (R Z6747 u4 4) u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u74 Z716 74),Z4023,Z7630,(R u74 Z716 74)⟩,⟨(R u32 Z1533 32),Z5225,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R (R Z6018 u4 4) u68 68),Z2295,Z2295⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R (R Z6869 u4 4) u68 68) u118 118),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R Z986 u81 81),Z4375,(R Z7825 u118 118),(R Z986 u81 81)⟩,⟨(R Z1736 u50 50),Z5376,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u48 Z2467 48),(R Z6332 u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3328,Z7000,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z286,Z3639,Z7402,Z286⟩,⟨(R u96 Z1244 96),Z4717,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u101 Z2007 101),Z5700,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6656 u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z544 75),Z3829,Z7535,(R u75 Z544 75)⟩,⟨Z1413,Z5066,Z1413,Z1413⟩,⟨(R u74 Z2182 74),Z5847,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6797 u4 4) u68 68),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4159,(R Z7718 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),Z5260,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,Z6060,Z2340,Z2340⟩,⟨Z3190,Z6888,Z3190,Z3190⟩⟩,⟨⟨(R Z1036 u68 68),Z4419,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1765,Z5413,Z1765,Z1765⟩,⟨(R u112 Z2487 112),Z6388,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3433,Z7076,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z308,Z3683,Z7437,Z308⟩,⟨Z1309,Z4778,Z1309,Z1309⟩,⟨(R u48 Z2045 48),Z5740,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2840,Z6700,Z2840,Z2840⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z3861,Z7578,(R (R Z591 u4 4) u10 10)⟩,⟨(R u96 Z1451 96),Z5127,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2225 75),Z5870,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3051 u121 121),(R (R Z6816 u4 4) u68 68),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z908 u50 50),Z4231,Z7750,(R Z908 u50 50)⟩,⟨(R u96 Z1608 96),Z5289,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),Z6118,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3234,Z6943,Z3234,Z3234⟩⟩,⟨⟨(R Z1116 u21 21),Z4535,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1812 u97 97),Z5524,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2613 113),Z6438,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,Z7100,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3538,Z7135,(R u1 Z42 1)⟩,⟨Z1180,Z4627,Z1180,Z1180⟩,⟨(R Z1866 u68 68),Z5581,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2668,Z6536,Z2668,Z2668⟩⟩,⟨⟨(R Z352 u69 69),Z3761,(R Z7481 u118 118),(R Z352 u69 69)⟩,⟨(R u74 Z1352 74),Z4875,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2110,Z5775,Z2110,Z2110⟩,⟨Z2958,(R (R Z6733 u4 4) u68 68),Z2958,Z2958⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3883,Z7616,(R (R Z669 u69 69) u73 73)⟩,⟨(R u85 Z1509 85),Z5183,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2260 48),(R (R Z5994 u4 4) u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3104,(R (R Z6850 u4 4) u68 68),Z3104,Z3104⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4335,Z7785,(R (R Z960 u3 3) u51 51)⟩,⟨(R u96 Z1656 96),Z5355,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2431 112),Z6160,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6983,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3591,Z7161,(R u1 Z205 1)⟩,⟨(R u32 Z1215 32),Z4693,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z1955 101),Z5669,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2754,(R Z6584 u118 118),Z2754,Z2754⟩⟩,⟨⟨(R u74 Z500 74),Z3816,Z7521,(R u74 Z500 74)⟩,⟨(R u75 Z1394 75),Z5012,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2165,Z5815,Z2165,Z2165⟩,⟨Z2992,(R (R Z6783 u4 4) u68 68),Z2992,Z2992⟩⟩,⟨⟨Z739,Z4033,Z7691,Z739⟩,⟨(R u96 Z1547 96),Z5231,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,(R (R Z6024 u4 4) u68 68),Z2311,Z2311⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z6873 u4 4) u68 68),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z991,Z4389,Z7829,Z991⟩,⟨Z1751,Z5389,Z1751,Z1751⟩,⟨(R u112 Z2474 112),Z6344,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3337,Z7007,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z291,Z3645,Z7409,Z291⟩,⟨Z1255,Z4751,Z1255,Z1255⟩,⟨(R u101 Z2017 101),Z5707,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2821,Z6670,Z2821,Z2821⟩⟩,⟨⟨(R u75 Z548 75),Z3842,Z7546,(R u75 Z548 75)⟩,⟨(R u32 Z1420 32),Z5070,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2192,Z5854,Z2192,Z2192⟩,⟨Z3031,(R (R Z6802 u4 4) u68 68),Z3031,Z3031⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4175,Z7727,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1580 32),Z5264,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z6082 u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3207,Z6894,Z3207,Z3207⟩⟩,⟨⟨(R Z1040 u68 68),Z4459,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5417,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2550 113),Z6400,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3439,Z7084,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z315,Z3701,Z7446,Z315⟩,⟨(R Z1328 u10 10),Z4782,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2058 112),Z5744,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2846,Z6710,Z2846,Z2846⟩⟩,⟨⟨(R u74 Z607 74),Z3865,Z7584,(R u74 Z607 74)⟩,⟨(R u96 Z1458 96),Z5138,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2229,(R Z5934 u118 118),Z2229,Z2229⟩,⟨Z3056,(R (R Z6832 u4 4) u68 68),Z3056,Z3056⟩⟩,⟨⟨Z923,Z4243,Z7755,Z923⟩,⟨(R u32 Z1633 32),Z5303,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2389 112),Z6126,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3249,Z6949,Z3249,Z3249⟩⟩,⟨⟨(R u85 Z1126 85),Z4559,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z1817 u97 97),Z5537,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2617 113),Z6446,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3495,Z7105,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3553,(R Z7140 u118 118),(R u65 Z68 65)⟩,⟨(R u85 Z1188 85),Z4639,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z1870 u68 68),Z5586,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2672,Z6546,Z2672,Z2672⟩⟩,⟨⟨(R Z378 u4 4),Z3765,Z7494,(R Z378 u4 4)⟩,⟨Z1362,Z4889,Z1362,Z1362⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5779,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R Z6738 u4 4) u68 68),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z3981,Z7621,(R Z694 u10 10)⟩,⟨Z1519,Z5189,Z1519,Z1519⟩,⟨(R u112 Z2274 112),(R (R Z6006 u4 4) u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3115,(R (R Z6854 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨Z969,Z4349,(R Z7790 u118 118),Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5362,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2435 112),Z6166,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3320,Z6988,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z255,Z3616,(R Z7166 u118 118),Z255⟩,⟨(R u32 Z1221 32),Z4701,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1977,Z5681,Z1977,Z1977⟩,⟨(R (R Z2759 u50 50) u53 53),Z6598,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z504 74),Z3821,(R Z7526 u118 118),(R u74 Z504 74)⟩,⟨Z1399,Z5057,Z1399,Z1399⟩,⟨Z2170,Z5826,Z2170,Z2170⟩,⟨(R Z2996 u121 121),(R (R (R Z6788 u4 4) u68 68) u118 118),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u75 Z762 75),Z4047,(R Z7700 u118 118),(R u75 Z762 75)⟩,⟨(R u96 Z1557 96),Z5236,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u101 Z2326 101),(R (R Z6028 u4 4) u68 68),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3165,(R (R (R Z6877 u4 4) u68 68) u118 118),Z3165,Z3165⟩⟩,⟨⟨Z1011,Z4401,Z7840,Z1011⟩,⟨Z1755,Z5395,Z1755,Z1755⟩,⟨(R u112 Z2478 112),Z6352,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3385,Z7025,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3652,Z7416,(R Z295 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4764,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2022,Z5714,Z2022,Z2022⟩,⟨Z2831,(R Z6680 u118 118),Z2831,Z2831⟩⟩,⟨⟨(R u75 Z558 75),Z3849,(R Z7552 u118 118),(R u75 Z558 75)⟩,⟨(R u32 Z1430 32),Z5092,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2210,Z5859,Z2210,Z2210⟩,⟨Z3042,(R (R Z6807 u4 4) u68 68),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4193,Z7735,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1600 96),Z5269,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6092,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3222,Z6900,Z3222,Z3222⟩⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4491,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1797,Z5482,Z1797,Z1797⟩,⟨(R u113 Z2557 113),Z6414,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3447,Z7089,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3708,Z7451,(R Z326 u3 3)⟩,⟨Z1335,Z4816,Z1335,Z1335⟩,⟨(R u112 Z2067 112),Z5751,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2864,(R (R Z6717 u4 4) u68 68),Z2864,Z2864⟩⟩,⟨⟨Z628,Z3869,(R Z7592 u118 118),Z628⟩,⟨Z1476,Z5143,Z1476,Z1476⟩,⟨(R u75 Z2233 75),(R (R Z5958 u4 4) u68 68),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3080,(R (R Z6836 u4 4) u68 68),Z3080,Z3080⟩⟩,⟨⟨Z927,Z4259,(R Z7759 u118 118),Z927⟩,⟨(R u96 Z1644 96),Z5309,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),Z6134,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3259,Z6957,Z3259,Z3259⟩⟩,⟨⟨(R Z1147 u118 118),Z4579,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1821,Z5547,Z1821,Z1821⟩,⟨Z2646,Z6500,Z2646,Z2646⟩,⟨Z3501,Z7121,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3510,Z7127,(R u1 Z13 1)⟩,⟨(R Z1169 u21 21),Z4609,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1846,Z5563,Z1846,Z1846⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6516 u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z343,Z3724,Z7458,Z343⟩,⟨Z1340,Z4839,Z1340,Z1340⟩,⟨(R u112 Z2076 112),Z5764,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2885,(R (R Z6724 u4 4) u68 68),Z2885,Z2885⟩⟩,⟨⟨Z647,Z3875,Z7599,Z647⟩,⟨(R u85 Z1497 85),Z5152,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u48 Z2247 48),(R (R Z5976 u4 4) u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3092,(R (R Z6842 u4 4) u68 68),Z3092,Z3092⟩⟩,⟨⟨(R Z932 u81 81),Z4303,Z7767,(R Z932 u81 81)⟩,⟨(R u96 Z1649 96),Z5335,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),Z6148,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6964,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,Z7152,(R u65 Z126 65)⟩,⟨Z1199,Z4657,Z1199,Z1199⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z5630,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2677,Z6562,Z2677,Z2677⟩⟩,⟨⟨Z403,Z3774,Z7500,Z403⟩,⟨(R Z1381 u11 11),Z4910,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2150,Z5786,Z2150,Z2150⟩,⟨Z2984,(R (R Z6744 u4 4) u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z704 74),Z4013,(R Z7626 u118 118),(R u74 Z704 74)⟩,⟨(R u32 Z1530 32),Z5211,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),(R (R Z6014 u4 4) u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6866 u4 4) u68 68),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z983 u81 81),Z4361,Z7819,(R Z983 u81 81)⟩,⟨Z1730,Z5370,Z1730,Z1730⟩,⟨(R u48 Z2461 48),Z6314,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3325,Z6995,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z270,Z3632,Z7398,Z270⟩,⟨(R u96 Z1238 96),Z4711,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z1998 u37 37),Z5694,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2807,Z6644,Z2807,Z2807⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z3826,Z7532,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u75 Z1405 75),Z5062,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u74 Z2178 74),Z5836,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3006,(R (R Z6793 u4 4) u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z769 75),Z4135,Z7712,(R u75 Z769 75)⟩,⟨(R u32 Z1573 32),Z5257,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u101 Z2336 101),Z6050,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3181,(R (R Z6882 u4 4) u68 68),Z3181,Z3181⟩⟩,⟨⟨Z1024,Z4413,Z1024,Z1024⟩,⟨(R Z1761 u97 97),Z5408,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2483 112),Z6376,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3397,Z7072,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z300,Z3660,Z7421,Z300⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z4773,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2039 48),Z5729,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2836 u117 117),Z6692,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z3858,Z7562,(R u75 (R Z564 u73 73) 75)⟩,⟨(R u96 Z1445 96),Z5110,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2219 75),Z5865,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3047 u121 121),(R (R (R Z6813 u4 4) u68 68) u118 118),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z905 u50 50),Z4223,Z7740,(R Z905 u50 50)⟩,⟨(R u96 Z1605 96),Z5286,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),Z6112,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3228,Z6937,Z3228,Z3228⟩⟩,⟨⟨Z1108,Z4511,Z1108,Z1108⟩,⟨Z1809,Z5508,Z1809,Z1809⟩,⟨(R u113 Z2604 113),(R Z6430 u118 118),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3462,Z7096,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3527,(R Z7132 u118 118),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R u85 Z1175 85),Z4619,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1856,Z5573,Z1856,Z1856⟩,⟨Z2663,Z6532,Z2663,Z2663⟩⟩,⟨⟨(R Z348 u69 69),Z3758,Z7470,(R Z348 u69 69)⟩,⟨(R u74 Z1347 74),Z4860,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5771,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2891,(R (R Z6728 u4 4) u68 68),Z2891,Z2891⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3880,Z7612,(R (R Z665 u69 69) u73 73)⟩,⟨(R u85 Z1503 85),Z5167,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2254 48),(R (R Z5988 u4 4) u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3100,(R (R Z6846 u4 4) u68 68),Z3100,Z3100⟩⟩,⟨⟨Z941,Z4329,Z7779,Z941⟩,⟨(R u96 Z1653 96),Z5339,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),Z6154,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6968,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,Z7156,(R u65 Z130 65)⟩,⟨(R u32 Z1209 32),Z4679,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1946 u37 37),Z5658,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2748,Z6576,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z497 74),Z3810,Z7516,(R u74 Z497 74)⟩,⟨Z1388,Z4971,Z1388,Z1388⟩,⟨(R Z2159 u10 10),Z5806,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2988,(R (R Z6779 u4 4) u68 68),Z2988,Z2988⟩⟩,⟨⟨Z721,Z4025,Z7631,Z721⟩,⟨(R u32 Z1534 32),Z5227,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,(R (R Z6019 u4 4) u68 68),Z2302,Z2302⟩,⟨(R (R Z3153 u117 117) u121 121),(R (R Z6870 u4 4) u68 68),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R Z988 u81 81),Z4379,(R Z7826 u118 118),(R Z988 u81 81)⟩,⟨(R Z1737 u50 50),Z5377,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u48 Z2471 48),Z6336,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3331,Z7002,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z287,Z3641,Z7405,Z287⟩,⟨(R u96 Z1245 96),Z4719,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u101 Z2014 101),Z5702,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6660,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u75 Z545 75),Z3830,Z7536,(R u75 Z545 75)⟩,⟨(R u32 Z1414 32),Z5067,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2183,Z5848,Z2183,Z2183⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6799 u4 4) u68 68),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4167,Z7719,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1577 32),Z5261,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u101 Z2341 101),Z6066,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3191,Z6890,Z3191,Z3191⟩⟩,⟨⟨Z1037,Z4433,Z1037,Z1037⟩,⟨Z1770,Z5414,Z1770,Z1770⟩,⟨(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z6392,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57)⟩,⟨Z3434,Z7079,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z309,Z3684,Z7438,Z309⟩,⟨Z1312,Z4779,Z1312,Z1312⟩,⟨(R u48 Z2047 48),Z5741,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2841,Z6702,Z2841,Z2841⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z3862,Z7579,(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1452 96),Z5132,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,Z5871,Z2226,Z2226⟩,⟨Z3052,(R (R Z6817 u4 4) u68 68),Z3052,Z3052⟩⟩,⟨⟨Z920,Z4233,Z7751,Z920⟩,⟨(R u32 Z1628 32),Z5291,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),Z6119,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3235,Z6944,Z3235,Z3235⟩⟩,⟨⟨(R Z1117 u21 21),Z4539,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R Z1813 u97 97),Z5526,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2614 113),Z6440,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3489,Z7101,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3539,Z7136,(R u1 Z45 1)⟩,⟨(R u85 Z1185 85),Z4629,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1867 u68 68),Z5583,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2669,Z6541,Z2669,Z2669⟩⟩,⟨⟨Z356,Z3762,Z7484,Z356⟩,⟨(R u74 Z1353 74),Z4877,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5776,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2959,(R (R Z6734 u4 4) u68 68),Z2959,Z2959⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3884,Z7617,(R (R Z670 u69 69) u73 73)⟩,⟨(R u85 Z1510 85),Z5184,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2261 48),(R (R Z5996 u4 4) u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3105,(R (R (R Z6851 u4 4) u68 68) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4337,Z7786,(R (R Z962 u3 3) u51 51)⟩,⟨(R u96 Z1657 96),Z5357,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2432 112),Z6161,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3317,Z6985,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z247,Z3613,Z7162,Z247⟩,⟨(R u32 Z1216 32),Z4695,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u101 Z1957 101),Z5671,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6588,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z501 74),Z3817,Z7522,(R u74 Z501 74)⟩,⟨(R u75 Z1396 75),Z5020,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u74 Z2166 74),Z5816,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R Z2993 u121 121),(R (R Z6784 u4 4) u68 68),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z747 u11 11),Z4035,(R Z7692 u118 118),(R Z747 u11 11)⟩,⟨(R u96 Z1548 96),Z5232,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,(R (R Z6025 u4 4) u68 68),Z2314,Z2314⟩,⟨Z3158,(R (R (R Z6874 u4 4) u68 68) u118 118),Z3158,Z3158⟩⟩,⟨⟨Z993,Z4391,Z7830,Z993⟩,⟨Z1752,Z5391,Z1752,Z1752⟩,⟨(R u112 Z2475 112),Z6348,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3339,Z7016,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z292,Z3647,Z7410,Z292⟩,⟨(R Z1275 u9 9),Z4757,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u101 Z2018 101),Z5711,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2822,Z6672,Z2822,Z2822⟩⟩,⟨⟨(R u75 Z555 75),Z3845,(R Z7547 u118 118),(R u75 Z555 75)⟩,⟨(R u32 Z1424 32),Z5071,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2200,Z5855,Z2200,Z2200⟩,⟨Z3032,(R (R Z6803 u4 4) u68 68),Z3032,Z3032⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4179,Z7728,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1581 32),Z5265,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),(R Z6084 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3208 u118 118),Z6895,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z1041 u68 68),Z4461,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5453,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u113 Z2551 113),Z6408,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3443,Z7085,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z316,Z3703,Z7447,Z316⟩,⟨(R Z1330 u10 10),Z4783,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2061 112),Z5745,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2847,Z6712,Z2847,Z2847⟩⟩,⟨⟨Z618,Z3866,Z7586,Z618⟩,⟨Z1466,Z5140,Z1466,Z1466⟩,⟨(R u75 Z2230 75),Z5938,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3075,(R (R Z6833 u4 4) u68 68),Z3075,Z3075⟩⟩,⟨⟨Z924,Z4249,Z7756,Z924⟩,⟨(R u32 Z1636 32),Z5304,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2390 112),Z6128,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3250,Z6950,Z3250,Z3250⟩⟩,⟨⟨(R u85 Z1127 85),Z4573,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨Z2626,Z6448,Z2626,Z2626⟩,⟨Z3496,Z7106,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3555,Z7141,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u85 Z1189 85),Z4641,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1899 101),Z5597,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2673,Z6548,Z2673,Z2673⟩⟩,⟨⟨(R Z379 u4 4),Z3767,Z7495,(R Z379 u4 4)⟩,⟨Z1369,Z4900,Z1369,Z1369⟩,⟨Z2136,Z5780,Z2136,Z2136⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6739 u4 4) u68 68),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z695,Z3983,Z7622,Z695⟩,⟨(R u32 Z1520 32),Z5191,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2275 112),(R (R Z6008 u4 4) u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3121,(R (R Z6855 u4 4) u68 68),Z3121,Z3121⟩⟩,⟨⟨Z971,Z4351,Z7793,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5363,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2436 112),Z6168,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3321,Z6989,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z261,Z3617,Z7168,Z261⟩,⟨(R u96 Z1229 96),Z4703,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1983,Z5683,Z1983,Z1983⟩,⟨Z2787,Z6600,Z2787,Z2787⟩⟩,⟨⟨(R u74 Z505 74),Z3822,Z7527,(R u74 Z505 74)⟩,⟨(R u75 Z1400 75),Z5058,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u74 Z2171 74),Z5827,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z2997 u121 121),(R (R Z6789 u4 4) u68 68),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R u75 Z763 75),Z4067,Z7701,(R u75 Z763 75)⟩,⟨(R u96 Z1558 96),Z5242,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u101 Z2329 101),Z6030,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3166,(R (R Z6878 u4 4) u68 68),Z3166,Z3166⟩⟩,⟨⟨(R Z1014 u4 4),Z4403,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1756,Z5396,Z1756,Z1756⟩,⟨(R u112 Z2479 112),Z6360,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3388,Z7034,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3653,Z7417,(R Z296 u69 69)⟩,⟨Z1281,Z4768,Z1281,Z1281⟩,⟨Z2028,Z5716,Z2028,Z2028⟩,⟨Z2832,(R Z6682 u118 118),Z2832,Z2832⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z3852,Z7553,(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5097,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2211 u11 11),Z5860,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z3043,(R (R Z6808 u4 4) u68 68),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4197,(R Z7736 u118 118),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1601 96),Z5272,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z6093,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3223,Z6932,Z3223,Z3223⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4493,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1798,Z5496,Z1798,Z1798⟩,⟨(R u113 Z2558 113),Z6416,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3449,(R Z7090 u118 118),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z331,Z3712,Z7452,Z331⟩,⟨(R u74 Z1336 74),Z4820,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2070 112),Z5757,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2865,(R (R Z6718 u4 4) u68 68),Z2865,Z2865⟩⟩,⟨⟨Z634,Z3870,Z7594,Z634⟩,⟨Z1479,Z5144,Z1479,Z1479⟩,⟨(R u75 Z2235 75),(R (R Z5960 u4 4) u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3081,(R (R Z6837 u4 4) u68 68),Z3081,Z3081⟩⟩,⟨⟨Z928,Z4275,(R Z7761 u118 118),Z928⟩,⟨(R u96 Z1645 96),Z5311,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),Z6136,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3260,Z6958,Z3260,Z3260⟩⟩,⟨⟨Z1148,Z4587,Z1148,Z1148⟩,⟨Z1839,Z5548,Z1839,Z1839⟩,⟨Z2647,Z6508,Z2647,Z2647⟩,⟨Z3503,Z7122,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3512,Z7128,(R u1 Z14 1)⟩,⟨(R Z1170 u21 21),Z4613,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1847,Z5564,Z1847,Z1847⟩,⟨(R (R Z2652 u50 50) u51 51),Z6520,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z345,Z3733,Z7459,Z345⟩,⟨(R u74 Z1341 74),Z4846,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2083,Z5765,Z2083,Z2083⟩,⟨(R Z2887 u118 118),(R (R Z6725 u4 4) u68 68),(R Z2887 u118 118),(R Z2887 u118 118)⟩⟩,⟨⟨Z648,Z3877,(R Z7600 u118 118),Z648⟩,⟨Z1498,Z5156,Z1498,Z1498⟩,⟨(R u48 Z2248 48),(R (R Z5978 u4 4) u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3093,(R (R (R Z6843 u4 4) u68 68) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R Z933 u81 81),Z4307,Z7776,(R Z933 u81 81)⟩,⟨(R u96 Z1650 96),Z5336,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2409 48),(R Z6149 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6965,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3566,(R Z7153 u118 118),(R u65 Z127 65)⟩,⟨Z1201,Z4671,Z1201,Z1201⟩,⟨Z1924,Z5648,Z1924,Z1924⟩,⟨Z2678,Z6564,Z2678,Z2678⟩⟩,⟨⟨(R Z404 u68 68),Z3793,Z7512,(R Z404 u68 68)⟩,⟨Z1382,Z4916,Z1382,Z1382⟩,⟨Z2153,Z5787,Z2153,Z2153⟩,⟨Z2985,(R (R Z6745 u4 4) u68 68),Z2985,Z2985⟩⟩,⟨⟨(R u74 Z714 74),Z4017,Z7627,(R u74 Z714 74)⟩,⟨(R u32 Z1531 32),Z5217,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R (R Z6016 u4 4) u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3141,(R (R Z6867 u4 4) u68 68),Z3141,Z3141⟩⟩,⟨⟨(R Z984 u81 81),Z4363,Z7820,(R Z984 u81 81)⟩,⟨(R Z1733 u50 50),Z5373,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u48 Z2462 48),Z6316,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3326,Z6998,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z271,Z3633,Z7400,Z271⟩,⟨(R u96 Z1241 96),Z4713,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u101 Z2004 101),Z5695,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6648,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z3827,Z7533,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u75 Z1406 75),Z5063,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2179,Z5837,Z2179,Z2179⟩,⟨Z3009,(R (R Z6795 u4 4) u68 68),Z3009,Z3009⟩⟩,⟨⟨Z774,Z4153,Z7714,Z774⟩,⟨(R u32 Z1574 32),Z5258,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u101 Z2338 101),Z6051,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3182,(R (R Z6883 u4 4) u68 68),Z3182,Z3182⟩⟩,⟨⟨Z1028,Z4415,Z1028,Z1028⟩,⟨(R Z1762 u97 97),Z5409,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2484 112),Z6380,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3399,Z7073,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z303,Z3672,Z7422,Z303⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z4774,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2041 48),Z5733,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2837 u117 117),Z6696,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z3859,Z7564,(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1446 96),Z5114,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2223,Z5867,Z2223,Z2223⟩,⟨(R Z3048 u121 121),(R (R Z6814 u4 4) u68 68),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z906 u50 50),Z4227,Z7748,(R Z906 u50 50)⟩,⟨(R u96 Z1606 96),Z5287,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),Z6114,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3229,Z6939,Z3229,Z3229⟩⟩,⟨⟨Z1113,Z4523,Z1113,Z1113⟩,⟨Z1810,Z5513,Z1810,Z1810⟩,⟨(R u113 Z2605 113),(R Z6432 u118 118),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,Z7097,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3528,Z7133,Z35⟩,⟨(R u85 Z1177 85),Z4623,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1858,Z5574,Z1858,Z1858⟩,⟨Z2664,Z6533,Z2664,Z2664⟩⟩,⟨⟨(R Z349 u69 69),Z3759,Z7471,(R Z349 u69 69)⟩,⟨(R u74 Z1349 74),Z4862,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5772,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨(R Z2892 u118 118),(R (R Z6729 u4 4) u68 68),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3881,(R Z7613 u118 118),(R (R Z666 u69 69) u73 73)⟩,⟨(R u85 Z1506 85),Z5173,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2255 48),(R (R Z5990 u4 4) u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3101,(R (R Z6847 u4 4) u68 68),Z3101,Z3101⟩⟩,⟨⟨(R Z958 u51 51),Z4331,Z7780,(R Z958 u51 51)⟩,⟨(R u96 Z1654 96),Z5348,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2429 112),Z6156,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6969,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3577,Z7157,(R u1 Z195 1)⟩,⟨(R u32 Z1210 32),Z4689,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u101 Z1951 101),Z5661,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2749,Z6580,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z498 74),Z3811,(R Z7517 u118 118),(R u74 Z498 74)⟩,⟨(R u75 Z1389 75),Z5001,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨(R Z2162 u10 10),Z5813,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2989,(R (R Z6780 u4 4) u68 68),Z2989,Z2989⟩⟩,⟨⟨Z724,Z4027,Z7688,Z724⟩,⟨(R u32 Z1535 32),Z5229,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,(R (R Z6020 u4 4) u68 68),Z2305,Z2305⟩,⟨(R Z3155 u117 117),(R (R Z6871 u4 4) u68 68),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z989,Z4383,Z7827,Z989⟩,⟨Z1749,Z5379,Z1749,Z1749⟩,⟨(R u112 Z2472 112),Z6338,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3333,(R Z7004 u118 118),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z288,Z3642,Z7407,Z288⟩,⟨(R u96 Z1247 96),Z4727,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u101 Z2015 101),Z5704,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2818,Z6664,Z2818,Z2818⟩⟩,⟨⟨(R u75 Z546 75),Z3831,Z7537,(R u75 Z546 75)⟩,⟨(R u32 Z1418 32),Z5068,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,Z5849,Z2189,Z2189⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6800 u4 4) u68 68),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4169,Z7720,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1578 32),Z5262,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2344,Z6078,Z2344,Z2344⟩,⟨(R Z3205 u118 118),Z6891,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z1038 u68 68),Z4445,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1786 u51 51),Z5415,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u113 Z2506 113),Z6396,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3436,Z7080,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z310,Z3697,(R Z7439 u118 118),Z310⟩,⟨Z1316,Z4780,Z1316,Z1316⟩,⟨(R u48 Z2048 48),Z5742,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2843,Z6704,Z2843,Z2843⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z3863,Z7582,(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1456 96),Z5133,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2227,Z5872,Z2227,Z2227⟩,⟨Z3054,(R (R Z6829 u4 4) u68 68),Z3054,Z3054⟩⟩,⟨⟨Z921,Z4237,Z7752,Z921⟩,⟨(R u32 Z1629 32),Z5293,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z6120,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3236,Z6945,Z3236,Z3236⟩⟩,⟨⟨(R u85 Z1122 85),Z4547,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z1814 u97 97),Z5529,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2615 113),Z6442,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3491,(R Z7102 u118 118),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3540,Z7138,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u85 Z1186 85),Z4633,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z1868 u68 68),Z5584,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2670,Z6543,Z2670,Z2670⟩⟩,⟨⟨Z357,Z3763,Z7491,Z357⟩,⟨Z1355,Z4880,Z1355,Z1355⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5777,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2962,(R (R Z6735 u4 4) u68 68),Z2962,Z2962⟩⟩,⟨⟨Z671,Z3885,(R Z7618 u118 118),Z671⟩,⟨(R u85 Z1512 85),Z5185,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2269 112),(R (R Z6002 u4 4) u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3108,(R (R Z6852 u4 4) u68 68),Z3108,Z3108⟩⟩,⟨⟨Z967,Z4339,(R Z7788 u118 118),Z967⟩,⟨(R u96 Z1658 96),Z5359,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z6162,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z249,Z3614,(R Z7164 u118 118),Z249⟩,⟨(R u32 Z1218 32),Z4697,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u101 Z1959 101),Z5679,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6592,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z502 74),Z3818,Z7524,(R u74 Z502 74)⟩,⟨Z1397,Z5028,Z1397,Z1397⟩,⟨Z2167,Z5824,Z2167,Z2167⟩,⟨(R Z2994 u121 121),(R (R Z6786 u4 4) u68 68),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z749 u11 11),Z4041,Z7698,(R Z749 u11 11)⟩,⟨(R u96 Z1549 96),Z5233,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2316 u37 37),(R (R Z6026 u4 4) u68 68),(R Z2316 u37 37),(R Z2316 u37 37)⟩,⟨Z3163,(R (R (R Z6875 u4 4) u68 68) u118 118),Z3163,Z3163⟩⟩,⟨⟨Z996,Z4395,Z7832,Z996⟩,⟨Z1753,Z5393,Z1753,Z1753⟩,⟨(R u112 Z2476 112),Z6349,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3372,Z7018,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z293,Z3649,Z7413,Z293⟩,⟨(R (R Z1278 u9 9) u57 57),Z4758,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R u101 Z2019 101),Z5712,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2823,(R Z6676 u118 118),Z2823,Z2823⟩⟩,⟨⟨(R u75 Z556 75),Z3847,Z7549,(R u75 Z556 75)⟩,⟨(R u32 Z1425 32),Z5072,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2201,Z5856,Z2201,Z2201⟩,⟨Z3033,(R (R Z6804 u4 4) u68 68),Z3033,Z3033⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4181,Z7730,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1582 32),Z5266,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z6086,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3210 u118 118),Z6898,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u85 Z1070 85),Z4467,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5459,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2552 113),Z6410,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3445,Z7086,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z320,Z3704,(R Z7448 u118 118),Z320⟩,⟨(R Z1331 u10 10),Z4796,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2064 112),Z5746,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2852,(R (R Z6713 u4 4) u68 68),Z2852,Z2852⟩⟩,⟨⟨Z621,Z3867,Z7588,Z621⟩,⟨Z1472,Z5141,Z1472,Z1472⟩,⟨(R u75 Z2231 75),(R (R Z5954 u4 4) u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3077,(R (R (R Z6834 u4 4) u68 68) u118 118),Z3077,Z3077⟩⟩,⟨⟨Z925,Z4251,Z7757,Z925⟩,⟨(R u32 Z1642 32),Z5305,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2401,Z6130,Z2401,Z2401⟩,⟨Z3254,Z6953,Z3254,Z3254⟩⟩,⟨⟨(R u85 Z1129 85),Z4575,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1819,Z5541,Z1819,Z1819⟩,⟨Z2628,Z6496,Z2628,Z2628⟩,⟨Z3498,Z7118,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3559,Z7142,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u85 Z1190 85),Z4643,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z5603,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2674,(R Z6552 u118 118),Z2674,Z2674⟩⟩,⟨⟨Z382,Z3769,Z7497,Z382⟩,⟨Z1371,Z4901,Z1371,Z1371⟩,⟨Z2138,Z5782,Z2138,Z2138⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6741 u4 4) u68 68),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z3989,(R Z7623 u118 118),(R Z697 u10 10)⟩,⟨(R u32 Z1521 32),Z5197,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2279 112),(R (R (R Z6009 u4 4) u68 68) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6863 u4 4) u68 68),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z972,Z4353,Z7794,Z972⟩,⟨Z1712,Z5365,Z1712,Z1712⟩,⟨(R u112 Z2437 112),Z6300,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3322,Z6990,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z262,Z3618,Z7170,Z262⟩,⟨(R u96 Z1232 96),Z4705,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1984,Z5684,Z1984,Z1984⟩,⟨Z2795,Z6632,Z2795,Z2795⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z3823,Z7528,(R u74 (R Z506 u73 73) 74)⟩,⟨Z1401,Z5059,Z1401,Z1401⟩,⟨(R u74 Z2172 74),Z5832,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2998,(R (R Z6790 u4 4) u68 68),Z2998,Z2998⟩⟩,⟨⟨Z766,Z4091,Z7702,Z766⟩,⟨(R u96 Z1559 96),Z5248,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u101 Z2330 101),Z6042,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨Z3167,(R (R Z6879 u4 4) u68 68),Z3167,Z3167⟩⟩,⟨⟨(R Z1015 u4 4),Z4405,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1757,Z5404,Z1757,Z1757⟩,⟨(R u112 Z2480 112),Z6362,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3393,Z7035,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3654,(R Z7418 u118 118),(R Z297 u69 69)⟩,⟨(R (R Z1301 u73 73) u81 81),Z4770,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2030,Z5720,Z2030,Z2030⟩,⟨Z2833,(R Z6684 u118 118),Z2833,Z2833⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z3854,Z7554,(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1432 32),Z5103,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u11 11),Z5861,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3044,(R (R Z6809 u4 4) u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4199,Z7737,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1602 96),Z5274,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z6094,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3224,Z6933,Z3224,Z3224⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4499,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1799,Z5501,Z1799,Z1799⟩,⟨(R Z2574 u118 118),Z6424,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3452,Z7092,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z332,Z3716,Z7455,Z332⟩,⟨Z1337,Z4822,Z1337,Z1337⟩,⟨(R u112 Z2071 112),Z5758,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2866,(R (R Z6720 u4 4) u68 68),Z2866,Z2866⟩⟩,⟨⟨Z638,Z3871,Z7595,Z638⟩,⟨Z1482,Z5145,Z1482,Z1482⟩,⟨Z2236,(R (R Z5970 u4 4) u68 68),Z2236,Z2236⟩,⟨Z3082,(R (R Z6838 u4 4) u68 68),Z3082,Z3082⟩⟩,⟨⟨Z929,Z4293,(R Z7762 u118 118),Z929⟩,⟨(R u96 Z1646 96),Z5330,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),Z6142,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3261,Z6960,Z3261,Z3261⟩⟩,⟨⟨Z1154,Z4601,Z1154,Z1154⟩,⟨(R Z1841 u4 4),Z5558,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨Z2648,Z6510,Z2648,Z2648⟩,⟨Z3505,(R Z7123 u118 118),Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40275 ok40275)
