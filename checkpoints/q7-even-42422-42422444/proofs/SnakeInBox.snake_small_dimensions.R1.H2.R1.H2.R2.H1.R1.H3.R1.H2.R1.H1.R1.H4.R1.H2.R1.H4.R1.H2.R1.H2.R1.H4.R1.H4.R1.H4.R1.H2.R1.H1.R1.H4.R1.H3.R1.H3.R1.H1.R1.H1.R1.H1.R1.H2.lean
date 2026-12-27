import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s15237 : Store4 := (node (node (node (node (node (node (lf 1597587) (lf 1044942872669356074) (lf 1597587) (lf 1597587)) (lf 1728707) (lf 16980287669) (lf 9150566957436944203852)) (node (lf 46731190542357) (lf 61028197556239) (lf 2105593) (lf 17247584298)) (node (lf 8191210140627843104918) (lf 5973385289) (lf 3490121) (lf 882782497342308364)) (node (lf 1515701) (lf 2105561) (lf 9371873810140984098832) (lf 1044916484390338580))) (node (node (node (lf 221197) (lf 1062964968028782634) (lf 221197) (lf 221197)) (lf 118211393167559) (lf 1693423836756377656) (lf 9150666044325327929434)) (node (lf 100615582834835) (lf 14027448521) (lf 3440913) (lf 141300532330566)) (node (lf 161631833489447) (lf 52232909840411) (lf 3195245) (lf 693632412906897422)) (node (lf 12416524441) (lf 131957033337000) (lf 9372080983420424912926) (lf 1125982378402332694))) (node (node (node (lf 94568470151309) (lf 137447141359666) (lf 94568470151309) (lf 94568470151309)) (lf 128107668906183) (lf 139105067163867) (lf 141296639819788)) (node (lf 7969822190145161576584) (lf 1744981) (lf 3522847) (lf 630578717441228808)) (node (lf 12684992653) (lf 6241755165) (lf 3416479) (lf 882783597256802318)) (node (lf 12685107357) (lf 1135039063399416012) (lf 9372080991117006307372) (lf 1125984577425588250))) (node (node (node (lf 82209907429036952849072140) (lf 1071972167417741386) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 59928551710789) (lf 14093889002893577404478) (lf 141297579278362)) (node (lf 85837127663781805736280076) (lf 1761367) (lf 3408193) (lf 1071931485487185928)) (node (lf 130854635823246) (lf 17114587355) (lf 963877533244899358) (lf 882786895388819476)) (node (lf 12819226783) (lf 1144045712696787118) (lf 9372026955618059157562) (lf 4966400038)))) (node (node (node (node (lf 40133852274697) (lf 108856617779242) (lf 40133852274697) (lf 40133852274697)) (lf 178125984563269) (lf 16644735156) (lf 9372062994310682837068)) (node (lf 99516339626131) (lf 131405532684431) (lf 3350935) (lf 141303082745898)) (node (lf 270361) (lf 14564384981) (lf 3277139) (lf 1044912086343565324)) (node (lf 1499191) (lf 1917122) (lf 9371873814539030609944) (lf 8707809040083765051412))) (node (node (node (lf 352271) (lf 1071984262045827114) (lf 352271) (lf 352271)) (lf 1646665) (lf 2040025) (lf 9298276037806919712880)) (node (lf 118208171532435) (lf 14027432081) (lf 3326229) (lf 115459526115402)) (node (lf 11879653513) (lf 138003676356819) (lf 3408241) (lf 891790796242894862)) (node (lf 67623924949035) (lf 16846266603) (lf 9371864816135868874792) (lf 1071939182068842518))) (node (node (node (lf 918828892453732493) (lf 1044942872669405252) (lf 918828892453732493) (lf 918828892453732493)) (lf 114912455598217) (lf 1144052860663316666) (lf 141296773971982)) (node (lf 87421711769747) (lf 119311307530437) (lf 3260711) (lf 7748263089678137262088)) (node (lf 1433647) (lf 16980353243) (lf 3383707) (lf 1044913185855455246)) (node (lf 12684992669) (lf 1957999) (lf 8043708253324154880046) (lf 882790194326568986))) (node (node (node (lf 7674638256168252850316) (lf 1126030756914511946) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 114912724033677) (lf 17114816735) (lf 1157552657918656538)) (node (lf 8117414157133615939732) (lf 119311441748167) (lf 3195205) (lf 891787497976676360)) (node (lf 7583703057) (lf 17114587343) (lf 954870335600754742) (lf 1044916484390076436)) (node (lf 1564849) (lf 132507192107241) (lf 8855355999663247949896) (lf 115454224449574)))) (node (node (node (node (lf 92919001391241) (lf 1071965570347876394) (lf 92919001391241) (lf 92919001391241)) (lf 112163609419970) (lf 17047683254) (lf 9298239990318203011150)) (node (lf 954862087250813074) (lf 1071978770998018190) (lf 3514795) (lf 17247584306)) (node (lf 1319065) (lf 14564368585) (lf 3375457) (lf 882782497745174540)) (node (lf 8120639541) (lf 62129453998121) (lf 9298077833243826683932) (lf 693636810953408534))) (node (node (node (lf 614443) (lf 1126007667169984562) (lf 614443) (lf 614443)) (lf 57729259970569) (lf 8389615707) (lf 141303082745889)) (node (lf 1253401) (lf 1522266157846528083) (lf 3326231) (lf 130852689133642)) (node (lf 15637749897) (lf 9224371956933029675162) (lf 3408249) (lf 1062927584633110542)) (node (lf 104466222637210) (lf 68727060930637) (lf 9298239969427482083368) (lf 84665214222362))) (node (node (node (lf 5301985295) (lf 9224317900536851087428) (lf 5301985295) (lf 5301985295)) (lf 128107132035209) (lf 14020102025499227553884) (lf 141297176625172)) (node (lf 120407060603027) (lf 14295916741) (lf 3391789) (lf 693629114372014088)) (node (lf 61027123585067) (lf 14832803997) (lf 878288799225069596) (lf 675621312932266004)) (node (lf 8523341855) (lf 69826438094895) (lf 9371873826633658515502) (lf 1044919782925221914))) (node (node (lf 10403094675) (lf 130306960629901) (lf 17114718399) (lf 141302814277670)) (node (lf 34636696838159) (lf 14967038163) (lf 3342661) (lf 1125974681821200392)) (node (lf 16174686381) (lf 1827037) (lf 1144026468625399884) (lf 81368826920980)) (node (lf 1548449) (lf 9445818464107210014896) (lf 8855365006862502707272) (lf 115454224252970)))) (node (node (node (node (lf 92369178460297) (lf 129749620441130) (lf 92369178460297) (lf 92369178460297)) (lf 1468220762757857351) (lf 17047404726) (lf 9298276022413756923988)) (node (lf 47830836387863) (lf 7583965257) (lf 3211529) (lf 141304022384690)) (node (lf 1474728) (lf 14564270233) (lf 3178857) (lf 1044912086343827468)) (node (lf 12416639145) (lf 136905372803273) (lf 9372026939125384740892) (lf 82468338483222))) (node (node (node (lf 42334217805837) (lf 115454224449586) (lf 42334217805837) (lf 42334217805837)) (lf 128106595147973) (lf 8523833403) (lf 1157554855733985288)) (node (lf 84628054252200188107194376) (lf 981902380739748034) (lf 3391773) (lf 1157562557281550418)) (node (lf 59926403964941) (lf 6241820749) (lf 3506553) (lf 78070292037646)) (node (lf 8389107757) (lf 1639378441600868428) (lf 7527172396562072010796) (lf 945840589646413850))) (node (node (node (lf 113261375897743) (lf 1071965570347909190) (lf 113261375897743) (lf 113261375897743)) (lf 8560262142083443753096) (lf 16980599005) (lf 141297310842902)) (node (lf 981886983952621714) (lf 14564368533) (lf 3277107) (lf 74771757088776)) (node (lf 131403519221903) (lf 6376054815) (lf 1144021518205829148) (lf 8707556838504631844884)) (node (lf 17114325179) (lf 140203773485263) (lf 9372026952319524274228) (lf 8707809043382299934746))) (node (node (lf 14161240211) (lf 8707854109071898083468) (lf 1056895) (lf 17247387690)) (node (lf 87421577519247) (lf 14967038151) (lf 3260743) (lf 675616914885754892)) (node (lf 1482805) (lf 1810649) (lf 1144031966183538774) (lf 9224254823753788719124)) (node (lf 2105505) (lf 1007699) (lf 9372026963314640552008) (lf 137447141163050))))) (node (node (node (node (node (lf 1589394) (lf 1062957271447273514) (lf 1589394) (lf 1589394)) (lf 1613893) (lf 16913465556) (lf 9371927886321861476428)) (node (lf 1243039680132481045) (lf 61028197523471) (lf 2105585) (lf 115459526115370)) (node (lf 8191210140627843072142) (lf 8120901717) (lf 3244363) (lf 891789696731267084)) (node (lf 12685058197) (lf 2105553) (lf 9372026932528314974224) (lf 1062930883168256020))) (node (node (node (lf 352269) (lf 1071972167417741354) (lf 352269) (lf 352269)) (lf 113263121064130) (lf 13872528070709319761976) (lf 9372026973210245202010)) (node (lf 118207768879251) (lf 16174948559) (lf 3490065) (lf 1157552660871446598)) (node (lf 161631833538599) (lf 67626072694859) (lf 3244397) (lf 882783596853903374)) (node (lf 16711622825) (lf 136355079848104) (lf 7527172394363048755240) (lf 82468338548758))) (node (node (node (lf 112160656195725) (lf 1062964968028782642) (lf 112160656195725) (lf 112160656195725)) (lf 119310502125705) (lf 140204578791643) (lf 141296640016396)) (node (lf 7969822190145161560200) (lf 46734814781461) (lf 3162407) (lf 630578717978099720)) (node (lf 15906349229) (lf 8389369885) (lf 3441021) (lf 8781532962685419290638)) (node (lf 12685058221) (lf 1135039063399415980) (lf 7600959373956556062766) (lf 882790193923768346))) (node (node (node (lf 82209907429036952849072136) (lf 1126015363751493706) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 59928551661581) (lf 14093889002893577273406) (lf 88521021407258)) (node (lf 85837127663781805736230924) (lf 48934106587159) (lf 3440961) (lf 1125974681820938248)) (node (lf 3288719401) (lf 14967070879) (lf 1135014319085289502) (lf 891794094777778196)) (node (lf 516153) (lf 1974385) (lf 9298276008120105762874) (lf 115454224187430)))) (node (node (node (node (lf 40134926082057) (lf 945864778902454314) (lf 40134926082057) (lf 40134926082057)) (lf 178126521434181) (lf 16913170612) (lf 9372081008709192351820)) (node (lf 117110136283283) (lf 131406606491791) (lf 3416479) (lf 141303216980010)) (node (lf 270353) (lf 14564384969) (lf 3391829) (lf 1125976880844193804)) (node (lf 30239992635415) (lf 1908841) (lf 9372026936926361485336) (lf 9224317874148572020756))) (node (node (node (lf 614415) (lf 1126027458379579434) (lf 614415) (lf 614415)) (lf 57729259987013) (lf 2056315) (lf 9372063014101892137072)) (node (lf 118209782145171) (lf 16174948553) (lf 3162391) (lf 141301337702474)) (node (lf 15637815465) (lf 138003407855771) (lf 3482023) (lf 78070291972110)) (node (lf 67623924949019) (lf 16846282987) (lf 9371873823335123632168) (lf 1125982378402594838))) (node (node (node (lf 1171471) (lf 1062957271447322692) (lf 1171471) (lf 1171471)) (lf 128107668906181) (lf 1135045110511911098) (lf 141296774234126)) (node (lf 102815008792731) (lf 14564368595) (lf 3309863) (lf 9224002615577585745928)) (node (lf 61026184060971) (lf 14832853149) (lf 3473791) (lf 1062927584633372686)) (node (lf 16980091053) (lf 69826572574799) (lf 8855364992568851546158) (lf 7748515301152875118618))) (node (node (lf 7674638256168252850312) (lf 130306155323533) (lf 17114816703) (lf 10804871206)) (node (lf 8117414157133615939724) (lf 14564384979) (lf 3227973) (lf 945830694042025992)) (node (lf 16174686383) (lf 14966972575) (lf 963880284506996808) (lf 1062930883167993876)) (node (lf 1564833) (lf 132507192107185) (lf 9150503904843137646664) (lf 107756703334442)))) (node (node (node (node (lf 110511187435657) (lf 1126008766681628714) (lf 110511187435657) (lf 110511187435657)) (lf 116561655931074) (lf 139654621479094) (lf 9372062995410194464846)) (node (lf 954862087519248530) (lf 5436448841) (lf 3547567) (lf 141301337702450)) (node (lf 1319057) (lf 16711885013) (lf 3408225) (lf 7748515293456293724172)) (node (lf 8120639529) (lf 66527500509225) (lf 9371864809538799108124) (lf 8707556839604143472662))) (node (node (node (lf 1155085) (lf 108856617779250) (lf 1155085) (lf 1155085)) (lf 99135754527527676485861384) (lf 8389615675) (lf 1157502079175065608)) (node (lf 13745439023113) (lf 120410953392339) (lf 3408153) (lf 141303216980042)) (node (lf 1044936280432255112) (lf 1126021967399051418) (lf 3424633) (lf 1071934784022069262)) (node (lf 137451705696443) (lf 68727060930605) (lf 9372026945722454507560) (lf 84667361706010))) (node (node (node (lf 95668115996815) (lf 945864778902487110) (lf 95668115996815) (lf 95668115996815)) (lf 8560262142083443769540) (lf 14020102025499227422780) (lf 1157552657516003348)) (node (lf 837756402579759250) (lf 117112149942421) (lf 3457325) (lf 74770146476040)) (node (lf 61026049810447) (lf 16980353229) (lf 900827138327379996) (lf 693635709294297108)) (node (lf 12819325111) (lf 1648379043718479918) (lf 9150666020136072118318) (lf 1062934181703139354))) (node (node (lf 14161191059) (lf 1062970472298815684) (lf 140203773386943) (lf 141303216980006)) (node (lf 86441664234464075638292494) (lf 14430134471) (lf 3162439) (lf 666609713483513868)) (node (lf 16174686377) (lf 1827033) (lf 963886881576763476) (lf 945837291111596052)) (node (lf 2105533) (lf 9445818464107209818288) (lf 9371873840927309676616) (lf 127550328553514)))) (node (node (node (node (lf 109961364504713) (lf 130849266286634) (lf 109961364504713) (lf 109961364504713)) (lf 179225630408775) (lf 2039929) (lf 9372081013107238862932)) (node (lf 1252047979033067543) (lf 5436416017) (lf 3293449) (lf 141300398112836)) (node (lf 1474732) (lf 16711884953) (lf 3211625) (lf 1125976880844455948)) (node (lf 12416622761) (lf 132506789159081) (lf 9372080982320913285148) (lf 945838390623158294))) (node (node (node (lf 95118293082253) (lf 127550328750130) (lf 95118293082253) (lf 95118293082253)) (lf 110514274869385) (lf 69827243499579) (lf 1157506477490077708)) (node (lf 84122774184073) (lf 963886882651390098) (lf 3440925) (lf 1157555961688080488)) (node (lf 11068532865974057410572) (lf 8389369941) (lf 3187075) (lf 945833992576712718)) (node (lf 8389107741) (lf 1639371844329504812) (lf 9371864818334892130348) (lf 1044919782924959770))) (node (node (node (lf 1187857) (lf 1126008766681661510) (lf 1187857) (lf 1187857)) (lf 50033081294923) (lf 16980598973) (lf 1157552657650221078)) (node (lf 1286173) (lf 14832804037) (lf 3391797) (lf 945830694041763848)) (node (lf 131404458745999) (lf 8523603999) (lf 900827138461597726) (lf 9224065672569438814228)) (node (lf 12819292335) (lf 1144046262788374734) (lf 9372080995515052818484) (lf 9224317877447106904090))) (node (node (lf 945840594210685075) (lf 1695823) (lf 1056893) (lf 141300398063658)) (node (lf 122606218076303) (lf 14430036119) (lf 3293511) (lf 693631311247785996)) (node (lf 1387141674337476658) (lf 1810641) (lf 1144046259834699888) (lf 891794095046443028)) (node (lf 9445588753034933305504) (lf 1007667) (lf 9372081006510169096264) (lf 891820483057057834))))) (node (node (node (node (node (lf 1122313) (lf 1071964470836232234) (lf 1122313) (lf 1122313)) (lf 46734412161093) (lf 16913465524) (lf 9372026965513663807564)) (node (lf 99516071190675) (lf 131405666967695) (lf 3252619) (lf 141301337702442)) (node (lf 270367) (lf 8120901705) (lf 3391821) (lf 76970780344332)) (node (lf 1548469) (lf 9445732885817342951584) (lf 9372080975723843518480) (lf 1071938082557214740))) (node (node (node (lf 614413) (lf 1126015363751493674) (lf 614413) (lf 614413)) (lf 117661167575234) (lf 13872528070709319761976) (lf 9298276025712291807322)) (node (lf 100615985504407) (lf 14027432137) (lf 3178773) (lf 1157555959406379078)) (node (lf 1384489) (lf 50033349713947) (lf 3244399) (lf 78068681359374)) (node (lf 16711622809) (lf 1117024664621220008) (lf 8043681228427855724584) (lf 891795194558070806))) (node (node (node (lf 112161729937549) (lf 891820483325509700) (lf 112161729937549) (lf 112161729937549)) (lf 128106595147913) (lf 1144052860663447770) (lf 1157552656979132428)) (node (lf 1269787) (lf 12544200349672429731860) (lf 3211559) (lf 7231754255613330292744)) (node (lf 15906218125) (lf 14832853205) (lf 3473789) (lf 891790796511559694)) (node (lf 12685058205) (lf 1135037413930401964) (lf 8855337970971087274030) (lf 84667361804314))) (node (node (node (lf 82209907429036952849055752) (lf 1071984262045827146) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 100344237589254090412032012) (lf 14093889002892771967038) (lf 141297579540506)) (node (lf 121506572230797) (lf 52232641470487) (lf 3506497) (lf 74771757154312)) (node (lf 3288702993) (lf 14967038159) (lf 954870334661230632) (lf 81368826855444)) (node (lf 96718788214909369626001440) (lf 62129856946281) (lf 9372062984415078187066) (lf 4966465574)))) (node (node (node (node (lf 1188989886728896521) (lf 1044943972181000234) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 178126521466949) (lf 17114800343) (lf 8855419053356566134862)) (node (lf 117108525703317) (lf 1071978771065200838) (lf 3449251) (lf 141304022384682)) (node (lf 1319071) (lf 16711885015) (lf 3424597) (lf 882782497342373900)) (node (lf 12819292311) (lf 66528037642313) (lf 9372080980121890029592) (lf 9224434967738883866644))) (node (node (node (lf 352283) (lf 107757106135090) (lf 352283) (lf 352283)) (lf 40136939708425) (lf 8523849851) (lf 9372081028500401651824)) (node (lf 819742003801809042) (lf 16174948497) (lf 3277079) (lf 141302814277706)) (node (lf 12416524425) (lf 1126021967399051474) (lf 3252619) (lf 945833992576647182)) (node (lf 138001394393243) (lf 137454927315179) (lf 8855419032465845207080) (lf 8707809041183276679190))) (node (node (node (lf 3154370575) (lf 1071964470836281412) (lf 3154370575) (lf 3154370575)) (lf 119310502109321) (lf 1144052309766652090) (lf 1157507577538592788)) (node (lf 120407194837147) (lf 121510330785989) (lf 3326247) (lf 666607516607741960)) (node (lf 25841409253391) (lf 14832804045) (lf 3539327) (lf 1071934784022331406)) (node (lf 1564735) (lf 69826572574767) (lf 9150512897748741242926) (lf 891797393581326362))) (node (node (lf 7674638256168252833928) (lf 121509793800333) (lf 140204578824383) (lf 17247322150)) (node (lf 8117414157133615890572) (lf 14564384967) (lf 3260741) (lf 1044909887320571912)) (node (lf 11879686313) (lf 778333) (lf 1144024269602144328) (lf 1071938082556952596)) (node (lf 2105535) (lf 132507191877809) (lf 9298077857433082495048) (lf 108856349179946)))) (node (node (node (node (lf 110512261177481) (lf 115454224449578) (lf 110512261177481) (lf 110512261177481)) (lf 116561924366530) (lf 16644751542) (lf 9372081009808703979598)) (node (lf 954862087519273109) (lf 7583965261) (lf 3383707) (lf 141302814277682)) (node (lf 12148121769) (lf 14564368537) (lf 3440993) (lf 891789696999931916)) (node (lf 8120639513) (lf 1621357445551554600) (lf 9371873816738053865500) (lf 82466727870486))) (node (node (node (lf 24740957921293) (lf 945864778902454322) (lf 24740957921293) (lf 24740957921293)) (lf 114912455614661) (lf 68727731871803) (lf 1157506477221642248)) (node (lf 84628054252200188107210772) (lf 118211795902611) (lf 3424537) (lf 141304022384714)) (node (lf 3959808043) (lf 6241869901) (lf 3449251) (lf 1125977980355821582)) (node (lf 1126004373065261210) (lf 62129722466349) (lf 9298275998224501112872) (lf 84665751126042))) (node (node (node (lf 113260302041231) (lf 1044943972181033030) (lf 113260302041231) (lf 113260302041231)) (lf 7969930299079227113608) (lf 14020102025498287898684) (lf 1157554856539291668)) (node (lf 981871590655615122) (lf 14295916693) (lf 3506477) (lf 882780298319052808)) (node (lf 61026049777679) (lf 14832738461) (lf 918841536836894748) (lf 693635709831168020)) (node (lf 12819325103) (lf 1648386740299874350) (lf 9372062977818008420398) (lf 1071941381092098074))) (node (node (lf 10403111059) (lf 990906280989720716) (lf 9445881521099197104318) (lf 141304022384678)) (node (lf 86441664369572614550798358) (lf 118211661586583) (lf 3211591) (lf 666609715630997516)) (node (lf 16174686353) (lf 1827025) (lf 1144030866671910996) (lf 882786895791685652)) (node (lf 2105529) (lf 9445818464106941382832) (lf 8855419050058031251528) (lf 129749620244522)))) (node (node (node (node (lf 109962438246537) (lf 137447141359658) (lf 109962438246537) (lf 109962438246537)) (lf 179226167279687) (lf 1693423836756508760) (lf 9372026971011221946454)) (node (lf 1252047979033116695) (lf 7583965201) (lf 3326217) (lf 1157552660737228868)) (node (lf 30239724216359) (lf 1794139) (lf 3309929) (lf 666610815142625294)) (node (lf 12416622745) (lf 136355549880520) (lf 9371864810638310735902) (lf 1062931982679621654))) (node (node (node (lf 112711552868493) (lf 129749620441138) (lf 112711552868493) (lf 112711552868493)) (lf 128107132035271) (lf 140204713140459) (lf 1157507577001721868)) (node (lf 6789122479188201341064) (lf 981901281160872082) (lf 3359007) (lf 1157562558757945448)) (node (lf 11879686285) (lf 6241820701) (lf 3219847) (lf 1071934784022134798)) (node (lf 12685107381) (lf 139104127639725) (lf 9372026947921477763116) (lf 1062934181702877210))) (node (node (node (lf 44531361898509) (lf 1044950569250865226) (lf 44531361898509) (lf 44531361898509)) (lf 1486237360290627659) (lf 9445872513899808129212) (lf 1157554856673509398)) (node (lf 15944730714125) (lf 14295802005) (lf 3424565) (lf 1044909887320309768)) (node (lf 130854635831471) (lf 14967070935) (lf 918841536971112478) (lf 81368826822676)) (node (lf 12819292319) (lf 1144046262788374702) (lf 9371864826031473524794) (lf 3355787302))) (node (node (lf 1220629) (lf 61028197556295) (lf 2105599) (lf 141300532297770)) (node (lf 105014031999119) (lf 8191327264458147414166) (lf 3342663) (lf 693631313395269644)) (node (lf 1387141674337476628) (lf 2105565) (lf 1144052856904466556) (lf 9224263830953043476500)) (node (lf 1614019) (lf 679987) (lf 9371873843126332932172) (lf 107757106135082))))) (node (node (node (node (node (lf 22541666230281) (lf 1126007667169984554) (lf 22541666230281) (lf 22541666230281)) (lf 1459212463857270853) (lf 138555109834932) (lf 9298276018015710412876)) (node (lf 117108257235091) (lf 122609439662223) (lf 3285391) (lf 141302814277674)) (node (lf 270365) (lf 8120901657) (lf 3490125) (lf 945832893065019404)) (node (lf 1482901) (lf 1925315) (lf 9371864807339775852568) (lf 1125981278890967060))) (node (node (node (lf 221199) (lf 1062977062656868394) (lf 221199) (lf 221199)) (lf 117661570228418) (lf 2040041) (lf 9372081016405773746266)) (node (lf 100615985488019) (lf 16174948557) (lf 3195157) (lf 1157562556476244038)) (node (lf 57727112241161) (lf 138003542139091) (lf 3285391) (lf 882783596853936142)) (node (lf 67624193450035) (lf 16040960235) (lf 9371846801737359360040) (lf 945838390623420438))) (node (node (node (lf 112161730035853) (lf 945863679390859332) (lf 112161730035853) (lf 112161730035853)) (lf 128107132035269) (lf 1144052860663447738) (lf 1157554856002420748)) (node (lf 50029859676187) (lf 12544200349672429617172) (lf 3227943) (lf 630578719588712456)) (node (lf 1062952877965025420) (lf 14832853197) (lf 3359103) (lf 945833992576909326)) (node (lf 16980091061) (lf 1135039063399170220) (lf 9371846805035894243374) (lf 945840589646479386))) (node (node (node (lf 79724190736521) (lf 1126027458379579466) (lf 79724190736521) (lf 79724190736521)) (lf 100344827939109294114897932) (lf 17114816751) (lf 1157540563290570778)) (node (lf 6936696433977169445004) (lf 47834326425623) (lf 3178821) (lf 882780298721918984)) (node (lf 7583703085) (lf 14967038111) (lf 954870335063883822) (lf 945837291111530516)) (node (lf 1564861) (lf 111225898279994892218925104) (lf 9372080998813587701818) (lf 1071964470836232230)))) (node (node (node (node (lf 1188989886728962057) (lf 1062958370958917674) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 117111747322053) (lf 17047683286) (lf 9150666037728258162766)) (node (lf 117110136316053) (lf 1071971074416623758) (lf 3482023) (lf 10805133362)) (node (lf 1319069) (lf 14564384921) (lf 3318163) (lf 76970780409868)) (node (lf 104465954168982) (lf 66528037642281) (lf 7822338307344378200092) (lf 9224443974938138624020))) (node (node (node (lf 614427) (lf 945863679390810162) (lf 614427) (lf 614427)) (lf 57729259986953) (lf 69827377979483) (lf 9372081032898448162936)) (node (lf 963870386017198226) (lf 1728595) (lf 3293463) (lf 141303082745930)) (node (lf 15637881001) (lf 999920078253867162) (lf 3375481) (lf 1044913185855193102)) (node (lf 138001528610971) (lf 1941613) (lf 9150566937645734903848) (lf 9224317875248083648534))) (node (node (node (lf 5301854223) (lf 1126007667170033732) (lf 5301854223) (lf 5301854223)) (lf 128106595131529) (lf 2072701) (lf 88520618491924)) (node (lf 102814874558611) (lf 14832804051) (lf 3375405) (lf 9224038644374604775432)) (node (lf 61026049810471) (lf 16980353237) (lf 963877532842246168) (lf 1125977980356083726)) (node (lf 4228341791) (lf 62129856700463) (lf 9298086850338686091310) (lf 945840589646675994))) (node (node (lf 10134659219) (lf 130305886822541) (lf 17114718431) (lf 17247584294)) (node (lf 1302559) (lf 14564384919) (lf 3293509) (lf 1071931485487448072)) (node (lf 11879686289) (lf 106390194915959185433296928) (lf 963882483530252364) (lf 1125981278890704916)) (node (lf 1548465) (lf 9445818464107210014928) (lf 9371864833728054919240) (lf 4966465578)))) (node (node (node (node (lf 110512261243017) (lf 127550328750122) (lf 110512261243017) (lf 110512261243017)) (lf 1630279) (lf 139654621479094) (lf 9372026969911710318676)) (node (lf 1237015) (lf 5436448785) (lf 3178761) (lf 141303216980018)) (node (lf 1409192) (lf 16711885001) (lf 3514795) (lf 945832893065281548)) (node (lf 12416639157) (lf 1621361843598065704) (lf 9298113862040845713436) (lf 891795194289405974))) (node (node (node (lf 42333143965709) (lf 1071965570347876402) (lf 42333143965709) (lf 42333143965709)) (lf 119310502125765) (lf 8523833435) (lf 1157552656710696968)) (node (lf 84628054252200188107210760) (lf 120410819158163) (lf 3490073) (lf 1157552661676752978)) (node (lf 1417261) (lf 8389369947) (lf 3473785) (lf 891790796242960398)) (node (lf 8389107765) (lf 68726792233005) (lf 9372080988917983051816) (lf 84667361738778))) (node (node (node (lf 113261375783055) (lf 1062958370958950470) (lf 113261375783055) (lf 113261375783055)) (lf 8560262142083443769480) (lf 16980599021) (lf 1157509776696098838)) (node (lf 981886983952629915) (lf 14564368581) (lf 3457327) (lf 891787497708011528)) (node (lf 91277957943850287122137102) (lf 6376087583) (lf 963877533110681628) (lf 693635711441780756)) (node (lf 12819325087) (lf 140203907735787) (lf 9371864822732938641460) (lf 1125984577425850394))) (node (node (lf 14161207443) (lf 1062970472298815628) (lf 2105473) (lf 10804936746)) (node (lf 86441664369572614550765582) (lf 14430134423) (lf 3227975) (lf 675616912738271244)) (node (lf 1378133375436881971) (lf 2105567) (lf 1135024766928781398) (lf 7748515297854340235284)) (node (lf 2105521) (lf 9445818463007429755056) (lf 9298239987019668127816) (lf 130849266090026)))) (node (node (node (node (lf 109962438312073) (lf 1044950569250865194) (lf 109962438312073) (lf 109962438312073)) (lf 179226167328839) (lf 1693423836756508728) (lf 9372081014206750490710)) (node (lf 87421443301523) (lf 14027448525) (lf 3408145) (lf 1157562556342026308)) (node (lf 161631296618535) (lf 52232909905995) (lf 3342697) (lf 693632410759413774)) (node (lf 16711622837) (lf 136355549880488) (lf 9372026940224896368670) (lf 1071939182068580374))) (node (node (node (lf 112711552966797) (lf 130849266286642) (lf 112711552966797) (lf 112711552966797)) (lf 114912455614601) (lf 140204713140443) (lf 141296639754252)) (node (lf 7969822190145161576596) (lf 981902380672499858) (lf 3408159) (lf 1157562559160598638)) (node (lf 15906250925) (lf 8389369933) (lf 3391869) (lf 1125977980355887118)) (node (lf 12685107373) (lf 139104127393965) (lf 9298276000423524368428) (lf 1071941381091835930))) (node (node (node (lf 44531361898505) (lf 1062964968028782666) (lf 44531361898505) (lf 44531361898505)) (lf 1679437) (lf 2089087) (lf 88521021145114)) (node (lf 85837127663781805736280084) (lf 8117540287063797563540) (lf 3350935) (lf 1062924286098227208)) (node (lf 130853696299150) (lf 14967070927) (lf 954870333990141982) (lf 81367216242708)) (node (lf 17114325175) (lf 1144046262788145326) (lf 9298239979323086733370) (lf 107756703268902))) (node (node (lf 29139004497941) (lf 43435743043599) (lf 2105597) (lf 10805133354)) (node (lf 122606218043535) (lf 8120901719) (lf 3457353) (lf 76969169731596)) (node (lf 12416622741) (lf 1777873) (lf 9371864802941729341456) (lf 945837291111792660)) (node (lf 1630403) (lf 16711852213) (lf 9298113888429124780108) (lf 945863679390810154))))))
set_option maxRecDepth 524288 in
private def p15237 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11f424184810c56064429884b588ee108224ac01100260182247c47d090615ec01d8211006e004c2c143e78322041c183807f01690ede240847f10f90db629a84b482f701c400140c986fa07e40f980c901d102a6241847d0af6120419b800302f6167c05380a9082506ae0d585e082f711f4241817b0b1612043158195060e11dc44a847f08fa120c31681f3066e15ec001807506fa07e403780e90b3206ec1a1817b0b1601dc084803308ee0ddc25c853f01c2114c063842b0662188a19bc1f503da063c452421585120f7a0dcc38b084505ee0bd81b7014311f424080a30142104a0dbc48308fa06a62bd8002834f054c339417b890611f42bd800303f207d41c080bf08fe12040438085080d059e1d78454827714e428b84b6820706ec071408d80e60aea030c48308fa01841c6808c80c3120c23e80610bf103ce453850c81e307f410a4049890211f402440cd914a032e240847d03ea07b40c7804985f6103a023c48308fe11f402380490c5901ae0358404811b0e4c2d9406b8806022c0014061871e169a024c3b50b81011e241847d008d002e2418481074a11f4315858b0b6617e41c9800b0c6d011e1d883b70b7900ee01d848109060e7c240847d0c12120c302803b0b520e3c02386950ae20e0c1bb838907561ab435d83fd0d6e21d4351828d04fa17f2023c6950d0e11f40f981ed0d7a06cc0d485dc80770124019847d0902182423f860b0906181423b803b0bde0a641c680470b760454436404782ce0ecc0dc813b07ce14a4268403b809200cc23e847f0c16120c302803b000a00542bf810b02d20a74032849f0916134402385d7022a16ec1d981b90275011e23e803b002e161c00a80610afd00ee0248033090211f4304847f0c160e040fc81f5011a15fc01d8593008e0d0c0dd81150bae0644035807d00fe22e2035c1070cd500ee1c181f703f201ac02580490066228c23e847f0c16120c302847707020df40fa81f3007616ec0b383b3037218c431c813b099e134c08d8495091e061c25e85450186195407484550b0e02cc062836d0cba03cc07c859c811b012402d808d022a0112046c47d0216012401984810c1211fc305838103f207d42eb81b7032201842c380c300fa05f426e848d0976023444f8592811b120423f808d080d0186240847d0c12064423f860b036e120c3028169021611dc1be81f903e60c1c030807d00fe164c07480f10916136c29f817b01960794271848d0a661082065c47d08fe182c23b81030b3a032c06685dd0c06069c19b8452820711f42b881cf019e1772078c48108fa18240c8847f0c1606dc241860502d2042c2b8847709c2079406780030bba03240e7859c80c3120423e8609060e064423f860b036e120c302829d02d2042c024803308ee0ddc0fc81ed02fa136c245849f0966138403080b503ca012c04b80f102061672024c8a303ee07cc0a3847d09021824241860500920e342f7838f0b5222a42bf88a308fe182c1be81f903e616ec1d98647006a164c07688b7830e046a454c38303f207dc00a806c809322dc23e88a90bae1204241837d03f207cc0c380ed0b2601241cf48b98186161a024c47d1152175c45b88a308fe182c2418605070607e40fb8115026216ec03680490afd22a6240847f115122de0f9847d08fe19142b8848106fa07e434a8405030e03b4329859301ba19a41fe85110d6d228e240847d0c12120c302847f03e607b41e3886d07820ea408a839f0b5206cc1c788a30bb914de0a283c681b712e42a084b28093036c09b83b3006a012432344ff884a08cc29b852b09fd22d62418481022a0e92459c075000522c610e88af8416139e27384f2915b05a414e8064915706dc22a42b5856a000a454c179080913be28784ee914f14d42a148a5890211f420848a38d2a1a1c0d486bc9143120423f81870809227e1a180e2913b0df40fc81f301da01c407546018906120430083b10c41003600688878986125e29d849690e711fc23e844506561982266c4cd110e08722a3c20110e5144603c8002844f07fc11340cf819e000a283c36f0a0e0b1a231c36f08c6151c28841c1821e07040e981fa87ef120c1fb489b87ca0f4a44cc1fd0425225e0ff8002807f043c1aa803f01d5141e28985410a15135619f83b70276099c26a85170a0d151e2a48546912b122c2988420912711ac208489187520f12060c11101820e040fd466b81c605f425d853509b902f608880bc8ca30ea41c444ad8cd619b40fd4487895a121c27c821c8c9f074c0d842e58c9e19440fd40c182220302171c2e505c60dba447c2d505792236233841891170eac1c4425b84b60992232c47908c914a62a0852889931324293c52709591846241847f08fa18541e6861089f7143c27d448989121332444c4cd043e221e24484fc910b120c240839d073e08a4092821b023e220e27d850f0995140e2968502894b14ec25245098a4e1422440c22b043521fe240847d03ea07b4207841105ee063a43ec2d1080521ee240847f05aa100a26cc52709b121e6033805690ef131408f46658d6600c434546618cca21dc017866089cf14ec27348778062199243ac48108fa0bcc207487385a20852438c2b308051996332802d0d0121be130820c90db120423f840489eb14f427a44858246121426344c58a7a1312435c27d043d) (q (ReplayFast.packedGroup 6 0x22740d44009815211f4241838303f207dc0fa81f303da002404b800b00da03042c1858b002200ec01b86330166228431d4035878e011c3234011870602a41be8277075e11f424084830c5607dc0f681f303ea002404b800b0182162c0ca830708fe18b40dd834308ee0042005c47f08fa120c31681bb068602a4240862b08ee0e0c1be800500ba185c005858b060e065401a803b011609da01ac10708fe11f4241862d068606ec002805d0c2e00d404380e1015207dc0f980390b7a051c23e848308fe18b41a181bb000a017430b800b0b1612043158307032a11dc045c3af0023004422a40878972122c298847d0906001402e86170016162c240862b060e065425a400b806a002404b847f08fa120c31681bb0686041c240862b070207e40fa80bf011e01f42ec80df0976123426e800a806b002404b848308fa0e041be837703f207d40f680c50202167c0638623065e00d42c5887b017d0176004809708fe11f4241862d03760d0c240862b08ee0e041be837703f207d40f68303010e0314080859f018e188c199832f08560abc2298543091a1434162807d01020172043c47d0902120c315847f0c5a002404b81bb06860e040fc81f5010e162c45080be810f0c0c0838195010202e406d80de80bf07cc0f681b280bb02fc2c5403588fa120c0f683770012025c0fc81010b3e11fc31684810c5611dc1be8307032a026430e82b3066210ac0dd834308a6004644a853e80130044245853f08fe11f4241862d03760d0c23b8167006a0044245850b08fe11f4241862d068602a42bd84810c560e0c1be800904f2080c10786170606017416340098022122c1c0837d00be002404381b70116027e45082de811701cc03b80790c9a037432b408780120044245805f097211fc23e84830c5a06ec1a18107015215ec1c0837d0c7a038c03e807f85be018603b800280130024008848b0a7e12e423f847d090618b40dd8343090218ac23b845300fe123c2c5830700c101fe215847f08fa120c31681bb0686041c05481f303da038406281b503561902030c47d090611dc0048005020e1204315848f0b16065405b84b7092214e4210405f807614fc23f847d090618b40dd8343090218ac23b86170606115402f850b09720d0c083810304c60b1a02fc48308fa15ec02ec08100c100d6008848b0a7e142c23f847d090618b40dd8343015215ec240862b08ee0e0c1be85f9060a00d430b8455075e084c13c803b040a011c1638407022a017a01ac47d090615ec01a805f00ba176403f80618b16000c0fc81f500fa0e0405080be80bf02a4241847d0af612043158061074a196c32280dd116619a202ec011091614fc23f847d090618b40dd8343015215ec23b838306fa04542de845308aa0ebc023803b04f2000c168842b0022122c25c847f08fa120c31681bb0686041c1be837703e607b40d985e1086a188c19880c500ea038409c8658806b11f4241847f0c5a004424584810c5606ec26d800b0bb215ec01a88b5022a000c030808b0ca500d623f847d090618b40dd8011091614fc1a1847708aa120431584db0016176408384b9020615ec0fb81f503e607b42de81390006022c172400b832205f2004c48308fa0044245805f0c2e0e0c0fb81f9015201b42c1853f097211fc31681bb068611dc1c081f508aa0ebc004807d0186162c03f85d90016017412c820f007600dc0238633022a001c2d9400b88fa120c0fc81f5070201f4061858b00fe17641c181f7015201b42c185f90016021c08a80350b79002623e8483070607dc0fc80a900da160c23f862d0686041c1be8103006e00ec13c820f0bf20b7423e8483070607dc0fc80a900da160c1c081f5018618d4004858a80bf11f4241838303ee07e4054806d0b0614fc28584b908fe18b40dd8343020e1204315847706fa0c0c22a83af00be040c1638037040609e401d405f890611f41c081f903ea01f4040805e810f11f4241838303ee07e4054806d0b0611fc31681bb0686041c1c081f501c618cc03e800900bf030c2c5405d88fa120c1c181f703f202a403685830022122c25c847f0c5a06ec1a1810700ba083c01d803701c20314330405d88fa120c1c181f703f202a403685830022122c29f84b908fe18b40dd8343090211dc1c0837d04aa0e7c02e8035006e16f401d811504f217641d788aa80bb041c1c0837d03f207d431e80e300fa030c16f807705ea032c057401188fe11f4241862d0376041c05484810c5611dc1c1838103f207dc2598531010e1764008858b060e065405b80b5000a020403686170b06001c00485b30bf204542de803500ba06e412c405d82ca080c107803b052e1352008c47d0906021c2ec857b070207e40fa8011017e021400140118a6202a423e8481090618ac23b838303f207dc051861d05fe01742c1806d092a00442d981930845017623e8481090618ac051861d05fe144c25f847f0c5a0d0c08380a908ee0a6c0f181930b66229404f80a50176167c1ac836f01ee017c02e8632853711f424180a30c3a14c423e8481090618ac17f84b4813f07e40fa8381018611f424084830c560bfc289847f0c5a0d0c083857b08ee005c2fc829b06de0d642cf809f0005028e05181b6810f12cc23e8483090218ac1f3858b099e0bfc181861d0c2e06dc1c081f903ea028c04380be899f) (ReplayFast.packedGroup 6 0x12c215cc4df09510ad626f849c8537143c25742998a1e126a14bc52b09ad0a562a08504852314b4291428f8a7a146a144c53d0931079629d8518822713940f2411183fa000a031c10b00c503de08280f680ff044c03f4037822200da046c201011909e6045861081d3043c074421183fa0842034c11300d1039e08780e681d7043c0754101821a0402132c48307e9096e24183f28467120c1f8422589060fba111c2010575088610082b8841f07fc11241f983fe088a0f1c2010579073e10082be8187044406140bf822202fa0dcc47d08e906de23f845c807f072401f40f981f201520dac289044d06ae03380448353019c02a416185220dd4147415f82be07a40b041a784c208220c9c48108fa0024309838d0be5040e081827d0c950646273821c82fb22bc10d4169890211f41c0837703ea07b40c782fd082d02a6240847d0822103c0c482e10151059e08a840482cb19f4343822b0cf504ee0938120820f0024309838f0b55036e24080da8207041c08186a481b7036c2d7838d0b4904e609c814d02aa1a2a09cc1a70cd9041e14082830d41040e13f86b281eb0df41bb833300f20cb2076c21f07a6038e07084f6810f120c23e808681c314b429240df898a13a206dc483090217d431083930b59033e1fd83f90d25032e34c80c987fa1ae2063c6130b9a0f3430740c180621ab2052c483090211fc05240bb890a149205bc48108fe21c205ac483090217342e5838d0b8502a64448122814b18a42d883930bed028e21d8435000d028621c8433000d02661db86aa811f08ac104408b87a20f3c00440878b8617cc1e685f080ff05bc034406d854a0d1c1c2406b821e03b2032c16f028d011e1d383e080730804039888e806f0c3c05f40358d76053c3384013899a0482008c5170945001e00984810906001c0238011006a00dc454839e806f04c400c403588fe11f401c837d03f2004c0038047049e12042be838103ea00d2008c013000e011c127803908fe11f4240857d03f20e041be81f50022163401ac0bf00fe100a008c033000e0014009838b08fe11f4240862f001211dc0848195060e10942998535094200444568584802312040038013008e120c00a839e800f004c1c5803908fe11f4240862f08ee07e41c081f50186163403280970022001c23e847f0b1a15f40fc838106fa07cc45980e90b36020403f861a800f11fc23e84810c5e07e40fa80390702030c2c68307032a004c1c58477084a14e428b84b70212019404b80b7008e14cc29a85150a621504282838306fa07dc0f98203076e01ac107860b010e03b4036859b0b0a0f9c00380370bb616dc08a8034810f002414a847f08fa15f423b81f906fa0ddc0f98033116603a42cd834106de09941978627063e0c84333406b88fe11f42be847700260e2c0fc81f500720e04061858d090218bc032809700220df40f9861b0102166c45980e880cb011c23f847d090200e41c080130afa0df4032823900ba100c15a82de80cb011c1c0838306ee09541db82fd00bb120423e840e808f120400984830739004e01c847f08fa1204317857d001207e41c0837d03ea07cc00980e9008e030c2c6805d0bf60e343298637016622cc32d405d88fe11f4240862f03f207d401c8381008e030c2c68307032a07cc1be801301da00cc074857d001211dc1c1825904ae080c00180d10c4e1084201840f0a62083c11085410c1618542828295066a096a023c1f300720df40fc801301d2031423f847d090218bc2be800908ee0e041bb81f5000a000c06780790192034403a85e70b42189c05f81cf020a0d5c2c68195060e1084201852f05be152410184bd00ba03d42fd8099047601aa009c47d08fe00e4240862f0afa00240fc8383070207d40098065018609642c685fb071a194c02386370166018432d4065802611f423f84810c5e00241c1838100ca0e3404385fa80cb11fc23e84810c5e01941838195000a004c2cd8107007215f423b81f906ee07b43298047084a020429c861b0a2e12dc05b8097000601e415b81010cd2189c06385a080cb004c1c1838100ca021e066825280cb07e40fa8039070211f423f858d017e004c240862f0afa00242fd838d00c2011e23f847d07020df416f80470c35004e23e847f00721204317800908ee080c1db80130bf60a641c6830500ca001411985010a2e14e420e4065801211fc23e84810c5e0e3435b86530afa07e41c0837d06ee07d406186370b1a02cc32d800300ea1ab41978669064a189a009c47d08fe166c1c183810026033412b401388fe11f4240862f0026064c0ca85b7002e1632009c00508fe11f4240862f001211dc009858d060e021c1c785b7002a16142108009053a05a423f847d090218bc18381070a6614e429a8517094212dc03280b9006e0204305820f0c35021e23f847d090218bc009858d060e08ec00283b7020e00e4004847707020ddc32986b7084a020429985390c3614d428b820f0a2a12dc30580b7052a0d0404b82e300d70bf430f4013800a041c23f847d090218bc00484770026005c2c285b702d20a741c7841f0a66100c29a820f0942182c01b806480bb0a641c6830509fd011e329869d05861ada01cc47f08fa15f4240806a806b120c23f8035007500460848195060e02d409d84248017124c260400988fa120c00485990152))) (q (ReplayFast.packedGroup 6 0xeea003c035000e004402480310cb1022e1ad81d108c5017e03c832b01a900ee033801a806b025c19b4007800e022c330848309020e0c1c0839f073a04c412a81fd116605a2019c2e1002b06240094011802207dc0f6803302b900463378483090211f400a80350d42001c34086ad029e0e7c1ce86b3024a08a41ef827b043613f42448011024100d6337803500760054359814f0d0100ee241847d0429005633784830902033435080070d5a0e7c1ce81250452047c26584fb002900d632580290d0100460c48410801302fc00d4007806a004404c8035000e0e2c0088483090211fc1c1838106fa00ec004805f04e619ec12982610bd217ac2dc838f02ce168a004c03b07160e0c1c0800904a6017e1db80b4801300ec01a8007090211f402f83b70d0a0fe4004405f80220e0c1be82730cf60984241847f0bd20ecc2f6403b806200d2004c40f076e07f41c0837705fa017c45288b3001100d601a827b0d42001c00a86810906120423e84fd091210440c4866f024605240a783df0d6500d634086a100221abc003848108fa00cc359840f05c2086427b80e11136053c3374033806a0eac04f4007890611f4066800700660eac1ee83db029209ec01d809f8d2221cc1fe86aa80770f2c0fb81f503e607b401880a9095900ce066803b07060ddc0fb81ed051a19940ae8032800f0334003403b819a00ec18e848108fe11f400384450822103c1c381690156000a003c38b000e108402fc3b7019500ee066838b000e00ec218839300be11f4240840f05ee104411481ed016e0afc06d405f88fa12042078411019a11fc1c0837d06ee0bf405584030012017c0fe809e80bf0e041be811102f60b7a004c47f08fa0df41bb81f3001100ee21183b70d560ff43484009865e193c2244007800e0024216800708fe120c215805f0142177a003c007071a10ac240847d03e607b4050842d03661792003c38d04520044240847f07060df4052803b000e0ed43038273113210ac240847f08fa07cc0f6840f0172189405181b30bc5001e0038011013300c4344403b88fe12040b385be800f0e34215822907160044240847f07060df404c84230d3609cc0ff820f0076181c10286190172001c312403b80221abc21583b1007610bc07a860081330fe404c40a58452120423f80a507220e342da408b81821a1a008c01103ee07b404583a702b902e61be837705660cb2045c087016a022c1fe80310d21022e04586aa816b1a141fe8678814f122428f408b80621a12043c201071101ae09283d080c7055408f405d814e0402008c01103fe0e241d4805d0d3221d4064405d802221d406740338116120c240847d018d005610e82e100b90046203866500c600cc0088087029e009431f4011816a0044019801503ee07d40f981ed110a01aa05ac3cb0065018e240848300220e7c1ce813100c5021e0fb81f503e607b4035c0310959018e241847f07060e0412a826f0a6d00ce019801080af0ad427e40358d6a0fec34840338d021204241839f073a11fc1c183810262095401983c704de00d2019c145006900460088681006600d601186428067101c0b280110d661a0435081fd07060ddc146848308fe0e0413783c104220ea412b86b510f2192c0818153032500460088165080e1a5c20f83fb0d7d0046008801584fa0f2a008c16503fa1944219816507060e042038377051a02d4043825703fa120423e80110d0e1a3400a8033020d005604380150272015c324403384f2120c1e6842f01ea1832008c433029e0e0c2038377051a09e41c080b5010e095c0b2848108fa004401a8675085a041a008c153029605441c1840706ee0a3413c800504060ebc23e8015002e109421680090b02004414e803304de018c01d849f067e0a541334011890211f423b837d03e6002430985810b12042c14e8063032a0c1c250801106da044c05c81bb00fa01ac2ca443382ca0e0c2038377051a07f420f8193086300c4346419388fe173c23e85d1085e172407ac0f5000502d61c1840706ee0a3411483cb04fa064c05a80310d0d064e2038193006a1a1a0c9c383080e0ddc1468279079609f411481650326107c21684258d1a053c33a441f83fa19421e5c0310cf9022e0458483090211f42e983cb0ba905961c1840706ee0a341c08253083e021c0b284238d5a1a84115869a88431a9c34f822b0d7905961c0838304a6101c1bb828d083e021c0188164883f101c3324007886210dc0034087890611f4043808b0b8a0f2c2e3441d8456105e10484e70435101e241847d074e0f721fac34506650fce0e4814687430cac03c81e2866b04c412283a1022e07e40b8833487e30b04111430f865601e40e74137826e0c3a1f7c2010a210f9e15383f687c705c412d43d182f204621e7c12f0553060408c407f855201fa1d0c131048a0e821dcc2e1041d0dbe127889886b308841708899045208721abc2d111310c9e193832907090cd6151825a86630eac17a432587ca0e52190c23503f10c3e0928116835b06b4187431f87561134225846d08b607ea187c1af03f50c1613680f0860708b410e420d84c20b0c10642ff85c209ec11342f583fa0e22172c3ab03fe0e22171c44f07c60ee2162c1ff1165040e1e4810282d321fc0b442bf8332063a084c47908c102e608480b8857b11ec22842bb89be) (q (ReplayFast.packedGroup 6 0xf641c6c427081d0e1e03c838d00621efa1a4c38700621eea0d4c349037606a21a4c1bb00de0fec1e9800107120ebc179802f079a089c0f6846307561ac4213834908690f4e017886505ca219a0ddc3c9089201bc1e98079080e01bc1e983fb03750f4e03c8387071e198c1fd845d07a5112603783b3005e0f241fd83d3089200b433f845d879a0bcc21381ed081e11a421a4449805a205a1e9c86701b7109c1798415081e036c11343bf8f7201d43cd436380561cb2143c185023506a6179802f050d01be0d4806f077e0f4c017836287a706a403783bf00e601e4017875480df06a403783d3005e0d5601883550ecd0f563c580710fb50f4e03c807305f700c4017875281770984107822908c101be1c1806f08660fec039878705ca0bcc3c2822707ca1d9413d80bb0eb906a60d482fb085a01e4017840685f706a41d9838e850f20fc0da83d4835306a413083fb005e06ec143820f045200c4230882507ca0b94411428787f6000417d82ed050e222c0188824850f00c4130807d10460f94230822904621b6c012802b0e0e0c6439641bb80020e2403c82f303da00c4015827f0376117c3e041a980020e24224838507f60a1c431881507560e341f281a9044e09ec3f480bb829e062c05d83d283531124000838907f60a1c43183ab071a20541c282e10fd2053c0c581230996131c14d80e1013602740148023113602cc07787470e2e09ec0d486ea850f00041c4807905e6198c3eb87b7044e07b422e8435050e00a43904449886601f4062844903da00041c483fb075e118c01680270376117c3954463875a06d4013874e88930bec2244461841213a4275828f0522004222fc2f9086a1176165842908ab0884229c441080511461798226889f0ff4405444d87fa214a224c2f300f510ee016879900ee2052140c2ed063108fe135828081cb019c18c8043047e039221cc0b301050ece01783b2886f08c4067443580920284167822085f30be41438226886700b440a44318f6600c43d8442f8fd200c43f1442d80621fc2212c7b500e21d7a072c0e50091086610c801c884700c43f642ff80461bf2158c0230e1d097612e82ff0561108601380290f6d105e01487ee880f00c43da43db80621d7a1eac0270e71090e1768243041d0f4620a80db83be036a1e6c24105da083a007c22f0166049c007427386f20dfc13980aa8797049c08f43bf907201cc3b840b9846602e40ba817300390eee3d180750f890ede01883b58f2a01d43da43b3805a1fba1d8c0310ffd0e7e01887ea872701e43da43918f8a01c43b8438f907201e43e2438d90c201e43ea438b87fa1ffa1c3c85d00f21f421c2c38500f201dc3c843858f9e01d43d3406f870a01cc03787a6870b1dfc03b875087070e0c03980710f9d0e0e3bf80790ead0e061c0807900e61d621c0c78900e21f621b4c36900f201dc3c9437d904201e43de437780421c121b8c3fd10b90db6012870686d31eb403a87d886c71dcc03887c686ab01c43dc434b82e20fda131c263011d0d261b4840e866f054c14180ec865b117c1ea42ef85de02d2195c22d082d030610d80c106490c9e13d841c863f08b418ec2c3057d0c660338318863708b410d4319807606860d0801c860f0dc41bd828c85b702f400c42d7845a05f2080c06702020d8c02a42c985ce087a080c06710f201540f08100857f082c27382e704390aee16182e7017f08ac45840bd817a02fc18c801c85430c2416f429d86e20de417e4295808201141aa80e8850309c4024427f806200bc38f401f848a007a13cc1d30069099e233844484b308ac10e424b883602d206fc0df041504de170888c8117041404540d783fa04da003c0d7000d084e14f821283830b7444c41a587560702061c24b0185052e0fe814a8147069405140a986a602a2112c23104150866001801b00e201d40d0c1a1017d0856130841c8397072c1a781b684270a8410841fb828a045a0dcc361037107de1d3838883eb04c408b410f884e0e72086c427073d035e086810f01ae06ea0b3c1ed02cd07ce1ae82fc81d70d2c07541f185ae0b6c02441ed841e0a8411341eb8476083a09bc34711320a9409b40c983a6046c064811883a308dc44c40c38592226202fc05f018600c41fe868e8383119c1ed40c7845204941d1405f821a043c0f881eb0376031c018805f0d05031e086810f03e207ac354805f80f2017c06341bb837619fc0168662837700bc018865e8367109c20241ad884e0e8a0ccc14502350656141888083270c44184820e827f050c09f803482f704f40a0803482d713bc28e4169820e0994156801c82cf0964107415182a2059c14082831065059e41f827f106d05961a481b682a31cf439b827d0e71052e18b8313042504e61ed83e102d60fda09bc35d00920c2c184821281970d7406541138236066c08b410b84620822083c2ab04c9040e1a6804881eb045c0e1811881b70da40dc40d3856a13c2067c0b3001d0336060839681970c2c03640c9833205b40df8034818f06cc06940c387fa19da060c4fb0a3902e61558224816f027410f82bb09f902d6233840e8157019c0d58043039203a2054c1cb077e06da052c31b034a030a051c31b017d001e003831e8143001c193409f800e06b2036c00700d9026600381c08093001c1c24035800e07ea008c395026e) (ReplayFast.packedGroup 6 0x614132803508da111c069809f008d075618b82528363115c19a40f386760b1c07982bc808f0a9c0d88433084a07540234433868e0d7c197442584ca07a40d842e3866a0b8c0874391849a226418a801a814302841104343851a0162049c18701250d060c5831c867f115c22c8276867b08e41c8433986720cfc19d833d0b210cfe19c858f068617fa19cc339067e0d042cb43bf85260ce41df437f86160a94178833506a6012217ec37506fe0bf2203c20103ed034e1d480d287ff1b4c1fd86e282db061c45b81bf02da1022135c14504d601f21fbc2d101e22264201831700d90fd611a804887e7226408782a703e10f4611583d104b10e4610781f90722040a13fc07704fd0fb624b84aa80af015c18d43dd850600ea1eac20111150bfe018802d05fd06f60e78223044e07b41af8345032601220cbc1bd032d0a7e1af829f0091040e1b2810286a3004444b41a58236045c0bc81250872033c16083508273119c1d581a502720fb41f343d185c20fc4105421584fa0852131c2f305ee1e920c8c22b0322098a1e6c46707560f721cdc30b0091023616a808c820f05cc1cd8106877f0c04102850687770a9402441c98356072402143b7901a203c1f28810874b06f40ea803485a701cc169805e8733048c264809c87230a7c123c24704210afe168805e819708b415f405f8446017c065410380be040a18cc05f0631065e02f8196847f017c11f438580be10d20f8c05f03e105ee02f817a827f017c09f40d780be035a064c05f0191028602f80a0813f017c04f406d80be01b2024c05f009100d602f803487030ffc1d2437d85e60c3a1a8c22911310d262668122834707fc328416d834605b4099416f825605bc0fa41e382ca078c0db432d822a102a14bc1e907320aac13281f707ed055e0ab82970a961192068c0d1000501a6156806884f305b41f9416f82de00620f1c2cf03c5065e0cb8278863f053c08f431d8276049c443843686330d141b0804886130c241fa80f086130d1c199429186a203a2034c17500d109fe168822284cf0eac13340cb81962262112c2ab0781032e07880cb03c5040e44c82110612040a10dc80502aa1f7a0dfc1870231022e23c808a81af035c078419b805609fa071c1bf0361034e22b844481770aac1f1408582620462004c0850012034a03ec457112100ee44d80e30435002604283fd065a02ec15d83fd010a02ec004822510750026196831d04520c7c03e81a906fa0ea41d583fd012e0abc1018009004a00ac01886ff0e4a1b4c01d80670632043c148819d017a0dfc1a440098dca109c0878291074605cc12d819b001102ee05d8390865b0cb41fe8423106506a61fc83fd055e210401881a886fb00041c44369821e0e8c15383488523109c072829106220dfc1aac10f069f0e8c1a4c17304b50cd6213840280130dfc1568008865b0abc19a80c500220fe43fc832d0fe90cd606283f9002200041c48031066902ae1bd80aa866b20f41d488408647115c205423d8166026a062c3fd0022031442f832d01c30fec43140c587fa038404b823d00fa01ec0628011064600c41c34323865a00c41be423f828a08fc0d5423d87fa08f4191832d070d0c8e11e83fd0022208211ec02d07fa00441c0832d07f608f2070c01100020fec1fe8389064601d419a80e10fb50cd600883fd00020e241d48821005a0da2196c0010ca10c8e3d683a90f5d06a60d487f0841b0c8c10687e486470ff42174291884e0394202834f05bd0a06015825d80621c9211ec3d500e601e43ad406f87a2103a008c06f002208f2122c3f9108108f607b83fd0419089601887f2841b00c43ee40f787fa1f92005c0f7001615320ddc3fd03530fe43fc40e5884e1022008c06f002206ec069c0d307fa0eda069c3fd0775004603781bb01ca00441fe80bb80621092008c0e5041a13ac2818261058613b4284825d064613c415c829109d20a3c01582af07fa00c400887f90002007e44587f680230f240008389004a0ebc1d680310406004403e80970fe6007c1e684270da60cb4059817901050046018807d04c2025c1f280d3002202ec36982290dfe0a0439240e5855e0ff41fc839105861fbc1c8807d012e0ebc3e288410d1e0b940d4814f0052008c39c870f044a1b9419a82430632039441d822904be0f94230422585ca01f410180b301a620ec21383cd065a05e411e8083022e129c092887681a708c4093822501a6033a072c2f9048603920ddc08500dd06a6172883e810b0ff41d9406f869201bc0d483550705007e0988245010a06ec00f408582620464042801e869306a41a440e1805a0e1a037c06f035203840178031077d038621d838480df06a403780e100020e241d583d9870e0f4c1fd803110710f4e018886281c32184018882280df01bc0d480e08397109c08d8409039610121c3c82507f61fc2070c42f075e03840188025103e0ebc1e4833500fa080c3f886db0d061c1c0c583fb016620941e68427065a06040c2823d022e04940958121006a132c235829b081e0b8404d423d827a045411e432d8812101422c82de847b109c1d1810d047a096a070c3c910ba20e419a818b0dd602cc2138815029e048c26584c70536038404d82e1044e103c13d832c869300bc21941bb81460e8a0d4c1bb035201bc03c800105e60e241138349070e)))) (q (q (ReplayFast.packedGroup 6 0xe242078469087a026e0f88402811b0de41b98333023d020e08f842908a501b6117806b84fa030202fc16b0299013e3e083fb0f69013613e841c809713a4290811c806f06240264017830e22dc0e08017006d00fe0c382dd01ca05b201bc2dd007e03c2008c0af082a02c420d808300d60e5a002c00507fa1f12002c7c500221f3c002803705a20d5c1268249014204f2008c7b30f8a00143e783fb0fae013c008800105960adc3db80d300520bfc234823f0e4100463e782010f8a0fec3eb888b0faa1f24008804a809f1f3c1008002802300143e7803702ba01dc02781ce800b1b443e280110f9a1f3c3d9800505a61d5c02f8791031601b43e8800f110e04ea036c7cf006e01b202fc6d1000a1f3c01b827e800b1f3c01b805f0f6602343c887c90f8a00dc00887cf02260012046c7cf00c30804030406d818605d41ab8547071a0d84036404f8402013c1c484430719017e0468756807b0b044584037826a1f2417087b3006e031c3e280110f9a1f3c10082d10a8e035c44c805f06b208a418582a500ee13e4009834904ae1e4429381250292045c04e809b07f603bc05887d700320bc44458343007904d63e280c7006e1f4400887cd0f660b84115825900260d2427c812509b204640bc8177026a1eda063c7b30f9e031c3e24037806e1eca063c18b05ee1e42026c4f5098a08740638120806f1f3c01b87c905a203c41bf8898806f0b843e287cf05ee1e440c5842705e20bac00881a1026200dc1d182cf02c500de00882e10f9e0bac3e282f70f22062c0d0813103ea08041c487cd01ce0cd40728187030200dc0268721077a00640b78067028d068610187cd0da2041c11681250025058e128804881e7058c26540118f9e00443e4809585e605d42a3809501e6089a025c04b0f6d00463e287cf04020bcc1fd87d70ca21f4c00881bc827b0fec3eb40058406062c09d87d1000a0484092820107120e34083837906e6071c08f41138f221ecc265813d02260c743e8815d884e0e3420a81df079e063a09ec4fb05c20c0c17987cc8227062c3e2404b8fa61f440a782ff03221b441e4815d022604f4014872106a2019c3e6822b007609ec43c804b00a9044e0a782ff03221b440d083510f9a00ec1ee827b0e42019c43c804100aa045c08d8113038a0784094803483430b84114822b041e1f320c8c231033d05763e987d102ba1f341a887d282bb053c1f283c90456064412c833701da067c37e84f30e4209ec36881e500ce21e41ca8055024a078408b813d02b905560aa83dc82e309340b840cd85c2106c066825880ff04842658299053601fa06fc1210456037a00dc1a10035081618a8311003507e615982a083df0d741cd40fb81f601520f5c889024107660048011018a210a0ebc1db07bd0756029836b0519071e2218332833f0f940cf40a9815206dc0e3811a82eb0b44110415787ce05d40ab41cd854a094a0e4c1b10091070e168854703620eec44c41b984d208420d8c2cd060906be11e83ed019d067e1e58197814e05320b8c249009105a61688000827f07b409f820e82c70a64067415787ce0d2c0f7829482a70ff43dc414d824e0e5209fc2410091048e0c28034816f019c0e4407f819e02cc11483b90135014622d8404809f088c0e7820107120e3408a842705960f5c18c8251073900f601e807e809b01341cc8051016d013602684fd009e087a026c489009a048a08fc2cb05d6088204ac23705d2083a048c0290e7101c61cf882c807f024404a8071007d020608f80810e45047e10d814d02a61f9a08ec26110de0824160822905c50456213838d082a077c0dc405d83ba0172084c09b0992048a083c427021a0e8c1558254820707ac11d8107020607e2083c213064104161af83088193061c06440f3868e0a7a073c4270806071c07240e384de05140cc811701e2084420083c7078a0e9c08340dd806a05ec0958116801b003408f40ad865211041fb40a584220fcc087842706ea0d3a051c2a307c1025e0c682fc81170d9402482ed051902063a1814f0e4d002e02a828b001501a636980230d85012e0f0815c808f0ff4430401d8d8200c4363400b850a0122000c6510646011c0e1845708060ea40ff81fd040206bc0d8800b003a0004170804b03d2038a025c19f006a065c0ec8418803b0ea4225844706c20cbc1bd83470782119c0b882648017075415282248003011c0d7800103ae038a000c1b108ae0c8c201819f008e06bc0e183a9075e10ac1638145022a04fc07383c1067205c401a8197074a07340ec8001014a028c0b4801d012e0f24034804b01160204102800b0afa15b4079857080170d6c0058108811715d42b4855f0ace15941ad811d02c6055a040c0810aa2154c2ac855506020a4c0454081840207f404080dd015a0b0c17f8706815b08040fe871307fa1c32040c0810f960ff43e1408185860bfc3dc40018002115c20180ad057a04142b985570102153a09fc19f028a08040fe827501a6076409f4275868e0cbc1ba8274858f061c19142058abe158c2ae855b01e70c0410280f2820b15842b785770ae615ac2bc810506b611ec1df41af88ae0ea42018323033e011c1638447035e04fa163c19f08d604fa15ec20103fe0c340f9840d01a5011e22b83350ca2115c2018323033e045c100807d0752115c1e182a702e6) (q (ReplayFast.packedGroup 6 0xffc01186ca8043008409a82230043040c010801707fa00fc1fd8075104a0b9420f814300fd01d600b80748043040c1fe814d0042050407e402187f60ff4412870b057e01e4010414d820605340b24169824e08bc053414d87fa05340a0c1690281059608183fd07f60f4c15f8079018d04660978256820700740b2801d023101fe0ff80c7020622cc0b6818b00fe049c0d940758062008c03a416f91161e120b6c1770f31059611087fc80eb225c06386f5067a01d438c86f902c7049c0c5807e828708e4052414185a2151c44c82a504ee0cfc1bc8403084e095a097c37306160ccc0ba411584ce119c1a281d5038a0b7a084c427112500760b783fd003a00fc07e801d007e03ae1fe814c803b00740758703004a2022075c02300621c52068c2f700e50076068801d01a2008c01286d881a304bc06880eb021208141fd80310e35042638583fb0dfd034609780d101d700f406340d1804607041fd8025103901ce08a81ce8073008c3644017802e050401c80728033045c07a8065003100e608481870072050c0cc816480e7080401c807301a203aa0a1c2d5030e102a08cc031034103ae45b803900e604640a180ea8233061c08c807282bb05fc44b4141802e06a2084c1830282046a038c73902aa20fa00bc1d9002d014601e821a802f01440388109002e058c0048835034605fa00bc017073d042600b805100e200c41fe810902b901c6028801700e220cc41c806f105901c6028801707fa03144294051825e22dc0df8145024a01440b6807103ca065c01882178fe603343fb4197837e049401887f5032e1fca0f2c83b0fde20f411580cd014e20fa038c01700e105b602881bf024a04bc45b814507fa05b40f181e5006207ce1fe881f019a208a0f2c1bf024a00c44108197103d078e40a885f10ba065411580a682db005c0b64197845601aa0cac85d019a2182097c12f02df088c09ac16f0fdd04be1fe814d02170ff407ec36d1029014600b8217030e04d40284093901e0984085407380e60b5404940e58ffa09f440240d782f6045a031c06303290336115846701ae062444680cd0821035e090801309860b840f280d681930f34051834a80a7056c07e805280a306fc0958131030e04bc0728427032e0b6405a805108ce00d4208818d019207cc003419781ca109c16c8051006a11ac1c68411012e065a0b9c1730265038607081e280c7220c0314147844a20ca063c147018e0012104c03100521d2a04ac095046d026e1b9809a83b30804104417f807e0762097c12f02fd055e1538156836f0b440db424589e213f41e841e3848a20e2073c4270806039c0f1424387fa207a120c3fb103908fe1fd880684771bc4116884e846f20c41fc882e846b1cfc1fc873a844f00fc10ec3fd0efd0726435821d0dc208b440240218042013a01ec22d0079030e06181c8844b0fec42d42238062083e15887ee8207040c3b2414d806205320d4c1a907b1051e017814682171b5c085880c840b00c438741b38366205a070c3fd01c106ee0dd838683db019c16d40d9890e08f206ac1850815026606c809901a906de182833501ce06da0e8c89903a20c1417c83f4838b0c4c207406d824e01b20dac24d02e20bc405041ab84d2091a0cfc2610655026e214809a807b0c3c1d082e10079065e12a835483270fbc10f40f180ce02dc0784167845e067a09dc197027504fe11581548207009401886f2815f00fc057813f1072225c0048103105904fe081813f112e0024057839e827f02bc06dc03f085902be08183fd015e00fc062c847010700fc04140b1840a0862057c103011307fc01f8089018a000a04ac3fb07fa2142044c03107fa00fc3ff4083818a225a037c009112d01060338145033206ac0208271038a0224074403f81060bcc01f81ff071206d41d6820f05f21144037831707de02bc00280db012a059c11f8146807f07fc041838905e607b417c803f070902be04182f3036a02c406d82f301060be4058813f015d02c604182f3041e06d422880b1032601bc18b809502cd064e0ff838905e6083c04a816703260c5c22a40b183fe020c1c483ef05e606d417c824301620eb411f80c68163020c12182f30161088601880250e01087e018821a841301cc00141f98252045a041c08304121cac10f8209010607e210fc08306fa086e0168004842320741fd87ee8413020c104841707f600a440e420981060df421041f98e720fec3a741b9846a06e2041c083005609740efc02b00620fec39a4119823209e408d417f82fe046209fc37906e60ba409f408386fa066a01fc2cb0105005e00b803e81530d4c05440c7805e031a0eac34503f1005e00b81be839b00ac39741c7845600ea053c31f014e0c92078c0f10522010a055c1cd0156094a0e0c0250fdd06f643c8067042607520d9c0250e11042640580c50ffd02ce0598108817706b405d810c8343008c3884177804a1bda0b1c03102c505be01286fe82db0ec4423416b80621d9a0b1c8970fd9057644b880a829b008c38b4147805a0dda077c27d01de0c7a01bc467084e00da09ec2d1074104d622b81b2823b0ff440a411387fa1d1a077c8830635028e1d5846701460f3201bc0b508220b8401b4027804e00bc016872a81af092c1cb40c7804a00c437d40c187d20f0a058c2f9015f07b41c2409d83fa) (ReplayFast.packedGroup 6 0x384032c00b01fa005c02083fb00521d3a02fc00b07f60384027c00b109e219c378834100c21eaa009c00b105a20ec00986e501c2002c07e801700820242009c00b01c20abc093800b076601841c787a3048a0ad421b400f81fa0cc40058017001e004c070404981ea05ec1438064802703d419882bf0a8e0b440d88079015209a406a808d02ae0124032846f05e205d420c810503ad003e00580fd01560382005c0fd002e013c007802300be002c07e804f0062003c01180130097109c01c846b00761044170818900a6049409084cb098a13ec0e487fb0096203a029c0bb022d004e07e804f001600c400780230356014c0f4825b084e029404e846b021a08a41708411024a06240c680130f2e06bc36b405f81c60ea422b8001028a0f141a680c700af0a8401dc46b071900de17880c280470f3c0bd80d7023604ac091400b8016013c1ea8031089e03f4027800f004600c4005833107aa0ff43ff8821006e012a011c3ab00d5003e00580fd009e005c0078023007600f401887fb076e00ac39480570036113a02bc80d0dae024c118805e8077003c005804f075600c4043844e802b0eac22b8001033207ec0a2801507aa0f141a68185030204a416f806506e611b40698447013e0cba01ac27b0069008e007800b01fa013c0118031089d008e07182bf05a201dc44c82290662007c018880d076e1e5c36b818b0275003e00580fd009e00c401d800f0046015c01ec3a908ae06640fd8145007a0f0c0c0817280af090c1c583fd1042085441140238486005c011807300ae03d41c583fd104200d4130832680af090c1e4838b07fa07cc09386da801f00ec018800b01fa013c00b8069018e003c00d8161039a015c0158733042a1cc202bc15f1006020440280e507ca02e42e5400f818e003c40088270dba015c414400f818e0184036800f04c21b7c1a0879c801f023c20e84e904fa0a24370800f0f3d01b640186d500da2012034c2011116013a01dc031001603f40278069003e00ec039c3fd06c500ee07e804f001600c4034801f066206f40a4824300ce038c1fe81fd1042208c13e803b0452226405880bc80d303f4018800b009e01a412181fd1116038c1fe882100fe1b6a034c54705a209a444c8257061605d405682f4807b0ea422b81fb028a09ac1e1812904c900d643c813902b2056c05b8034803f151c16881b104d206d444c401981ae056c06440158756115c0cc81fb028a0f0c0c083eb0265002e21180fd00160f3c00b8031002a07d40a2802b00321c9200ac0fd009e002c03480310fd61b4c116803d0fe20b0c0658795002a007c3fb4015884e0bbc23380b5020e10441708125002900f636983b3007a1ed2035c457028a0302034c0e3066206ac02981fd079e00c436987f704fa0ecc3da88b30f2a04f43f882e7059213cc27c8497094a149c0d2823d02f60624084405383ea04c4042836f049e0f8c1c0400b8846002c07e801700a600c43f987eb045600ac392801b00ce1fc416182bb02fa1e5413d80f901d5014e005804f00621fcc36987eb024e01a43f882170586007e13e82d680170a0407e804f002e038c00f800b006204443fa87f30fee09f41f280530fe206f40a4802f01da0b9c1da405387de03aa005c067072201ec2a382d10362070c13480a106ce002a00fc0fd01c607f402780310fea1fcc3698127045e01ac00f404f809e014c1fd80311025015e13e819e809f013c0ef8052809f005c07e804f01f6010603380f504020fbc02b80410262006c2a382d1015203541968294809f03ec02980fd01e203fc06783cf00c20374116803107f61e84213802f0316013c06c807905c201cc1c6841508e2063a07fc0e3036d03c602980fd0156018406780dd00620fec41583410f41037601883fe819f00c411f40ab857e151c16881b100f209a408c889880a7108c07e80ab00a6033c0dd80dd03ea05141e780170033006401c40cf82620f3c00b828100af01840f6405381f602ac02980fd006203c4369822d040203fc0fd81f7024a1fdc067827d00ad03fe369822d0fea069c0e584f1076605e415c87b5087201e416080e6815703ec07f8053040603f400b82810037080403083ef00ce010413980ab003503fe02980fb00621fcc369806980d203c6030879480d3003c15a83b307260912029c0f100d20e7a00cc1f502f6051400c806700a501a603480fc81bb00a411a406981f6038c0d581fd079e0afc2a382d100f202a444c80d50186100c06e8297010e0eb4034819a81e30e7c07e80f101f700c40dd40f1857e151c16881b107de01dc1348899025e095c0e182f102ea0414080819a80f7019c088839100f6019c1c881fd01f60864124817103e20c1203dc07b01e209a4136804901fe002a07dc067051603ea068c07701a1040e1fe8087108d03f60128021041d0096010802500621bfa07ac12d055103ae1d987b4801320b400488388083010400140c78752021a00cc13103da006205ec02f0f7101fe036882280eb0c0c170807280d3056c145847307bd019601a817b03f1008603280210215019601080ea803304c40fa808501ea0064032819d017900e609880bb03e9008e22b8115000100861f780c6803b00840348021003a0ff403a80230daa01fc36d4023804600e403fc03f028100e61fe80388047008c362407587f6))) (q (q (ReplayFast.packedGroup 6 0x5c004877b001e005c00280090ee20ff41fd877f0f0e0f5401c80210eca1b34011805100761dd40d58036801f001400b80090ee2089c0048005002e004c3ba87810ef608ac00787830ee20ff41fd877f0f0e08040b7876502aa029c38e812700361b32009c005002e00243b88227000a002400b877b03fa003c3c087830ee20ff41fd877f0f0e007c0b786cd02d21d92007c017000a002401087708013001400b8007004a003c00980150012008c00b83fd07f61e243c683d50062012a00ac00f000e001400a803f002e0ff41a88776802b004c0078025000e00141fe801702d60fec0118031002e1dbc1ea804a8027003c0038089000a005400b8012802b001c1fe8017000a05ac00780070402001400b83fb00621d843b187690ede0984445804d0ed9002601f8008802700c43b5400b87fa002a007c007001e001400b83fd02d5003e15f8079000a005c17d400b87f61e2a004c3fd0f11001e00b83db000b001c002800b007e07fc32880e0800f001c0028009001600fc1fe80c480130014005883d06a220b2003c005001e001c0dc80090016001401f811d0016001401f80290225003e00280070372002c3f7802900121ce2005c00b000e001400783fd01c6004a007c0070016038c00281ff0ca2036c037803f0129002e005800f000a0054172814301110056018803f0375004e018803f01061ffa007c00f000a00fc00b8031000e00440dd400f801600140078031007e090a004c2f90011003e017803100160014057803f001e0b140a9400f807e0ff43cd81630db5002e0038005006200ac392815d05f21fac0dc800983e20742003c005015e0072002c00b000a001c419844d018e051a003c0fd000a07ec009813100460024003812501c6002c1fe80e1108e1bac116800e802703f400280090016005c070801181c6005401e40098402001400481f7018e0344003800b04820804002800903ee03f40fd8131000e0494071800b07f608ec37888690f5603cc18f4009800a101c07e8005007a001c0fd8125002e038c005801301fa001401e80fd000a038c00383fb009d001e07e800501c6002c41681fb024a001c004802302621b9411680188013002c07e800503f60494071882d000e20e41618009107608ac15d80bf01be082c3d182e1031213a4278828f05720042003c00b01fa0014071882d0fde07ec09282af080e20fc18f802d099612241c784fb048a20ec09880c700ea1b92002c00b004e20cc226800b004e001c00280390dd203f4011808710b2109c1d6880908d600ec0a7841105c2098c0c480b2804f03f40028023000e014c09280270066109c235803b001e1044114809706a900ce00580e1004f001c00280fd010e0eb402981250046079c2138017001e08a4087835506d20ab41bd804307de03a200cc0e1001f109c235803b00661042002c00b000e03f400b8027000a20cc42b885910aa2024422814f032200a4374874500361132002c00b004e001c00c800510361ff440b881904560554395811d0016205c3fe80fd002e018400d879906821b62002c007004e00640058041000a01241b8800b07fa211c42f813f0e8d00160208007004e006400583710082001c00780270032002c023814f00b20ff407e806701ea053c0058017108e217c0f181c7005a049413d803500090106003800f004e002c020805d009201541f2820880ab002c10d83a1061e0b041708337017e1d02024c00b00521d32020c00701fa003c01380190016005c030801b0082053c016800507420c3c16082e100921bb40288848809302fc42581670dcd0106432884d0dde0d043d44019801603f400b883d107620fc3f7882d029e08ac0c881c7005a006405386e504f6001409280f500ce00d607c81ec804f003c005802710662024226813d0435009e00380fd001e002c0138041023a03f40058007001e009c020803502be015402481e904660dc40b0800b008e053c1fe885f0e8e0f9414185ca80ab002c02a805d80521d2202ac05d008d00d607e800b000e003c013804100be015401a804880bf002c1b840558016015402ec14f00b30ff442f81670dd501560058007008d010641e883b107e1fbc1f2814f02ce1b9402481e9006a08cc0b0815f02a2172a01ac46b00ce06f40ed81e100aa084c183808b0831009e00380fd001e002c15f854705a204f400f807704d22264002825706e6052c185811f01360a34204843f0302104c0c7805d03b601640134019907a01c441d401380820fec427886710d2018c3a7400f800e002c07083ad010d001e00580071066003c1ea844c801f002c0a3800781fa003c1e78023084e07a42388411081e06240e9818d03b60b8400983ab07aa001c05183e1053a07bc13d81ad024a07aa009c2e101fa008c0ee818d031207a41e7800b002600641fd80e1103a1eac032823b01b21bc200cc8410fde0ecc10f80e107f20e3c07382b30131004e0db80e0801f03f4005800f00261ff440b801907aa033440a812505860aec15480d7017e1e640c681368033002c108401381fa002c007801307aa00d402f80f507560f241fe8103032a00a409287470032045a02fc3d507560f241fe810310ba1bac0938194806b002c00983d5001e03f4416883b1072033411582c300520494093817d0e720aa401a86e48027002c007801300be) (ReplayFast.packedGroup 3 0x5c002800f002e00140008771043a001400080170ef600243b8802101c61dd400381fb02621b341168125028a1d94157820103ee1e140a7831f005a0034265838300b613ec27780450606097c17083f1040d001e0028001002e1dc400480fd00220fec3c340018012001400b800103fe00fc328800b000d00060048025028a005c07180130046005400c800100fa0d3402b4019802a001c00b80050015005600480c7002e00141008009002607dc0038025028a07d40fd812501c60fec3be87790ede1e3c07786ce8027001c00b8005004a002400883fb002e00c43b7400f844e1dc2004c017000a00243b88227000a)) (q (ReplayFast.packedGroup 1 0x8341008003000e0ff4002400780021f740028001006203da002c001000e001403c8430800f00042174005805e00140c987e0800b03dc3f440018002) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15237 : (runProg 6 (evenMask 217) (s15237,get4 s15237 0) p15237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h66 h67 h82 h83 h85 h89 h101 h114 h115 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s15237 := ⟨⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z7646 u85 85),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u122 Z2991 122),Z5808⟩,⟨Z472,Z1993,(R u112 (R u96 Z3309 96) 112),(R (R Z6464 u85 85) u101 101)⟩,⟨Z773,(R u48 Z2253 48),Z3658,(R Z6972 u85 85)⟩,⟨(R u122 (R u82 Z1348 82) 122),(R u112 Z2482 112),Z4882,(R Z7266 u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R Z7668 u85 85),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,Z1796,(R (R Z3075 u58 58) u59 59),Z5863⟩,⟨Z541,(R u112 Z2061 112),Z3394,(R Z6572 u101 101)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2310,Z3811,(R Z7074 u101 101)⟩,⟨(R u96 Z1456 96),(R (R Z2677 u114 114) u115 115),Z5312,(R Z7342 u85 85)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z7711 u89 89) u101 101),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1852,Z3139,(R Z6060 u89 89)⟩,⟨Z616,Z2136,Z3467,(R Z6719 u85 85)⟩,⟨(R u82 Z1138 82),(R u48 Z2363 48),Z3875,(R Z7129 u101 101)⟩,⟨(R u96 Z1548 96),(R Z2781 u114 114),Z5508,(R Z7433 u85 85)⟩⟩,⟨⟨⟨Z377,(R Z7799 u101 101),Z377,Z377⟩,Z1930,(R Z3233 u59 59),(R Z6304 u85 85)⟩,⟨Z695,Z2189,Z3615,(R Z6825 u85 85)⟩,⟨(R (R Z1200 u83 83) u85 85),(R u112 Z2430 112),Z4232,(R Z7228 u85 85)⟩,⟨(R u96 Z1606 96),(R Z2839 u115 115),Z5749,(R (R (R Z7570 u83 83) u85 85) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z7652 u85 85) u101 101),Z159,Z159⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5815⟩,⟨Z491,Z2022,Z3328,(R Z6476 u85 85)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2269 112),Z3703,(R Z6976 u85 85)⟩,⟨Z1360,(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u121 121),Z5035,Z7273⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R Z7674 u85 85),(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,Z1818,(R u123 (R u122 Z3081 122) 123),Z5869⟩,⟨Z551,(R u112 Z2071 112),Z3420,(R Z6602 u101 101)⟩,⟨(R u82 Z1027 82),Z2333,Z3827,(R Z7109 u85 85)⟩,⟨Z1484,(R u113 Z2712 113),Z5389,(R Z7373 u101 101)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z7742 u101 101),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1857,(R Z3154 u121 121),(R Z6124 u85 85)⟩,⟨Z645,Z2164,Z3503,Z6724⟩,⟨Z1148,(R u112 Z2377 112),Z3881,(R Z7146 u101 101)⟩,⟨(R u96 Z1559 96),Z2787,Z5561,(R Z7445 u101 101)⟩⟩,⟨⟨⟨Z403,(R Z7814 u101 101),Z403,Z403⟩,Z1963,(R u123 Z3249 123),Z6328⟩,⟨Z720,Z2217,Z3633,(R Z6848 u101 101)⟩,⟨(R u32 Z1221 32),(R u112 Z2435 112),Z4488,(R Z7232 u85 85)⟩,⟨(R u96 Z1645 96),Z2867,Z5757,(R (R Z7605 u83 83) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z7656 u85 85),Z184,Z184⟩,(R (R Z1761 u66 66) u114 114),(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5833⟩,⟨(R Z509 u66 66),(R Z2029 u101 101),Z3337,(R (R Z6504 u89 89) u101 101)⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2279 112),Z3758,(R Z6993 u101 101)⟩,⟨(R u32 Z1426 32),Z2647,Z5163,(R Z7299 u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z7696 u89 89),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,Z1834,(R u57 Z3111 57),Z5934⟩,⟨Z565,(R (R Z2105 u9 9) u33 33),Z3430,(R Z6614 u101 101)⟩,⟨(R u82 Z1031 82),Z2344,Z3859,(R Z7113 u85 85)⟩,⟨(R (R Z1513 u85 85) u89 89),Z2748,Z5413,(R (R Z7411 u83 83) u85 85)⟩⟩,⟨⟨⟨(R u5 Z316 5),Z7753,(R u5 Z316 5),(R u5 Z316 5)⟩,Z1863,(R Z3179 u58 58),(R Z6188 u85 85)⟩,⟨Z651,(R u122 Z2170 122),Z3528,(R Z6785 u101 101)⟩,⟨Z1163,(R u112 Z2387 112),Z4124,(R Z7180 u101 101)⟩,⟨(R u32 Z1582 32),Z2807,Z5565,(R Z7462 u101 101)⟩⟩,⟨⟨(R u65 Z437 65),Z1970,(R u123 Z3255 123),(R Z6428 u83 83)⟩,⟨Z741,(R u123 Z2227 123),Z3641,(R Z6862 u101 101)⟩,⟨(R u96 Z1242 96),(R u112 Z2472 112),Z4620,(R (R Z7240 u89 89) u101 101)⟩,⟨(R u96 Z1650 96),Z2888,Z5764,(R (R Z7636 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z7662 u85 85) u101 101),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R Z1786 u33 33) u51 51),(R u123 (R (R Z3051 u115 115) u121 121) 123),Z5850⟩,⟨Z519,(R u48 Z2047 48),Z3352,(R Z6532 u89 89)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R u112 Z2286 112),Z3793,(R Z7010 u101 101)⟩,⟨(R u96 Z1444 96),Z2671,Z5189,(R (R Z7335 u85 85) u101 101)⟩⟩,⟨⟨⟨Z267,(R (R Z7705 u89 89) u101 101),Z267,Z267⟩,Z1847,(R u57 Z3118 57),Z6012⟩,⟨Z591,(R Z2130 u121 121),Z3452,Z6652⟩,⟨Z1105,(R u48 Z2359 48),Z3863,(R (R Z7120 u89 89) u101 101)⟩,⟨(R u32 Z1534 32),(R (R Z2755 u50 50) u53 53),Z5464,(R Z7427 u85 85)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7772 u101 101),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1870,(R u122 Z3190 122),(R Z6248 u85 85)⟩,⟨(R Z670 u69 69),(R u122 Z2178 122),Z3559,(R (R Z6821 u85 85) u101 101)⟩,⟨Z1184,(R u48 Z2408 48),Z4188,Z7197⟩,⟨(R u96 Z1602 96),Z2827,Z5649,Z7469⟩⟩,⟨⟨(R u65 Z450 65),Z1976,(R u48 (R u32 Z3274 32) 48),(R (R Z6452 u85 85) u89 89)⟩,⟨Z761,(R u123 Z2232 123),Z3647,(R Z6924 u101 101)⟩,⟨Z1307,(R u112 Z2477 112),Z4692,Z7256⟩,⟨(R u96 Z1657 96),(R u57 (R u49 Z2910 49) 57),Z5785,(R (R Z7642 u85 85) u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R Z7647 u85 85),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,Z1712,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5810⟩,⟨(R (R Z483 u2 2) u9 9),Z1996,(R u112 (R u96 Z3310 96) 112),(R Z6466 u85 85)⟩,⟨Z775,(R u48 Z2254 48),Z3665,(R Z6973 u85 85)⟩,⟨(R u82 Z1350 82),(R u112 Z2484 112),Z4900,(R Z7267 u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),(R Z7669 u85 85),(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,(R (R Z1814 u67 67) u115 115),(R Z3077 u59 59),Z5865⟩,⟨Z542,(R u112 Z2064 112),Z3397,Z6580⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2312,Z3813,(R Z7097 u83 83)⟩,⟨(R u96 Z1457 96),(R (R Z2678 u114 114) u115 115),Z5373,(R (R Z7345 u89 89) u101 101)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7713 u89 89),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1853,Z3145,(R Z6072 u101 101)⟩,⟨Z617,Z2145,Z3498,(R Z6720 u89 89)⟩,⟨(R u82 Z1139 82),(R u48 Z2364 48),Z3876,Z7133⟩,⟨(R u96 Z1556 96),(R Z2782 u114 114),Z5543,(R Z7434 u89 89)⟩⟩,⟨⟨⟨Z378,(R Z7802 u101 101),Z378,Z378⟩,Z1943,(R Z3234 u59 59),(R Z6318 u101 101)⟩,⟨Z697,Z2193,Z3616,(R Z6828 u85 85)⟩,⟨(R u32 Z1206 32),(R u112 Z2431 112),Z4248,(R Z7229 u85 85)⟩,⟨(R u32 Z1628 32),Z2840,Z5750,(R (R Z7571 u83 83) u85 85)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z7653 u85 85),Z161,Z161⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5816⟩,⟨Z495,Z2023,Z3331,(R Z6480 u85 85)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2273 112),Z3708,(R Z6981 u85 85)⟩,⟨Z1374,Z2628,Z5053,Z7277⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R Z7677 u85 85),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,Z1821,Z3105,Z5870⟩,⟨Z554,(R u112 Z2073 112),Z3422,(R Z6604 u101 101)⟩,⟨(R u82 Z1028 82),Z2340,Z3830,(R (R Z7110 u85 85) u101 101)⟩,⟨Z1485,(R u113 Z2718 113),Z5396,(R Z7376 u101 101)⟩⟩,⟨⟨⟨Z300,(R Z7743 u101 101),Z300,Z300⟩,Z1858,(R Z3156 u121 121),(R Z6140 u101 101)⟩,⟨Z647,(R u122 Z2165 122),Z3505,Z6730⟩,⟨Z1152,(R u112 Z2378 112),Z3884,(R Z7147 u101 101)⟩,⟨(R u96 Z1560 96),Z2795,Z5562,Z7446⟩⟩,⟨⟨Z404,Z1966,(R u123 Z3250 123),(R (R Z6402 u83 83) u85 85)⟩,⟨Z721,(R u123 Z2218 123),Z3635,(R Z6856 u101 101)⟩,⟨(R u96 Z1236 96),(R u112 Z2436 112),Z4568,(R Z7233 u85 85)⟩,⟨(R u96 Z1646 96),Z2870,Z5758,(R (R Z7633 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z7659 u85 85),Z185,Z185⟩,(R (R Z1762 u66 66) u114 114),(R u123 (R Z3048 u121 121) 123),Z5836⟩,⟨(R Z510 u66 66),(R u48 Z2041 48),Z3339,(R Z6508 u89 89)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2280 112),Z3759,Z6994⟩,⟨(R u32 Z1431 32),Z2648,Z5164,Z7302⟩⟩,⟨⟨⟨Z247,(R (R Z7697 u89 89) u101 101),Z247,Z247⟩,Z1844,(R u57 Z3112 57),Z5956⟩,⟨Z567,Z2110,Z3433,(R Z6616 u101 101)⟩,⟨(R Z1040 u83 83),(R Z2345 u101 101),Z3860,(R Z7114 u85 85)⟩,⟨(R (R Z1514 u85 85) u89 89),Z2749,Z5414,(R (R Z7415 u83 83) u101 101)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z7769 u101 101),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1865,(R Z3181 u58 58),Z6212⟩,⟨(R Z665 u69 69),Z2171,Z3531,(R (R Z6818 u85 85) u89 89)⟩,⟨Z1164,(R u112 Z2388 112),Z4152,(R Z7190 u85 85)⟩,⟨(R u96 Z1599 96),(R (R Z2810 u51 51) u53 53),Z5581,(R Z7463 u101 101)⟩⟩,⟨⟨(R u65 Z441 65),(R Z1971 u101 101),Z3257,(R Z6436 u83 83)⟩,⟨Z746,(R u123 Z2229 123),Z3642,(R Z6905 u85 85)⟩,⟨(R u96 Z1245 96),(R u112 Z2473 112),Z4652,(R Z7241 u89 89)⟩,⟨(R u96 Z1651 96),Z2890,Z5767,(R (R Z7637 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),(R (R Z7663 u85 85) u101 101),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3052,Z5852⟩,⟨(R (R Z536 u3 3) u9 9),(R u48 Z2048 48),Z3357,(R Z6540 u101 101)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R u112 Z2287 112),Z3794,(R Z7015 u101 101)⟩,⟨(R u96 Z1450 96),Z2673,Z5192,(R Z7336 u85 85)⟩⟩,⟨⟨⟨Z287,(R (R Z7706 u89 89) u101 101),Z287,Z287⟩,Z1848,Z3121,Z6036⟩,⟨Z593,(R Z2133 u121 121),Z3454,Z6660⟩,⟨(R Z1121 u18 18),(R u48 Z2360 48),Z3866,(R Z7121 u89 89)⟩,⟨(R u32 Z1535 32),(R (R Z2757 u50 50) u53 53),Z5480,(R Z7428 u85 85)⟩⟩,⟨⟨⟨Z353,(R Z7775 u101 101),Z353,Z353⟩,Z1873,(R u122 Z3191 122),Z6272⟩,⟨Z671,(R u122 Z2179 122),Z3564,(R Z6822 u85 85)⟩,⟨Z1194,(R u48 Z2411 48),Z4216,Z7201⟩,⟨(R u96 Z1603 96),(R Z2834 u115 115),Z5652,Z7473⟩⟩,⟨⟨(R Z455 u89 89),Z1977,(R u48 (R u32 Z3280 32) 48),(R Z6456 u85 85)⟩,⟨Z765,(R u123 Z2235 123),Z3649,(R Z6934 u85 85)⟩,⟨(R (R Z1329 u18 18) u58 58),(R u112 Z2478 112),Z4720,(R Z7257 u101 101)⟩,⟨(R u96 Z1658 96),(R u57 (R u49 Z2911 49) 57),Z5788,(R Z7643 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,(R Z7648 u85 85),Z141,Z141⟩,Z1723,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5813⟩,⟨Z488,Z2013,Z3322,(R Z6468 u85 85)⟩,⟨(R u48 (R u32 Z787 32) 48),(R u48 Z2259 48),Z3672,(R (R Z6974 u85 85) u101 101)⟩,⟨(R u122 (R u82 Z1351 82) 122),(R u112 Z2487 112),Z4903,(R Z7268 u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R Z7672 u85 85),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,(R (R Z1815 u67 67) u115 115),(R Z3078 u58 58),Z5866⟩,⟨Z544,(R u112 Z2067 112),Z3412,Z6588⟩,⟨Z989,Z2313,Z3821,(R (R Z7107 u85 85) u89 89)⟩,⟨(R u96 Z1458 96),(R Z2680 u114 114),Z5377,(R Z7362 u101 101)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7733 u101 101),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1854,(R Z3152 u121 121),Z6080⟩,⟨Z618,(R Z2159 u58 58),Z3500,Z6721⟩,⟨(R u82 Z1140 82),(R u112 Z2375 112),Z3877,(R Z7137 u101 101)⟩,⟨(R u96 Z1557 96),(R Z2785 u114 114),Z5547,(R (R Z7436 u89 89) u101 101)⟩⟩,⟨⟨⟨Z379,(R Z7804 u101 101),Z379,Z379⟩,Z1946,(R Z3236 u59 59),(R Z6320 u101 101)⟩,⟨Z706,Z2202,Z3618,(R (R Z6831 u89 89) u101 101)⟩,⟨(R u32 Z1215 32),(R u112 Z2432 112),Z4288,(R (R Z7230 u85 85) u101 101)⟩,⟨(R u32 Z1642 32),Z2841,Z5751,(R (R (R Z7580 u83 83) u89 89) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7654 u85 85),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u123 Z3031 123),Z5828⟩,⟨Z498,(R Z2024 u101 101),Z3333,(R Z6492 u85 85)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2274 112),Z3710,(R Z6982 u89 89)⟩,⟨(R u123 Z1405 123),Z2645,Z5056,Z7286⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R (R Z7689 u89 89) u101 101),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,Z1822,(R u57 Z3106 57),Z5871⟩,⟨(R Z559 u67 67),(R u112 Z2076 112),Z3427,(R Z6608 u101 101)⟩,⟨(R u82 Z1029 82),(R Z2342 u101 101),Z3854,(R Z7111 u85 85)⟩,⟨Z1502,(R (R Z2731 u85 85) u101 101),Z5408,Z7378⟩⟩,⟨⟨⟨(R u5 Z314 5),(R Z7744 u101 101),(R u5 Z314 5),(R u5 Z314 5)⟩,Z1859,(R Z3157 u121 121),Z6172⟩,⟨Z648,Z2167,Z3506,(R Z6756 u101 101)⟩,⟨Z1160,(R u112 Z2385 112),Z3886,(R Z7148 u101 101)⟩,⟨Z1572,Z2796,Z5563,(R Z7453 u101 101)⟩⟩,⟨⟨Z405,Z1968,Z3252,(R (R Z6404 u83 83) u85 85)⟩,⟨Z723,(R u123 Z2223 123),Z3637,(R Z6857 u101 101)⟩,⟨(R u96 Z1238 96),(R u48 Z2456 48),Z4588,(R Z7234 u85 85)⟩,⟨(R u96 Z1647 96),Z2876,Z5759,(R (R Z7634 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z186,(R (R Z7660 u85 85) u101 101),Z186,Z186⟩,(R (R Z1763 u66 66) u114 114),(R u123 (R (R Z3049 u115 115) u121 121) 123),Z5837⟩,⟨(R Z511 u66 66),(R u48 Z2044 48),Z3341,(R Z6512 u89 89)⟩,⟨(R u82 Z920 82),(R u112 Z2281 112),Z3760,(R Z7001 u101 101)⟩,⟨(R u32 Z1432 32),(R (R Z2651 u50 50) u51 51),Z5171,(R (R Z7332 u85 85) u89 89)⟩⟩,⟨⟨⟨Z261,(R Z7698 u89 89),Z261,Z261⟩,Z1845,Z3115,Z5964⟩,⟨Z588,Z2113,Z3434,(R Z6628 u101 101)⟩,⟨(R u5 Z1056 5),(R u48 Z2350 48),Z3861,(R Z7117 u85 85)⟩,⟨(R Z1515 u89 89),Z2750,Z5415,(R (R Z7423 u85 85) u89 89)⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R Z7770 u101 101),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1866,(R Z3184 u58 58),Z6216⟩,⟨(R Z666 u69 69),(R u122 Z2172 122),Z3533,(R Z6819 u85 85)⟩,⟨Z1167,(R u112 Z2389 112),Z4156,(R Z7191 u89 89)⟩,⟨(R u96 Z1600 96),(R (R Z2813 u51 51) u53 53),Z5585,(R Z7464 u101 101)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1972 u101 101),Z3261,(R Z6448 u83 83)⟩,⟨Z747,Z2230,Z3644,(R Z6909 u101 101)⟩,⟨(R u96 Z1247 96),(R u112 Z2474 112),Z4672,(R Z7249 u101 101)⟩,⟨(R u96 Z1654 96),Z2891,Z5779,(R (R Z7638 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z7666 u85 85) u101 101),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z3073 u58 58) u59 59),Z5859⟩,⟨(R (R Z538 u3 3) u9 9),(R u48 Z2050 48),Z3359,Z6548⟩,⟨Z941,Z2295,Z3799,(R Z7045 u101 101)⟩,⟨(R u96 Z1451 96),(R (R Z2675 u114 114) u115 115),Z5284,(R Z7338 u85 85)⟩⟩,⟨⟨⟨Z289,(R (R Z7707 u89 89) u101 101),Z289,Z289⟩,Z1850,Z3133,Z6040⟩,⟨Z612,(R Z2134 u121 121),Z3460,Z6672⟩,⟨(R u82 Z1133 82),(R u48 Z2361 48),Z3868,(R Z7124 u89 89)⟩,⟨(R u96 Z1546 96),Z2769,Z5505,(R Z7429 u85 85)⟩⟩,⟨⟨⟨Z357,(R Z7797 u101 101),Z357,Z357⟩,(R (R Z1892 u33 33) u53 53),Z3208,Z6276⟩,⟨Z676,(R u122 Z2182 122),Z3566,(R Z6823 u85 85)⟩,⟨(R (R Z1196 u83 83) u85 85),(R u112 Z2428 112),Z4220,(R (R Z7219 u83 83) u101 101)⟩,⟨(R u96 Z1604 96),(R Z2835 u115 115),Z5724,(R (R (R Z7567 u83 83) u85 85) u89 89)⟩⟩,⟨⟨Z459,Z1989,(R u112 (R u96 Z3300 96) 112),(R Z6460 u85 85)⟩,⟨Z767,Z2237,Z3651,(R Z6938 u101 101)⟩,⟨(R (R Z1333 u18 18) u58 58),(R u112 Z2479 112),Z4732,Z7264⟩,⟨(R u113 (R u65 Z1695 65) 113),(R u57 (R u49 Z2913 49) 57),Z5795,(R (R Z7644 u85 85) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,(R Z7651 u85 85),Z158,Z158⟩,(R (R Z1734 u2 2) u33 33),(R u122 (R Z2995 u121 121) 122),Z5814⟩,⟨Z489,Z2021,Z3324,(R Z6472 u85 85)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2261 48),Z3677,(R Z6975 u85 85)⟩,⟨(R u122 (R u82 Z1353 82) 122),(R u113 Z2516 113),Z5028,(R Z7271 u101 101)⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R Z7673 u85 85),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,(R (R Z1817 u67 67) u115 115),(R u123 (R u122 Z3080 122) 123),Z5868⟩,⟨Z550,(R u112 Z2070 112),Z3413,Z6600⟩,⟨Z999,Z2327,Z3823,(R Z7108 u85 85)⟩,⟨Z1479,(R u113 Z2708 113),Z5381,(R Z7370 u101 101)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7741 u101 101),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1856,(R Z3153 u121 121),Z6084⟩,⟨Z622,(R Z2162 u58 58),Z3501,(R Z6723 u101 101)⟩,⟨(R Z1145 u85 85),(R u112 Z2376 112),Z3880,(R Z7145 u101 101)⟩,⟨(R u96 Z1558 96),(R Z2786 u114 114),Z5550,(R Z7437 u89 89)⟩⟩,⟨⟨⟨Z380,(R Z7807 u101 101),Z380,Z380⟩,Z1950,(R u123 Z3248 123),Z6324⟩,⟨Z718,Z2204,Z3632,(R Z6840 u101 101)⟩,⟨(R u32 Z1216 32),(R u112 Z2434 112),Z4396,(R Z7231 u85 85)⟩,⟨(R u96 Z1643 96),Z2866,Z5752,(R Z7593 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7655 u85 85),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1749,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5832⟩,⟨Z501,(R Z2026 u101 101),Z3335,(R (R Z6502 u89 89) u101 101)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2275 112),Z3756,(R (R Z6984 u89 89) u101 101)⟩,⟨(R (R Z1407 u83 83) u89 89),Z2646,Z5158,Z7289⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R Z7690 u89 89),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,Z1828,Z3108,Z5872⟩,⟨(R Z562 u67 67),Z2083,Z3428,(R Z6612 u101 101)⟩,⟨(R u82 Z1030 82),(R Z2343 u101 101),Z3858,(R Z7112 u85 85)⟩,⟨Z1508,Z2734,Z5409,Z7382⟩⟩,⟨⟨⟨(R u5 Z315 5),(R Z7747 u101 101),(R u5 Z315 5),(R u5 Z315 5)⟩,Z1860,Z3158,(R Z6186 u85 85)⟩,⟨Z650,(R u122 Z2168 122),Z3527,Z6763⟩,⟨Z1161,(R u112 Z2386 112),Z4100,(R Z7151 u101 101)⟩,⟨(R u32 Z1575 32),Z2797,Z5564,(R Z7461 u101 101)⟩⟩,⟨⟨(R u65 Z434 65),Z1969,(R u123 Z3254 123),(R (R Z6420 u83 83) u101 101)⟩,⟨Z724,(R u123 Z2225 123),Z3639,(R Z6859 u101 101)⟩,⟨(R u96 Z1241 96),(R u48 Z2471 48),Z4600,(R Z7237 u85 85)⟩,⟨(R u96 Z1649 96),Z2887,Z5760,(R (R (R Z7635 u85 85) u89 89) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z7661 u85 85) u101 101),Z187,Z187⟩,Z1765,(R u123 (R Z3050 u115 115) 123),Z5849⟩,⟨Z512,(R u48 Z2045 48),Z3351,(R Z6520 u89 89)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R u112 Z2285 112),Z3763,(R Z7009 u101 101)⟩,⟨(R u96 Z1440 96),(R (R Z2652 u50 50) u51 51),Z5176,(R Z7334 u85 85)⟩⟩,⟨⟨⟨Z262,(R Z7701 u89 89),Z262,Z262⟩,Z1846,(R u57 Z3117 57),Z6008⟩,⟨Z590,Z2116,Z3437,Z6632⟩,⟨Z1095,(R u48 Z2351 48),Z3862,(R Z7119 u89 89)⟩,⟨(R u32 Z1532 32),Z2754,Z5417,(R (R Z7426 u85 85) u101 101)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z7771 u101 101),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1869,(R u122 Z3189 122),Z6236⟩,⟨(R Z668 u69 69),(R u122 Z2176 122),Z3540,(R Z6820 u85 85)⟩,⟨Z1173,(R u48 Z2405 48),Z4168,(R Z7194 u101 101)⟩,⟨(R u96 Z1601 96),Z2815,Z5624,(R Z7467 u101 101)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1974 u101 101),Z3264,(R (R Z6450 u85 85) u89 89)⟩,⟨Z749,(R u123 Z2231 123),Z3645,(R Z6920 u85 85)⟩,⟨(R (R Z1275 u9 9) u17 17),(R u112 Z2475 112),Z4688,Z7250⟩,⟨(R u96 Z1656 96),Z2892,Z5784,(R (R Z7639 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7667 u85 85),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z3074 u58 58) u59 59),Z5862⟩,⟨Z539,(R u112 Z2058 112),Z3393,Z6568⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2306,Z3800,(R Z7070 u85 85)⟩,⟨(R u96 Z1452 96),(R (R Z2676 u114 114) u115 115),Z5309,(R Z7339 u85 85)⟩⟩,⟨⟨⟨Z293,(R (R Z7708 u89 89) u101 101),Z293,Z293⟩,Z1851,Z3134,(R Z6056 u85 85)⟩,⟨Z614,(R Z2135 u121 121),Z3462,Z6700⟩,⟨(R u82 Z1134 82),(R u48 Z2362 48),Z3874,(R Z7127 u89 89)⟩,⟨(R u96 Z1547 96),Z2780,Z5506,(R Z7430 u85 85)⟩⟩,⟨⟨⟨Z360,(R Z7798 u101 101),Z360,Z360⟩,Z1924,Z3211,(R Z6302 u85 85)⟩,⟨Z694,Z2184,Z3613,(R Z6824 u85 85)⟩,⟨(R (R Z1197 u83 83) u85 85),(R u112 Z2429 112),Z4228,(R (R Z7227 u85 85) u89 89)⟩,⟨(R u96 Z1605 96),(R Z2838 u115 115),Z5748,(R (R Z7568 u83 83) u85 85)⟩⟩,⟨⟨Z471,Z1990,(R u112 (R u96 Z3306 96) 112),(R (R Z6462 u85 85) u101 101)⟩,⟨Z768,(R u48 Z2248 48),Z3656,(R (R Z6971 u85 85) u89 89)⟩,⟨(R u82 Z1347 82),(R u112 Z2481 112),Z4875,(R Z7265 u101 101)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R u122 Z2988 122),Z5800,(R Z7645 u85 85)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15237 ok15237)
